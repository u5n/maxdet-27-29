"""Assemble the terminal work into reports about the actual deck.
Report pages import the selected proofs explicitly. Even a proposed
selection from a stale directory is completely checked by Lean.
"""
from pathlib import Path
import argparse,json
import deck,proofs
from deck import HERE,divide,save
from prune import STARS
LOG=HERE.parent/'logs'/'round2'

def page(root,j,r,tails,active,exceptions):
    ids=list(range(j*96,min((j+1)*96,8084)))
    imp=['import Cover.Bind',f'import Cover.Decks.D{j:03}']
    imp+=[f'import Cover.Preflight.V{g:03}'for g in sorted(set(i//48 for i in ids))]
    cases=sorted(exceptions.keys()&set(ids))
    if cases:
        imp+=['import Cover.Exception']
        imp+=[f'import {name}'for name in sorted({exceptions[i][0]for i in cases})]
    if STARS.keys()&set(ids):imp+=['import Cover.Star']
    imp+=[f'import Cover.Pilot.Z{i:04}'for i in sorted(proofs.PILOT.intersection(ids))]
    imp+=[f'import Cover.Tails.{name}'for name in sorted(set(tails[i]for i in ids if i in tails and tails[i] in active))]
    lines=imp+['','namespace Upper29.Cover.Ends.Fast','set_option maxRecDepth 20000','set_option maxHeartbeats 60000000','']
    todo=[];used=0
    def term(row):
        nonlocal used
        i=row[0];z=str(i).zfill(4)
        if i not in r:return f'(Report.skip job{z} rfl)'
        args=f'(k:={i}) (s:=s{z}) job{z} rfl'
        if i in exceptions:
            rule=exceptions[i][1]
            return f'(Report.done {args} (fun _ => no_rows (s:=s{z}) (k:={i}) (by decide +kernel) {rule}))'
        if i in STARS:
            return f'(Report.done {args} (fun _ => star.closed (s:=s{z}) {STARS[i]} (by decide +kernel)))'
        if i in proofs.PILOT or r[i][5]<=350:
            return f'(Report.complete {args} ready{z} end{z})'
        if tails[i]in active:
            used+=1
            return f'(Report.done {args} (fun auth => Packet.bind _rule auth ready{z} (g:=core{z}) (D:=vol{z}) rfl rfl good{z} pass{z}))'
        todo.append(i)
        return f'(Report.pending {args} ready{z})'
    proof=divide([(i,)for i in ids],term,lambda k,x,y:f'(Report.merge\n  {x}\n  {y})')
    pairs=sum(r[i][4]for i in todo)
    lines+=[f'noncomputable def report{j:03} (_rule : ShortRule) : Report deck{j:03} :=',
            '  '+proof,'',
            'end Upper29.Cover.Ends.Fast','']
    save(root/'Reports'/f'Y{j:03}.lean',lines)
    print('page',j,'selected-tails',used,'remaining',len(todo),pairs,flush=True)
    return todo

def run(a):
    root=a.dest
    r=proofs.tasks()
    tails={int(k):w[0]for line in (LOG/'tails.log').read_text().splitlines()for w in [line.split()]for k in w[3:]}
    assert set(tails)=={i for i in r if i not in proofs.PILOT|STARS.keys() and r[i][5]>350}
    exceptions={int(i):v for i,v in json.loads((HERE/'exceptions.json').read_text()).items()}
    assert exceptions.keys()<=tails.keys()
    special={tails[i]for i in exceptions}
    assert all(i in exceptions for i,t in tails.items()if t in special)
    (root/'Reports').mkdir(exist_ok=True)
    if a.build:
        active={p.stem for p in (a.build/'Tails').glob('T*.olean')}
    elif a.only:
        active=set(a.only)
    elif a.selection:
        active=set(a.selection.read_text().split())
    else:
        active=set(tails.values())
    assert active.issubset(set(tails.values()))
    active-=special
    jobs=[]
    for j in a.pages if a.pages else range(85):
        jobs+=page(root,j,r,tails,active,exceptions)
    if a.pages:return
    save(root/'selection.txt',sorted(active)+[''])
    save(root/'pending.tsv',['core\tregistered\ttrimmed\thigh\tpairs\tmask\tevents\tmodule']+
        ['\t'.join(map(str,[i,*r[i][1:5],*r[i][6:],tails[i]]))for i in jobs]+[''])
    z=sum(r[i][4]for i in jobs)
    proof=divide([(j,)for j in range(85)],lambda x:f'(report{x[0]:03} rule)',lambda k,x,y:f'(Report.merge {x} {y})')
    lines=['import Cover.Decks']+[f'import Cover.Reports.Y{i:03}'for i in range(85)]
    lines+=['','namespace Upper29.Cover.Ends.Fast','set_option maxRecDepth 30000',
        'set_option maxHeartbeats 80000000','',
        'noncomputable def report (rule : ShortRule) : Report deck :=','  '+proof,'',
        'private theorem counted {l h : ℕ} {d : Deck l h} (r : Report d) (n : ℕ) (e : r.count=n) :',
        '    r.tasks.length = n := r.length.trans e','',
        'private theorem measured {l h : ℕ} {d : Deck l h} (r : Report d) (n : ℕ) (e : r.pairs=n) :',
        '    assigned r.tasks = n := r.size.trans e','',
        f'theorem remaining (rule : ShortRule) : (report rule).tasks.length = {len(jobs)} :=',
        f'  counted (report rule) {len(jobs)} rfl','',
        f'theorem remaining_pairs (rule : ShortRule) : assigned (report rule).tasks = {z} :=',
        f'  measured (report rule) {z} rfl','',
        'end Upper29.Cover.Ends.Fast','']
    save(root/'Reports.lean',lines)
    print('files',len(active),'left',len(jobs),'pairs',z,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--pages',type=int,nargs='+')
    g=p.add_mutually_exclusive_group()
    g.add_argument('--build',type=Path)
    g.add_argument('--only',nargs='+')
    g.add_argument('--selection',type=Path)
    run(p.parse_args())
