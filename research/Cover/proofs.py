"""Generate kernel proofs over the packet list. Larger checks can be
built in independent passes.  The load score controls scheduling only.
"""
from pathlib import Path
from collections import Counter,defaultdict
import argparse,gzip
import deck
from deck import HERE
PILOT={5,21,314,392}
LOG=HERE.parent/'logs'/'round2'
def tasks():
    idx,keys=deck.load(LOG/'sheet-groups.log',LOG/'harvest.log')
    rows=[list(map(int,t.split()[:9])) for t in (LOG/'trim.log').read_text().splitlines() if t.split() and t.split()[0].isdigit()]
    assert {a[0]for a in rows}=={i for i,n in keys.items()if n and i not in deck.DRY and i not in deck.SCHUR}
    cnt=[]
    for name in ('mask','end'):
        with gzip.open(HERE/'diagnostics'/('trimmed-'+name+'.gz'),'rt')as f:
            cnt.append(Counter(int(l.split()[0])for l in f))
    # score is a rough cost estimate, including the relative permutation tree
    return {i:(idx[i],old,n,h,m,m+h*14+cnt[0][i]*65+cnt[1][i]*165,cnt[0][i],cnt[1][i]) for i,old,n,h,_,m,*_ in rows}
def save(dest,job,group,ids,records,head,last,extra=False):
    lines=['import Cover.Census',f'import Cover.Packets.J{group:03}']
    lines+=[f'import Cover.Sheets.H{k:04}'for k in sorted({records[i][0]for i in ids})]
    lines+=['','namespace Upper29.Cover.Ends.Fast','set_option maxHeartbeats 120000000','set_option maxRecDepth 22000','']
    perf=[]
    for i in ids:
        _,old,n,h,m,c,slots,hits=records[i]
        if head:
            lines+=[f'theorem ready{i:04} : p{i:04}.census s{i:04} {n} {h} {m} = true := by decide +kernel']
        if i not in PILOT and c<=last:
            lines+=[f'theorem end{i:04} : p{i:04}.tail s{i:04} = true := by decide +kernel']
            perf.append(i)
    lines+=['','end Upper29.Cover.Ends.Fast','']
    deck.save(dest/f'{job}.lean',lines)
    stats=[sum(records[i][j]for i in perf)for j in range(1,8)]
    print(job,'head',len(ids)if head else 0,'tail',len(perf),*stats,flush=True)
    return [len(perf),*stats]
def run(a):
    records=tasks()
    groups=defaultdict(list)
    for i,(_,old,n,h,m,c,*_)in records.items():
        if a.head or (i not in PILOT and a.after<c<=a.last):
            groups[i//48].append(i)
    dest=a.dest/a.folder
    dest.mkdir(exist_ok=True)
    sums=[]
    for g,ids in sorted(groups.items()):
        if a.head or a.chunk==0:
            sums.append(save(dest,f'{a.prefix}{g:03}',g,ids,records,a.head,a.last))
        else:
            block=[];score=0
            for i in ids:
                c=records[i][5]
                if block and score+c>a.chunk:
                    sums.append(save(dest,f'{a.prefix}{block[0]:04}',g,block,records,False,a.last))
                    block=[];score=0
                block.append(i);score+=c
            if block:sums.append(save(dest,f'{a.prefix}{block[0]:04}',g,block,records,False,a.last))
    print('total',len(sums),*map(sum,zip(*sums)),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--folder',default='Preflight')
    p.add_argument('--prefix',default='V')
    p.add_argument('--head',action='store_true')
    p.add_argument('--after',type=int,default=-1)
    p.add_argument('--last',type=int,default=350)
    p.add_argument('--chunk',type=int,default=0)
    run(p.parse_args())
