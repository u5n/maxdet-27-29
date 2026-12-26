"""Assemble the verified registry and the omitted cases with explicit proofs.

Use the two logs produced by harvest.py and sheets.py. Their information
only selects proof names, module boundaries, and numeral proposals.
"""
from pathlib import Path
import argparse
from bridge import divide
from prefix import HERE

SCHUR={8,11,41,43,48,51,92,93}
MATCH=44
DRY={246,306,307,331}

def load(plan,harvest):
    idx={}
    keys={}
    for z in plan.read_text().splitlines():
        a=z.split()
        if len(a)!=4 or not a[0].isdigit():continue
        i,n=map(int,a[:2])
        for j in range(i,i+n):idx[j]=i
    for z in harvest.read_text().splitlines():
        a=z.split()
        if len(a)!=9 or not a[0].isdigit():continue
        keys[int(a[0])]=int(a[6])
    assert sorted(idx)==sorted(keys)==[i for i in range(8084)if i!=MATCH]
    return idx,keys

def save(path,lines):
    a='\n'.join(lines)
    if not path.exists()or a!=path.read_text():path.write_text(a)
def group(dest,idx,keys,name,lo,hi):
    ids=list(range(lo,hi))
    lines=['import Cover.Deck']
    if MATCH in ids:lines.append('import Global29.Matching')
    if SCHUR.intersection(ids):lines.append('import Global29.SchurCases')
    files=sorted(set(idx[i]for i in ids if i!=MATCH and i not in SCHUR))
    lines+=[f'import Cover.Sheets.H{i:04}'for i in files]
    lines+=[f'import Cover.Pairs.A{i:04}'for i in sorted(DRY.intersection(ids))]
    lines+=['','namespace Upper29.Cover.Ends','open Global29',
           'set_option maxRecDepth 10000','set_option maxHeartbeats 10000000','']
    work=[]
    for i in ids:
        if i in SCHUR or i==MATCH:
            bad='Matching.reject44 sx c place'if i==MATCH else f'Schur.reject{i} c mx place big'
            what=f'Deck.reject (k:={i}) (by intro X R w i j sx fit c big mx place pair; exact ({bad}).elim)'
        elif i in DRY:
            what=f'Deck.noPair s{i:04}_ok a{i:04}_ok (by decide +kernel)'
        elif not keys[i]:what=f'Deck.noWord s{i:04}_ok rfl'
        else:
            what=f'Deck.entry s{i:04}_ok {keys[i]} rfl'
            work.append(i)
        lines+=[f'noncomputable def job{i:04} : Deck {i} {i+1} := {what}']
    proof=divide([(i,)for i in ids],lambda x:f'job{x[0]:04}',lambda k,x,y:f'(Deck.merge {x} {y})')
    lines+=['',f'noncomputable def deck{name} : Deck {lo} {hi} :=','  '+proof,
            '','end Upper29.Cover.Ends','']
    save(dest/'Decks'/f'D{name}.lean',lines)
    return (lo,name,len(work),sum(keys[i]for i in work))

def run(dest,chunk,plan,harvest):
    idx,keys=load(plan,harvest)
    (dest/'Decks').mkdir(exist_ok=True)
    groups=[group(dest,idx,keys,f'{i//chunk:03}',i,min(i+chunk,8084))for i in range(0,8084,chunk)]
    proof=divide(groups,lambda x:f'deck{x[1]}',lambda k,x,y:f'(Deck.merge {x} {y})')
    n=sum(t[2]for t in groups)
    m=sum(t[3]for t in groups)
    lines=[f'import Cover.Decks.D{t[1]}'for t in groups]
    lines+=['','namespace Upper29.Cover.Ends','set_option maxRecDepth 30000',
            'set_option maxHeartbeats 40000000','',
            'noncomputable def deck : Deck 0 fit27.size :=','  '+proof,'',
            'private theorem counted {l h : ℕ} (d : Deck l h) (n : ℕ) (e : d.count=n) :',
            '    d.rows.length = n := d.length.trans e','',
            'private theorem weighed {l h : ℕ} (d : Deck l h) (n : ℕ) (e : d.words=n) :',
            '    Weight d.rows = n := d.size.trans e','',
            f'theorem deck_length : deck.rows.length = {n} := counted deck {n} rfl','',
            f'theorem deck_weight : Weight deck.rows = {m} := weighed deck {m} rfl','',
            'end Upper29.Cover.Ends','']
    save(dest/'Decks.lean',lines)
    print('groups',len(groups),'jobs',n,'registered words',m,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--chunk',type=int,default=96)
    p.add_argument('--plan',type=Path,default=HERE.parent/'logs/round2/sheet-groups.log')
    p.add_argument('--harvest',type=Path,default=HERE.parent/'logs/round2/harvest.log')
    a=p.parse_args();run(a.dest,a.chunk,a.plan,a.harvest)
