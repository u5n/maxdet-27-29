"""Balanced assembly of the complete 26-to-27 tables."""
from pathlib import Path
import argparse,re
from prefix import HERE

def divide(rows,term,join):
    if len(rows)==1:return term(rows[0])
    k=len(rows)//2
    return join(rows[k][0],divide(rows[:k],term,join),divide(rows[k:],term,join))

def make(dest,group,contents):
    refs=[x for file,rows in contents for x in rows]
    lo,hi=refs[0][0],refs[-1][0]+1
    lines=['import Cover.Ledger','import Global29.Left26']
    lines+=['import Cover.Tables.'+file for file,rows in contents]
    lines+=['','namespace Upper29.Cover.Sprint','open Global29',
      'set_option maxHeartbeats 12000000','set_option maxRecDepth 20000','']
    name=f'ledger{group:03}'
    table=divide(refs,lambda x:f'(.one ⟨n26_{x[1]},book_{x[1]}⟩)',
        lambda k,x,y:f'(.pair {k} {x} {y})')
    lines+=[f'noncomputable def {name} : Ledger := {table}']
    proof=divide(refs,lambda x:f'(Checked.one (src:=left26) (i:={x[0]}) (ready ok_26_{x[1]} (by decide +kernel)))',
        lambda k,x,y:f'(Checked.merge {x} {y})')
    lines+=['',f'theorem {name}_ok : Checked left26 {name} {lo} {hi} :=', '  '+proof,
        '','end Upper29.Cover.Sprint','']
    (dest/f'B{group:03}.lean').write_text('\n'.join(lines))
    return lo,group,name

def run(dest,chunk):
    index=0
    parts=[]
    for path in sorted((dest/'Tables').glob('T*.lean')):
        src=path.read_text()
        found=re.findall(r'theorem ok_26_(\d+) : ',src)
        assert found,path
        parts.append((path.stem,list(enumerate(map(int,found),index))))
        index+=len(found)
    ids=[x[1]for nm,v in parts for x in v]
    expected=list(map(int,(HERE.parent/'Global29/indices26.txt').read_text().split()))
    assert ids==expected
    (dest/'Bridges').mkdir(exist_ok=True,parents=True)
    groups=[make(dest/'Bridges',i//chunk,parts[i:i+chunk])for i in range(0,len(parts),chunk)]
    lines=[f'import Cover.Bridges.B{i:03}'for l,i,t in groups]
    lines+=['','namespace Upper29.Cover.Sprint','open Global29','']
    table=divide(groups,lambda x:x[2],lambda k,x,y:f'(.pair {k} {x} {y})')
    proof=divide(groups,lambda x:x[2]+'_ok',lambda k,x,y:f'(Checked.merge {x} {y})')
    lines+=['noncomputable def ledger : Ledger := '+table,'',
        'theorem ledger_ok : Checked left26 ledger 0 left26.size :=','  '+proof,
        '','end Upper29.Cover.Sprint','']
    (dest/'Index.lean').write_text('\n'.join(lines))
    print('tables',len(parts),'rows',len(ids),'groups',len(groups),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dest',type=Path,default=HERE)
    ap.add_argument('--chunk',type=int,default=24)
    a=ap.parse_args();run(a.dest,a.chunk)
