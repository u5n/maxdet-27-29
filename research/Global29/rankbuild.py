"""Generate exact rank-rejection slices from the complete 26-point bank."""
import argparse
from pathlib import Path
import hashlib
from produce import load_bank,decode,encode_cols,now,put
from rankgen import mark

HERE=Path(__file__).resolve().parent


def table(dest,keys):
    out=['import Cover.Kernel','','namespace Global29','open Upper29.Cover','','namespace TreeFit26']
    n=0
    def tree(A):
        nonlocal n
        if len(A)==1:return f'(.leaf {put(A[0])})'
        a,b=tree(A[::2]),tree(A[1::2])
        branch=f'(.fork {a} {b})'
        if len(A)<64:return branch
        name=f'n{n}';n+=1
        out.append(f'noncomputable def {name} : Bank := {branch}')
        return name
    root=tree(keys)
    out += [f'noncomputable def root : Bank := {root}','end TreeFit26','',
        f'noncomputable def fit26 : Layer := ⟨{len(keys)},TreeFit26.root⟩','','end Global29','']
    (dest/'Fit26.lean').write_text('\n'.join(out))


def propose(g):
    w=mark(g)
    if w is None:return None
    f=next((i for i,c in enumerate(g) if c),len(g))
    z=encode_cols(g[f:])
    return f'some ⟨{f},{hex(z)},{w}⟩'


def shard(dest,start,idx,items,chunk):
    out=['import Cover.Bank26','import Global29.Fit26','import Global29.RankSlice','',
         'namespace Global29','open Upper29.Cover','set_option maxHeartbeats 50000000',
         'set_option maxRecDepth 20000','']
    for i in range(0,len(items),chunk):
        rows=items[i:i+chunk]
        j=start+i
        txt=',\n  '.join(z or 'none' for z in rows)
        out += [f'noncomputable def marks{j} : List (Option RankCert) := [\n  {txt}]',
                f'theorem marksOk{j} : rankSlice bank26 fit26 26 {j} {idx} {len(rows)} marks{j} = true := by decide +kernel','']
        idx+=rows.count(None)
    out+=['end Global29','']
    (dest/'Ranks'/f'Q{start:05}.lean').write_text('\n'.join(out))


def generate(dest,block=128,chunk=8):
    keys=load_bank(26)
    (dest/'Ranks').mkdir(parents=True,exist_ok=True)
    keep=[]
    for i in range(0,len(keys),block):
        rows=[propose(decode(26,z)) for z in keys[i:i+block]]
        shard(dest,i,len(keep),rows,chunk)
        keep.extend(i+j for j,q in enumerate(rows) if not q)
    table(dest,[keys[i] for i in keep])
    (dest/'fits26.txt').write_text('\n'.join(map(str,keep))+'\n')
    print(now(),'source',len(keys),'kept',len(keep),'rejected',len(keys)-len(keep))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dest',type=Path,default=HERE)
    args=parser.parse_args()
    generate(args.dest)
