"""Generate 7-slot sparse filters and the exact retained layer."""
from axis import *
from rankgen import proposal
from produce import encode_cols

def encode(g):
    code=0
    for j,c in enumerate(g):
        assert len(c)<=7
        for k,(i,x) in enumerate(c):
            assert 0<=i<32 and -4<=x<=3 and (i or x!=-4)
            code|=(i+32*(x+4))<<(56*j+8*k)
    return code

def tag(g,cert):
    r=len(g)
    point,pick,k,bits=cert
    m=point|(pick<<5)|(k<<(5+r))|(bits<<(10+r))
    return 1+2*(encode(g)+(m<<(56*r)))

def emit_bank(dest,r,keys):
    with (dest/f'Fit{r}.lean').open('w') as file:
        print('import Cover.Kernel\n\nnamespace Upper29.Cover\n',file=file)
        print(f'namespace FitTree{r}',file=file)
        x=banks.balanced(file,keys,lambda z:f'(.leaf {banks.integer(z)})',64)
        print(f'noncomputable def root : Bank := {x}\nend FitTree{r}\n',file=file)
        print(f'noncomputable def fit{r} : Layer := ⟨{len(keys)},FitTree{r}.root⟩',file=file)
        print('\nend Upper29.Cover',file=file)

def generate(src,dest,r,chunk):
    rows=emit.load(src,r)
    selected=[];keys=[];codes=[]
    for i,row in enumerate(rows):
        g=row['g']
        val=proposal(g)
        if val is None:
            codes.append(2*len(selected))
            selected.append(i)
            keys.append(banks.stamp(g))
        else:
            codes.append(tag(g,val))
    assert selected==list(map(int,(src/f'passed{r}.txt').read_text().split()))
    emit_bank(dest,r,keys)
    print('filter',r,'total',len(rows),'kept',len(selected),'rejected',len(rows)-len(selected),flush=True)
    (dest/'Filters').mkdir(exist_ok=True,parents=True)
    (dest/'Cuts').mkdir(exist_ok=True,parents=True)
    pieces=[]
    pieces_proof={}
    offsets=[0]
    for code in codes:offsets.append(offsets[-1]+int(code%2==0))
    for k in range(0,len(rows),chunk):
        p=codes[k:k+chunk]
        j=k//chunk
        lines=['import Cover.FilterKernel',f'import Cover.Bank{r}',f'import Cover.Fit{r}',
               'import Global29.RankSlice','','namespace Upper29.Cover.Filter','open Global29',
               'set_option maxHeartbeats 50000000','set_option maxRecDepth 20000','']
        proofs=[]
        i=k
        while i < k+len(p):
            g=rows[i]['g']
            if codes[i]%2 and max(map(len,g))>5:
                code=codes[i]
                lines.append(emit.proof(f'pass{i}',f'check bank{r} fit{r} {r} {i} [{hex(code)}]'))
                proofs.append((i,f'(checked pass{i})'))
                i+=1
                continue
            vals=[];l=i
            while l<min(i+32,k+len(p)):
                h=rows[l]['g']
                if codes[l]%2:
                    if max(map(len,h))>5:break
                    m=mark(h)
                    f=next((idx for idx,c in enumerate(h)if c),r)
                    vals.append(f'some ⟨{f},{hex(encode_cols(h[f:]))},{m}⟩')
                else:vals.append('none')
                l+=1
            assert vals
            lines.append(f'noncomputable def tags{i} : List (Option RankCert) := '+emit.ls(vals))
            lines.append(emit.proof(f'pass{i}',f'rankSlice bank{r} fit{r} {r} {i} {offsets[i]} {len(vals)} tags{i}'))
            proofs.append((i,f'(rank_slice pass{i})'))
            i=l
        lines+=['','end Upper29.Cover.Filter','']
        (dest/'Filters'/f'Q{j:04}.lean').write_text('\n'.join(lines))
        pieces_proof[j]=divide(proofs,lambda z:z[1],lambda k,x,y:f'(Retain.merge {x} {y})')
        pieces.append((k,j,len(p)))
    groups=[]
    for l in range(0,len(pieces),16):
        p=pieces[l:l+16]
        j=l//16
        lines=[f'import Cover.Filters.Q{x:04}' for k,x,c in p]
        lines+=['import Cover.Filter','','namespace Upper29.Cover.Filter','open Global29',
                'set_option maxHeartbeats 6000000','set_option maxRecDepth 20000','']
        for k,x,n in p:
            lines.append(f'theorem part{x:04} : Retain bank{r} fit{r} {r} {k} {n} := {pieces_proof[x]}')
        proof=divide(p,lambda z:f'part{z[1]:04}',lambda k,x,y:f'(Retain.merge {x} {y})')
        n=sum(x[2] for x in p)
        k=p[0][0]
        name=f'group{j:03}'
        lines+=['',f'theorem {name} : Retain bank{r} fit{r} {r} {k} {n} :=','  '+proof,
                '','end Upper29.Cover.Filter','']
        (dest/'Cuts'/f'C{j:03}.lean').write_text('\n'.join(lines))
        groups.append((k,name))
    proof=divide(groups,lambda z:z[1],lambda k,x,y:f'(Retain.merge {x} {y})')
    lines=[f'import Cover.Cuts.C{j:03}' for j in range(len(groups))]
    lines+=['','namespace Upper29.Cover.Filter','open Global29','',
            f'theorem retain{r} : Retain bank{r} fit{r} {r} 0 bank{r}.size :=',
            '  '+proof,'','end Upper29.Cover.Filter','']
    (dest/f'Retain{r}.lean').write_text('\n'.join(lines))
    print('pieces',len(pieces),'groups',len(groups),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('src',type=Path)
    ap.add_argument('--dest',type=Path,default=HERE)
    ap.add_argument('--r',type=int,default=27)
    ap.add_argument('--chunk',type=int,default=128)
    a=ap.parse_args()
    generate(a.src,a.dest,a.r,a.chunk)
