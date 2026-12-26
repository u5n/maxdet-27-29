"""Independent decoding and exact archive comparison for all 22,566 terminal labels."""
from pathlib import Path
from ast import literal_eval
import collections,math,gzip,hashlib,re,sys
HERE=Path(__file__).resolve().parent
A=HERE.parents[1]/'Archive29'
sys.path.insert(0,str(A))
from verify_inputs import unpack,matrix,bareiss,REFERENCE
if not __debug__:raise RuntimeError('assertions required')

def square(rows):
    return tuple(map(tuple,rows))
def byrow(path):
    for u in re.findall(r'⟨(\d+, \d+, .*?(?:true|false))⟩',path.read_text()):
        vals=literal_eval(u.replace('true','True').replace('false','False'))
        assert len(vals)==15
        i,k,_,tail,labels,blocks,shift=vals[:7]
        b=matrix(5,blocks,2+len(tail))
        q=unpack(5,labels,29,False)
        g=square([[b[a][b1]+shift*(j==l) for l,b1 in enumerate(q)]for j,a in enumerate(q)])
        yield i,k,g,None
def records():
    for src in sorted((HERE/'Data').glob('L*.lean')):
        for u in re.findall(r'⟨(\d+,\d+,[^⟩]*)⟩',src.read_text()):
            i,k,z,offsets,edges,scale,w,vec,extra=literal_eval(u)
            g=[[29 if a==b else 1 for b in range(29)]for a in range(29)]
            for j in range(z,29):
                info=(offsets>>(12*(j-z)))&4095
                for h in range(info&31):
                    code=edges>>(8*((info>>5)+h))&255
                    g[code&31][j]+=4*((code>>5)-4)
            yield 'odd',i,k,square(g),None
    for src in sorted((HERE/'Mod').glob('M*.lean')):
        for rec in byrow(src):yield 'mod',*rec
    old=[r for path in [*sorted((A/'Data').glob('P*.lean')),A/'ExtraData.lean']for r in byrow(path)]
    assert len(old)==1994
    positions=literal_eval(re.search(r'previous : List ℕ := (.*)',(HERE/'All.lean').read_text())[1])
    for j in positions:yield 'old',*old[j]
    for rec in byrow(HERE/'Mixed.lean'):yield 'ineq',*rec
    doc=(HERE/'Mixed.lean').read_text()
    for u in re.findall(r'⟨(\d+,0x[\da-f]+,0x[\da-f]+)⟩',doc):
        i,d,b=literal_eval(u)
        q=unpack(3,d,29,False)
        m=matrix(4,b,6)
        g=square([[1+4*m[a][b1]+28*(j==l)for l,b1 in enumerate(q)]for j,a in enumerate(q)])
        yield 'small',i,0,g,None
    for ident,omitted,cols,out in re.findall(r'⟨(\d+),(\d+),⟨(\[.*?\])⟩,(0x[\da-f]+),⟨',doc):
        u=literal_eval(cols)
        edges=unpack(4,int(out,16),28)
        g=[[28*(a==b)+1+4*dict(c).get(b,0)for b in range(28)]+[1+4*edges[a]]for a,c in enumerate(u)]
        g.append([1+4*x for x in edges]+[29])
        yield 'mask',int(ident),0,square(g),int(omitted)

def verify():
    rows=list(records())
    seen={i:(k,g,j)for mode,i,k,g,j in rows}
    assert sorted(seen)==list(map(int,(HERE/'indices.txt').read_text().split())) and len(seen)==len(rows)==22566
    print(dict(collections.Counter(r[0]for r in rows)),flush=True)
    sha=hashlib.sha256()
    with gzip.open(HERE.parents[2]/'order29.txt.gz')as f:
        for i,line in enumerate(f):
            sha.update(line)
            if i not in seen:continue
            k,g,j=seen.pop(i)
            d,*v=map(int,line.split())
            assert math.isqrt(d)**2==d and 4429211904320**2<d and (k==0 or k*k==d)
            perm=[x for x in range(29)if x!=j]+([]if j is None else [j])
            for a,x in enumerate(perm):
                for b,y in enumerate(perm):
                    x0,y0=max(x,y),min(x,y)
                    assert g[a][b]==(29 if x==y else v[x0*(x0-1)//2+y0]),(i,a,b)
            assert bareiss([list(r)for r in g])==d*4**28,i
    assert not seen and i==1062988
    assert hashlib.sha256((HERE.parents[2]/'order29.txt.gz').read_bytes()).hexdigest()==REFERENCE
    print('SHA256 uncompressed',sha.hexdigest())
    print(len(rows),'all decoded entries and Bareiss determinants equal the archive labels.')
    print('This external check does not imply completeness.')
if __name__=='__main__':verify()
