"""Make checked Lean chunks. The record index is a label, not a trusted input.
Each proof statement includes the matrix itself via base-64 packed rows."""
import gzip,math,sys
from pathlib import Path
from itertools import islice

def cert(g,k,i,p,t):
    n=len(g)
    d=k<<(n-1)
    # solve G*v = 4*k^2*e_i using a fraction-free triangular elimination
    a=[r+[4*k*k*int(j==i)] for j,r in enumerate(g)]
    div=1
    for j in range(n-1):
        y=a[j][j]
        for m in range(j+1,n):
            z=a[m][j]
            a[m]=[0]*(j+1)+[(y*e-z*f)//div for e,f in zip(a[m][j+1:],a[j][j+1:])]
        div=y
    v=[0]*n
    for j in reversed(range(n)):
        v[j],r=divmod(a[j][n]-sum(x*y for x,y in zip(a[j],v)),a[j][j])
        assert not r
    h=(1<<(n-3))*(t*pow(1<<(n-3),-1,p)%p)
    u=[h*z%(p*d) for z in v]
    w=[(z+p//2)%p-p//2 for z in u]
    def prod(x):
        return [sum(y*z for y,z in zip(r,x)) for r in g]
    assert all(z%(d*p)==0 for z in prod(u))
    assert sum(w)%2 and sum(x*y for x,y in zip(prod(w),w))<n*p*p
    return d,u,w

def items(n,ref,search):
    matches=iter(search.read_text().splitlines())
    i,row,p,t=map(int,next(matches).split())
    cutoff={27:198087192576,29:4429211904320}[n]
    with gzip.open(ref,'rb') as f:
        for idx,ln in enumerate(f):
            if idx!=i:continue
            val,*a=map(int,ln.split())
            k=math.isqrt(val)
            assert k*k==val
            if k>cutoff:
                g=[[n*int(i==j) for j in range(n)] for i in range(n)]
                vals=iter(a)
                for l in range(n):
                    for m in range(l):g[l][m]=g[m][l]=next(vals)
                d,u,w=cert(g,k,row,p,t)
                packed=[sum((x+28)<<(6*j) for j,x in enumerate(r)) for r in g]
                rows=sum(x<<(6*n*j) for j,x in enumerate(packed))
                assert all(0<=x<2**128 for x in u) and all(abs(x)<2**47 for x in w)
                uu=sum(x<<(128*j) for j,x in enumerate(u))
                ww=sum((x+2**47)<<(48*j) for j,x in enumerate(w))
                yield f'  ⟨{i}, {d}, {hex(rows)}, {p}, {hex(uu)}, {hex(ww)}⟩'
            nxt=next(matches,None)
            if not nxt:return
            i,row,p,t=map(int,nxt.split())

def write(n,ref,hits,count,width,path):
    if not __debug__:raise RuntimeError('Assertions required')
    cases=list(islice(items(n,ref,hits),count))
    assert len(cases)==count
    out=['import Exact.Checks','','namespace Exact','']
    for j in range(0,len(cases),width):
        name=f'cases{n}i{j}'
        out.extend([f'def {name} : List Item := [',',\n'.join(cases[j:j+width])+']',
            'set_option maxRecDepth 20000 in','set_option maxHeartbeats 60000000 in',
            f'theorem checked{n}i{j} : Refuted {n} {name} := by',
            '  apply sound_batch','  decide +kernel',''])
    out.extend([f'#print axioms checked{n}i{j}','end Exact'])
    path.write_text('\n'.join(out)+'\n',encoding='utf8',newline='\n')
    print(n,len(cases),'proofs in groups of',width,'file',path,flush=True)
if __name__=='__main__':
    n,ref,hits,count,width,path=sys.argv[1:]
    write(int(n),Path(ref),Path(hits),int(count),int(width),Path(path))
