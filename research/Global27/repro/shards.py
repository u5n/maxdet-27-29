"""Render sharded transition certificates for one level.

Example from a scratch directory:
    python3 -B /path/to/Global27/repro/shards.py edges.data 11 hints11 56
"""
from pages import cat,header,source,dest,step,marks,listing,decimal,page_block,store,read
from pathlib import Path
import sys

def part(next,j):return f'Part{next:02}_{j:03}'

def shards(D,finish,path,width):
    path.mkdir(exist_ok=True)
    r=len(D)-1
    assert r>=9 and 0<width
    files=[];groups=[]
    P=D[r]
    for j,start in enumerate(range(0,len(P),width)):
        name=part(r+1,j);files.append(name);groups.append(name)
        rapid=r>10
        fast=(r==10 and j>0)
        body=header('Rapid' if rapid else 'FastLink' if fast else 'Stream').replace('repro/pages.py','repro/shards.py')
        ns=[]
        for k,p in enumerate(P[start:start+width],start):
            n=f'W{r:02}_{k:05}'
            ns.append(n)
            body+=page_block(r,n,[p])
        if rapid:body=body.replace("  stream (V:=", "  rapid (V:=")
        if fast:body=body.replace("  stream (V:=", "  fastPass (V:=")
        txt,n=cat(r,ns);body+=txt
        body+=f'''def {source(name)} := {source(n)}
def {dest(name)} := {dest(n)}
theorem {step(name)} : Transfer {r} {source(name)} {dest(name)} :=
  @{step(n)}

'''
        store(path/f'{name}.lean',body)
    imports=''.join(f'import Global27.{n}\n'for n in files)
    body=imports+header(f'Levels{r:02}').replace('repro/pages.py','repro/shards.py')
    txt,n=cat(r,groups);body+=txt
    body+=f'def {marks(r+1)} : List ℕ := {listing(decimal(h)for h in finish)}\n'
    body+=f'''theorem frontier{r+1} : Frontier {r+1} {marks(r+1)} := by
  have s : Frontier {r} {source(n)} := move (B:={source(n)}) frontier{r} (by decide +kernel)
  change Frontier ({r}+1) {marks(r+1)}
  exact move (B:={marks(r+1)}) (extend s {step(n)}) (by decide +kernel)

'''
    store(path/f'Levels{r+1:02}.lean',body)

if __name__=='__main__':
    with open(sys.argv[1]) as data:D,finish=read(data,int(sys.argv[2]))
    shards(D,finish,Path(sys.argv[3]),int(sys.argv[4]))
