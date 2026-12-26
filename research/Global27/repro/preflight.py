"""Find and print small certificates for local rejection without profiles.

Each argument to locate() specifies an order-23 core and two successive
border numbers in lexicographic generation order. All of the static
arithmetic is independently checked by Lean.
"""
from deep import parents,expand,components,child
from local_words import PRIMES,mark
from frame import decimal,flat,frame,show
from functools import lru_cache
from pathlib import Path
import sys

@lru_cache(None)
def tags(p):
    if p==2:
        return [1,3,5,7,2,6,10,14]
    u=next(j for j in range(2,p)if pow(j,(p-1)//2,p)>1)
    return [1,u,p,u*p]

def bad(g):
    _,_,D,_=components(g)
    for p in PRIMES:
        h=sum(mark(p,a*b)for a,b in zip(D,D[1:]))
        if not any((h+mark(p,D[-1]*e)+mark(p,e))%4==0 for e in tags(p)):
            yield p

@lru_cache(None)
def source(j):
    g=parents(j,23)
    return g,expand(g)[1]

def locate(j,i,l):
    g,L=source(j)
    m=child(g,L[i][0])
    h=child(m,expand(m)[1][l][0])
    return h

def scan(j,cap):
    p,L=source(j)
    for i,(x,e) in enumerate(L[:cap]):
        g=child(p,x)
        for l,(y,f) in enumerate(expand(g)[1]):
            h=child(g,y)
            r=list(bad(h))
            if r:
                print(j,i,l,r,flush=True)

def render(records,dest):
    body='''import Global27.Prune

/-! Generated from Global27/repro/preflight.py. -/
namespace Global27.Packed.Examples
set_option maxHeartbeats 500000000
set_option maxRecDepth 60000

'''
    for j,i,l in records:
        g=locate(j,i,l)
        k=next(bad(g))
        box,_=show(frame(g))
        key=f'Local{j}_{i}_{l}'
        s='Sensor.two' if k==2 else f'Sensor.odd residue{k}'
        body+=f'''def {key} : List ℕ := [{decimal(flat(g))}]

theorem solved{key} : Solved 25 {key} :=
  preflight (S:=[{s}]) (L:=[{box}]) (by decide +kernel)

'''
        print('job',j,i,l,'excluded by',k)
    body+='end Global27.Packed.Examples\n'
    with open(dest,'x')as f:f.write(body)

if __name__=='__main__':
    if sys.argv[1]=='scan':
        scan(int(sys.argv[2]),int(sys.argv[3]))
    else:
        render([tuple(map(int,r.split(',')))for r in sys.argv[2:]],Path(sys.argv[1]))
