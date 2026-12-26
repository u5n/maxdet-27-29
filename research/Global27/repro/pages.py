"""Render small-order transition certificates. No input is trusted by Lean.

Usage from a fresh directory after running edges N to produce edges.data:
    python -B research/Global27/repro/pages.py edges.data 7 Levels07.lean
    python -B research/Global27/repro/pages.py edges.data 8 Levels08.lean 7
An optional final parameter indicates the level already covered by a previous file.
"""
from edges import parsed
from frame import frame,show,flat,code,decimal
from pathlib import Path
import sys,hashlib

def listing(seq):
    return '['+','.join(map(str,seq))+']'

def expr(g,e):
    b,lo=show(frame(g))
    pairs=listing(f'⟨{decimal(code(t))},{decimal(flat(h))},{listing(pi)}⟩' for t,pi,h in e)
    return f'⟨{b},{lo},{pairs}⟩'

def stamp(s):return hashlib.sha256(s.encode()).hexdigest()

def read(data,depth):
    D=[[([], [([],[0],[[27]])])]]+[[] for _ in range(depth-1)]
    for s in data:
        r=int(s.split(' ',1)[0])
        if r>=depth:break
        D[r].append(parsed(s))
    for i,t in enumerate(D):
        if i:
            assert {flat(g) for g,_ in t}==prev
            assert len(t)==len(prev)
        prev={flat(h)for _,e in t for _,_,h in e}
    return D,sorted(prev)

def group(r):return {0:1,1:1,2:3,3:4,4:5,5:4,6:3,7:3,8:2,9:4,10:3,11:2}.get(r,1)

def header(name):
    return f'''import Global27.{name}

/-! Generated from Global27/repro/pages.py. Every transition is checked. -/
namespace Global27.Packed.Pages
set_option maxHeartbeats 500000000
set_option maxRecDepth 60000

'''

def source(n):return f'From{n}'
def dest(n):return f'To{n}'
def step(n):return f'Transfer{n}'
def marks(n):return f'Level{n}'

def page_block(r,n,pages):
    items=',\n    '.join(expr(g,e) for g,e in pages)
    a=listing(decimal(flat(g))for g,_ in pages)
    b=listing(decimal(flat(h))for _,e in pages for _,_,h in e)
    return f'''def {source(n)} : List ℕ := {a}
def {dest(n)} : List ℕ := {b}

theorem {step(n)} : Transfer {r} {source(n)} {dest(n)} :=
  {'pass' if r<9 else 'stream'} (V:=[
    {items}]) (by decide +kernel)

'''

def cat(r,lst):
    if len(lst)==1:return '',lst[0]
    mid=len(lst)//2
    a,x=cat(r,lst[:mid]);b,y=cat(r,lst[mid:])
    n=lst[0]+'x'+lst[-1].split('_')[-1]
    return a+b+f'''def {source(n)} := {source(x)} ++ {source(y)}
def {dest(n)} := {dest(x)} ++ {dest(y)}
theorem {step(n)} : Transfer {r} {source(n)} {dest(n)} :=
  combine {step(x)} {step(y)}

''',n

def store(path,text):
    content=text+'end Global27.Packed.Pages\n'
    print(path,stamp(content),len(content))
    with open(path,'x') as file:file.write(content)

def joint(D,finish,path,first=0):
    assert 0<=first<len(D)
    body=header('Pass' if not first else f'Levels{first:02}')
    if len(D)>9:body='import Global27.Stream\n'+body
    for r,L in enumerate(D):
        if r<first:continue
        key=f'S{r:02}';groups=[]
        sz=group(r)
        for i,k in enumerate(range(0,len(L),sz)):
            n=f'{key}_{i:04}';groups.append(n)
            body+=page_block(r,n,L[k:k+sz])
        content,n=cat(r,groups);body+=content
        a=listing(decimal(x) for x in sorted(flat(g)for g,_ in D[r+1])) if r+1<len(D) else listing(decimal(h)for h in finish)
        body+=f'def {marks(r+1)} : List ℕ := {a}\n'
        prev='seed' if r==0 else f'frontier{r}'
        body+=f"""theorem frontier{r+1} : Frontier {r+1} {marks(r+1)} := by
  have s : Frontier {r} {source(n)} := move (B:={source(n)}) {prev} (by decide +kernel)
  change Frontier ({r}+1) {marks(r+1)}
  exact move (B:={marks(r+1)}) (extend s {step(n)}) (by decide +kernel)

"""
    store(path,body)

if __name__=='__main__':
    with open(sys.argv[1]) as data:D,finish=read(data,int(sys.argv[2]))
    joint(D,finish,Path(sys.argv[3]),int(sys.argv[4]) if len(sys.argv)>4 else 0)
