#!/usr/bin/env python3
"""Generate disjoint node batches, with dead ends first.

Expects the beginning of the transition to have been rendered with
shards.py and batch width 48. The remaining batches only reorder existing
one-parent obligations. Inputs and counts are audited by the generated
Lean declarations.
"""
import sys
from pathlib import Path
from pages import cat,source,dest,step,listing,decimal,page_block,store,read,header
from shards import part

def range_name(f,j):return f'{f}12_{j:03}'

def combine(r,names,stem):
    if len(names)==1:return '',names[0]
    m=len(names)//2
    a,left=combine(r,names[:m],stem+'L')
    b,right=combine(r,names[m:],stem+'R')
    return a+b+f'''def {source(stem)} := {source(left)} ++ {source(right)}
def {dest(stem)} := {dest(left)} ++ {dest(right)}
theorem {step(stem)} : Transfer {r} {source(stem)} {dest(stem)} :=
  combine {step(left)} {step(right)}

''',stem

def generate(D,finish,path,initial):
    path.mkdir(exist_ok=True)
    assert len(D)==12 and len(D[11])==890 and 0<=initial<19
    r=11;tail=list(enumerate(D[r]))[48*initial:]
    names=[part(12,i)for i in range(initial)]
    for group in ('Stop','Next'):
        todo=[(i,p) for i,p in tail if bool(p[1])==(group=='Next')]
        print(group,'parents',len(todo))
        for j,start in enumerate(range(0,len(todo),48)):
            label=range_name(group,j);names.append(label)
            body=header('Rapid').replace('repro/pages.py','repro/waves.py')
            ns=[]
            for i,p in todo[start:start+48]:
                item=f'W11_{i:05}';ns.append(item)
                body+=page_block(r,item,[p]).replace('  stream (V:=','  rapid (V:=')
            txt,n=combine(r,ns,'Assemble'+label);body+=txt
            body+=f'''def {source(label)} := {source(n)}
def {dest(label)} := {dest(n)}
theorem {step(label)} : Transfer {r} {source(label)} {dest(label)} :=
  @{step(n)}

'''
            store(path/f'{label}.lean',body)
    body=''.join(f'import Global27.{name}\n'for name in names)
    body+=header('Levels11').replace('repro/pages.py','repro/waves.py')
    txt,n=combine(11,names,'AssembleAll');body+=txt
    body+=f'''def Level12 : List ℕ := {listing(decimal(h)for h in finish)}

theorem frontier12 : Frontier 12 Level12 := by
  have s : Frontier 11 {source(n)} := move (B:={source(n)}) frontier11 (by decide +kernel)
  change Frontier (11+1) Level12
  exact move (B:=Level12) (extend s {step(n)}) (by decide +kernel)

'''
    store(path/'Levels12.lean',body)

if __name__=='__main__':
    with open(sys.argv[1])as f:D,finish=read(f,12)
    generate(D,finish,Path(sys.argv[2]),int(sys.argv[3]))
