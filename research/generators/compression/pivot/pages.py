from pathlib import Path
from itertools import product
from collections import Counter
from snippet import parse,snippet
out=Path('maxdet-27-29/research/Pivot')
data=parse()
cost=Counter()
for line in Path('work/pivot/cost.tsv').read_text().splitlines():
    r,x,y,z,u,v,w,sz,c=map(int,line.split())
    if r==3: cost[(x,y,z)] += 98+c*3
    if r==4: cost[(x,y,z,u,v)] += 686+c*3
small=(-3,1)
full=(-11,-7,-3,1,5,9,13)
keys=list(product(small,small,full))+list(product(small,small,full,small,full))
weights={k:cost[k]+(30 if len(k)==3 else 170) for k in keys}
totals=[0]*54
pages=[[] for _ in totals]
for i,k in sorted(enumerate(keys),key=lambda ik:-weights[ik[1]]):
    j=totals.index(min(totals))
    pages[j].append((i,k));totals[j]+=weights[k]
def fmt(k):return ' '.join(f'({x})' if x<0 else str(x) for x in k)
print('test page costs',totals)
for j,page in enumerate(pages):
    s='import Pivot.Kernel\nnamespace Pivot.Scalar\n\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 16000\n\n'
    for i,k in page:
        name='three' if len(k)==3 else 'line'
        if name=='three':
            if k in data and data[k][0]>350:
                s+=snippet(str(i),k,data[k]).replace('theorem test'+str(i)+' :','theorem checked'+f'{i:03d}'+' :')
            else:
                s+=f'theorem checked{i:03d} : {name} {fmt(k)} = true := by decide +kernel\n'
        elif weights[k]<1550:
            s+=f'theorem checked{i:03d} : {name} {fmt(k)} = true := by decide +kernel\n'
        else:
            for idx,w in enumerate(full):
                tag=f'{i:03d}W{idx}'
                key=k+(w,)
                if key in data and data[key][0]>220:
                    s+=snippet(tag,key,data[key])
                else:
                    s+=f'theorem test{tag} : four {fmt(key)} = true := by decide +kernel\n'
            s+=f'theorem checked{i:03d} : line {fmt(k)} = true := by\n  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,\n    '+','.join(f'test{i:03d}W{idx}' for idx in range(len(full)))+']\n' 
    s+='\nend Pivot.Scalar\n'
    (out/'Scan'/f'P{j:02d}.lean').write_text(s)
s=''.join(f'import Pivot.Scan.P{j:02d}\n' for j in range(len(pages)))
s+='''
namespace Pivot.Scalar
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem checkedThree : (first.all fun x => first.all fun y =>
    alphabet.all fun z => three x y z) = true := by
  simp only [first,alphabet,List.all_cons,List.all_nil,Bool.and_self,
'''
s+=',\n'.join('    '+','.join(f'checked{i:03d}' for i in range(j,j+7))for j in range(0,28,7))+']\n'
for n,(x,y) in enumerate(product(small,small)):
    s+=f'''
theorem checked{n}XY : (alphabet.all fun z => first.all fun u =>
    alphabet.all fun v => line {fmt((x,y))} z u v) = true := by
  simp only [first,alphabet,List.all_cons,List.all_nil,Bool.and_self,
'''
    s+=',\n'.join('    '+','.join(f'checked{i:03d}' for i in range(j,j+7))for j in range(28+n*98,28+(n+1)*98,7))+']\n'
s+='''
private theorem combine (f : Int → Int → Bool)
    (a : f (-3) (-3) = true) (b : f (-3) 1 = true) (c : f 1 (-3) = true) (d : f 1 1 = true) :
    (first.all fun x => first.all fun y => f x y) = true := by
  simp only [first,List.all_cons,List.all_nil,a,b,c,d,Bool.and_self]

theorem checkedFour : (first.all fun x => first.all fun y =>
    alphabet.all fun z => first.all fun u => alphabet.all fun v => line x y z u v) = true := by
  exact combine (fun x y => alphabet.all fun z =>
    first.all fun u => alphabet.all fun v => line x y z u v)
    checked0XY checked1XY checked2XY checked3XY

#print axioms checkedThree
#print axioms checkedFour
end Pivot.Scalar
'''
(out/'Checked.lean').write_text(s)
