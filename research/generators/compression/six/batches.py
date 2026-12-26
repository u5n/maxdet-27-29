from itertools import combinations_with_replacement
from pathlib import Path
from math import prod
dest=Path('maxdet-27-29/research/Six29')
dest.joinpath('Scan').mkdir(exist_ok=True)
cost={}
for line in open('work/six/cost.log'):
 if ' cost ' not in line:continue
 shape,row=line.split(' cost ')
 t,u,v,g=map(int,row.split())
 cost[tuple(map(int,shape.split()))]=t+v*2+u//5+80
threshold=5600
acc=0;pages=[];P=[]
for shape in (s[::-1]for s in combinations_with_replacement(range(1,30),6)if sum(s)==29):
 if acc and acc+cost[shape]>threshold:
  pages.append(P);P=[];acc=0
 P.append(shape)
 acc+=cost[shape]
if P:pages.append(P)
for i,P in enumerate(pages):
 name=f'{i:02d}'
 with open(dest/f'Scan/B{name}.lean','w')as f:
  print(f'''import Six29.Tiles
namespace Six29.Scalar

def page{name} : List Shape := [''',end='',file=f)
  print(',\n  '.join('⟨'+','.join(map(str,s))+'⟩'for s in P)+']\n',file=f)
  print('set_option maxHeartbeats 100000000\nset_option maxRecDepth 16000\n',file=f)
  if len(P)>1 or cost[P[0]]<=threshold:
   print(f'theorem test{name} : page{name}.all level1 = true := by decide +kernel',file=f)
  else:
   s=P[0];H=prod(a+28 for a in s)
   zs=[x for x in range(-27,29,4)if x*x*s[1]*s[2]*H<=(H-734003200)*(28+s[1])*(28+s[2])]
   print(f'def single{name} : Shape := ⟨'+','.join(map(str,s))+'⟩\n',file=f)
   for k,z in enumerate(zs):
    print(f'theorem tile{name}_{k} : tile single{name} ({z}) = true := by decide +kernel',file=f)
   print(f'\ntheorem test{name} : page{name}.all level1 = true := by\n  apply tiles single{name}',file=f)
   print(f'  let s := single{name}\n  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = {zs} := by unfold s; decide +kernel\n  rw [eq]',file=f)
   print('  simp only [List.all_cons,List.all_nil,'+','.join(f'tile{name}_{j}'for j in range(len(zs)))+',Bool.and_self]',file=f)
  print('\nend Six29.Scalar',file=f)
with open(dest/'Checked.lean','w')as f:
 for i in range(len(pages)):print(f'import Six29.Scan.B{i:02d}',file=f)
 print('\nnamespace Six29.Scalar\nset_option maxRecDepth 32000\nset_option maxHeartbeats 30000000',file=f)
 print('theorem tested : shapes.all level1 = true := by',file=f)
 print('  have e : shapes = '+' ++\n      '.join(f'page{i:02d}'for i in range(len(pages)))+' := by decide +kernel',file=f)
 print('  rw [e]',file=f)
 print('  simp only [List.all_append, '+',\n    '.join(f'test{i:02d}'for i in range(len(pages)))+', Bool.and_self]',file=f)
 print('\nend Six29.Scalar',file=f)
print(len(pages),sum(cost.values()))
