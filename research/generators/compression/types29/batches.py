"""Partition the 333 shapes, using measured work only to balance proof sizes."""
from itertools import combinations_with_replacement
from pathlib import Path
import ast
dest=Path("maxdet-27-29/research/Types29")
dest.joinpath("Scan").mkdir(exist_ok=True)
k=0
acc=0;pages=[];P=[]
for line in open("work/types29/cost.log"):
 if not line[0].isdigit():continue
 t=int(line.split()[-4])
 shape=ast.literal_eval(line[line.index('('):line.index(')')+1])[::-1]
 cost=t-k+80
 if acc and acc+cost>7300:
  pages.append(P);P=[];acc=0
 P.append(shape)
 acc+=cost
 k=t
if P:pages.append(P)
assert [x for P in pages for x in P]==[s[::-1]for s in combinations_with_replacement(range(1,30),5)if sum(s)==29]
for i,P in enumerate(pages):
 name=f'{i:02d}'
 with open(dest/f"Scan/B{name}.lean",'w')as f:
  print(f'''import Types29.Partitions
namespace Types29.Scalar

def page{name} : List Shape := [''',end='',file=f)
  print(',\n  '.join('⟨'+','.join(map(str,s))+'⟩'for s in P)+']\n',file=f)
  print(f'''set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test{name} : page{name}.all level1 = true := by decide +kernel

end Types29.Scalar''',file=f)
with open(dest/'Checked.lean','w')as f:
 for i in range(len(pages)):print(f'import Types29.Scan.B{i:02d}',file=f)
 print('\nnamespace Types29.Scalar\nset_option maxRecDepth 16000\nset_option maxHeartbeats 5000000',file=f)
 print('theorem tested : shapes.all level1 = true := by',file=f)
 print('  have e : shapes = '+' ++\n      '.join(f'page{i:02d}'for i in range(len(pages)))+' := by decide +kernel',file=f)
 print('  rw [e]',file=f)
 print('  simp only [List.all_append, '+',\n    '.join(f'test{i:02d}'for i in range(len(pages)))+', Bool.and_self]',file=f)
 print('\nend Types29.Scalar',file=f)
print(len(pages))
