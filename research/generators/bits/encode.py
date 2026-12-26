import numpy as np
from pathlib import Path
import sys,os
base=Path('out')
def packets():
 offset=0
 for line in (base/'groups.txt').read_text().splitlines():
  m,f,w,count=map(int,line.split())
  layout=np.dtype([('id','<u4'),('perm','u1',(29,)),('p','<u4',(m,)),('q','<u4',(m,)),('r','<u4',(m,)),('z','<u4',(f,))])
  rows=np.memmap(base/'payload.bin',mode='r',offset=offset,dtype=layout,shape=(count,))
  offset+=layout.itemsize*count
  yield m,f,w,rows
 assert offset==(base/'payload.bin').stat().st_size

def literal(bits):
 return hex(int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),'little'))
def table(data,m,tri=True):
 def ln(x,n):
  return '['+','.join(literal((x>>j)&1) for j in range(n))+']'
 return '[\n   '+',\n   '.join(ln(l,i if tri else m) for i,l in enumerate(data.T))+']'
def source(m,f,w,d,name):
 args=',\n  '.join([table(d[i],m)for i in 'pqr']+[table(d['z'],m,False)])
 return f'def {name} : Slice := ⟨{m},{f},{w},{len(d)},\n  {args}⟩\n\ntheorem {name}_ok : {name}.ok = true := by decide +kernel\n'
header='import Slices.Core\nnamespace Slices.Data\nset_option maxRecDepth 4000\nset_option maxHeartbeats 4000000\n\n'
