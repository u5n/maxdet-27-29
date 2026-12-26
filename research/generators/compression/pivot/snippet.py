from pathlib import Path
def val(v): return f'({v})' if v<0 else str(v)
def row(v): return '⟨'+','.join(map(str,v))+'⟩'
def rows(v): return '['+','.join(row(v[i:i+4]) for i in range(0,len(v),4))+']'
def fmt(v): return ' '.join(map(val,v))
def parse():
  d={}
  for line in Path('work/pivot/profiles.tsv').read_text().splitlines():
    raw,head=line.split('|')
    r,x,y,z,u,v,w,n,c=map(int,head.split())
    if r<3:continue
    bits=list(map(int,raw.split()))
    q=bits[0];seed=[bits[i+1]for i in [0,5,10,15,1,2,6,3,7,11]]
    pool=bits[17:]
    assert n*4==len(pool)
    d[(x,y,z) if r==3 else (x,y,z,u,v,w)]=(c,q,seed,pool)
  return d
def snippet(tag,key,data):
  c,q,seed,pool=data
  small=len(key)==3
  if small:x,y,z=key;u=v=w=0
  else:x,y,z,u,v,w=key
  pivot=row([1,1,1,1,x,y,z,u,v,w])
  seen=rows([1,x,y,u,x,1,z,v,y,z,1,w]+([] if small else [u,v,w,1]))
  test='three' if small else 'four'
  flag='true' if small else 'false'
  n=6 if small else 5
  return f'''private theorem pool{tag} :
    pool {pivot} {flag} = {rows(pool)} := by decide +kernel
private theorem run{tag} :
    run {val(q)} {n} {row(seed)} {seen} {rows(pool)} = true := by decide +kernel
theorem test{tag} : {test} {fmt(key)} = true := by
  unfold {test} test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool{tag}]
  exact run{tag}

'''
if __name__=='__main__':
  d=parse()
  key=(1,1,-3,1,-3,5)
  s='import Pivot.Kernel\nnamespace Pivot.Scalar\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 16000\n'
  Path('work/pivot/Bench.lean').write_text(s+snippet('T',key,d[key])+'end Pivot.Scalar\n')
