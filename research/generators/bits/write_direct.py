from direct import *
from pathlib import Path
root=Path('Direct')
directory=root/'Data'
directory.mkdir(exist_ok=True, parents=True)
data=list(generate())
assert len(data)==1801
summary=root/'alignment.tsv'
summary.write_text('id\tnew-to-old\n'+''.join(str(r[0])+'\t'+' '.join(map(str,r[-1]))+'\n'for r in data))
header='import Direct.Core\nnamespace Direct.Data\nset_option maxRecDepth 12000\nset_option maxHeartbeats 6000000\n\n'
files=[]
def emit(r):
 h,q,anchor,f,t,forced,packed,rows,_=r
 payload='['+','.join(hex(n)for n in packed)+']'
 cert='['+','.join('('+str(u)+',['+','.join(f'({j},{a})'for j,a in lin)+'])' for u,lin in rows)+']'
 return f'def row{h} : Row := ⟨{h},{q},{anchor},{f},{t},{str(bool(forced)).lower()},\n  {payload},\n  {cert}⟩\n\ntheorem valid{h} : row{h}.ok = true := by decide +kernel\n'
for n in range(0,len(data),48):
 rows=data[n:n+48]
 defs='\n'.join(emit(r)for r in rows)
 name='D%03d'%len(files);files.append(name)
 entries=',\n  '.join(f'⟨row{r[0]},valid{r[0]}⟩'for r in rows)
 (directory/(name+'.lean')).write_text(header+defs+f'\ndef {name} : List {{a : Row // a.ok = true}} :=\n  [{entries}]\n\nend Direct.Data\n')
text=''.join(f'import Direct.Data.{k}\n'for k in files)
text+='\nnamespace Direct.Data\n\n'
text+='def checked : List {a : Row // a.ok = true} :=\n  '+' ++\n  '.join(files)+'\n\n'
text+='set_option maxRecDepth 12000 in\ntheorem count : checked.length = 1801 := by\n  decide +kernel\n\nend Direct.Data\n'
(root/'Data.lean').write_text(text)
