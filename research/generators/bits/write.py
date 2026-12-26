import gzip,struct,pathlib,numpy as np
from encode import *
dst=Path('Slices')
src=dst/'Data'
src.mkdir(exist_ok=True, parents=True)
files=[];pending=[];volume=0
params=[]
def close():
 global volume,pending
 if not pending:return
 name='P%03d'%len(files)
 fname=src/(name+'.lean')
 defs='\n'.join(s for _,s in pending)
 entries=',\n  '.join('⟨'+n+','+n+'_ok⟩'for n,_ in pending)
 body=header+defs+f'\ndef {name} : List {{a : Slice // a.ok = true}} :=\n  [{entries}]\n\nend Slices.Data\n'
 fname.write_text(body,encoding='utf-8')
 files.append(name);volume=0;pending=[]
 return fname
total=0
mapf=gzip.GzipFile(filename=str(dst/'alignment.bin.gz'),mode='wb',mtime=0)
for m,f,w,rows in packets():
 for pos in range(0,len(rows),8192):
  d=rows[pos:pos+8192]
  name='lane%04d'%len(params)
  text=source(m,f,w,d,name)
  if volume+len(text)>3_000_000:close()
  params.append((name,m,f,w,len(d),len(files)))
  pending.append((name,text));volume+=len(text);total+=len(d)
  z=np.empty(len(d),dtype=[('id','<u4'),('perm','u1',(29,))])
  z['id']=d['id'];z['perm']=d['perm']
  mapf.write(z.tobytes())
close()
mapf.close()
assert total==1059191
(dst/'manifest.tsv').write_text('name\tm\tf\tw\twidth\tfile\n'+''.join('\t'.join(map(str,p))+'\n'for p in params),encoding='utf-8')
root=''.join(f'import Slices.Data.{k}\n'for k in files)
root+='\nnamespace Slices.Data\n\n'
root+='def checked : List {a : Slice // a.ok = true} :=\n  '+' ++\n  '.join(files)+'\n\n'
root+='set_option maxRecDepth 4000 in\ntheorem count : (checked.map (fun a => a.1.width)).sum = 1059191 := by\n  decide +kernel\n\nend Slices.Data\n'
(dst/'Data.lean').write_text(root,encoding='utf-8')
print(total,len(params),len(files))
