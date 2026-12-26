"""Group the validated matrices into independent kernel jobs.
The size heuristic affects only module boundaries. The merit function
and branch choices used by Lean are independent of this estimate.
"""
from harvest import *
from pathlib import Path
import argparse

def score(a):
    calls,leaves,active,probes,n,count,pairs=a
    return 2000+calls+2*leaves+2*active+65*probes+n

def groups(out,first,stop,chunk,wait=False):
    rows=[];cur=0
    for i in range(first,stop):
        if i==44:continue
        path=out/f'g{i:04}.gz'
        if wait:
            while not path.exists()or path.stat().st_size==0:time.sleep(0.3)
        item=json.loads(gzip.decompress(path.read_bytes()))
        n=score(item[-1])
        if rows and (cur+n>chunk or i==45):
            yield rows,cur
            rows=[];cur=0
        rows.append(i);cur+=n
    if rows:yield rows,cur

def generate(src,out,dest,first=0,stop=8084,chunk=12500,wait=False,upper=None):
    dest.mkdir(exist_ok=True,parents=True)
    t=time.time()
    for row,n in groups(out,first,stop,chunk,wait):
        name=f'H{row[0]:04}'
        print(row[0],len(row),n,round(time.time()-t,2),flush=True)
        if upper and n>upper:continue
        records=[(i,inflate(src,out,i))for i in row]
        tmp=dest/f'{name}.tmp'
        write(tmp,records)
        where=dest/f'{name}.lean'
        if where.exists() and where.read_bytes()==tmp.read_bytes():tmp.unlink()
        else:tmp.replace(where)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('src',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--stop',type=int,default=8084)
    p.add_argument('--dest',type=Path,default=HERE/'Sheets')
    p.add_argument('--chunk',type=int,default=12500)
    p.add_argument('--upper',type=int)
    p.add_argument('--wait',action='store_true')
    a=p.parse_args()
    generate(data(a.src),a.out,a.dest,a.first,a.stop,a.chunk,a.wait,a.upper)
