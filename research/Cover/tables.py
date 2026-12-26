"""Emit exact words with a proposed minimal hash, rechecked on all survivors."""
from pathlib import Path
from prefix import emit,HERE
import sys,math,itertools,json,gzip,argparse
sys.set_int_max_str_digits(0)
def prime(m):
    while m<2 or any(m%x==0 for x in range(2,math.isqrt(m)+1)):m+=1
    return m

def digitcode(tag):
    digits=[(tag >> (4*i))&15 for i in range(26)]
    return sum(((t-1) if t else 7) << (4*(25-i)) for i,t in enumerate(digits))

def table(keys):
    keys=list(map(digitcode,keys))
    if not keys:return 0,1,1,0,0
    n=len(keys)
    groups=prime(n+1)
    base=prime(2*n+11)
    assert n<2**16
    while True:
        by=[[]for _ in range(groups)]
        for z in keys:by[z%groups].append(z)
        cur=[None]*n
        dis=[0]*groups
        find=0
        for k,row in sorted(enumerate(by),key=lambda x:-len(x[1])):
            if not row:break
            if len(row)==1:
                z=row[0]
                while cur[find] is not None:find+=1
                dis[k]=(find-z%base)%n
                cur[find]=z
            else:
                pos=[z%base%n for z in row]
                if len(set(pos))<len(row):break
                for j in range(n):
                    if all(cur[(i+j)%n] is None for i in pos):
                        dis[k]=j
                        for z,i in zip(row,pos):cur[(i+j)%n]=z
                        break
                else:break
        if all(z is not None for z in cur):
            assert all(cur[(z%base+dis[z%groups])%n]==z for z in keys)
            return n,groups,base,sum(x<<(16*i)for i,x in enumerate(dis)),sum(x<<(104*i)for i,x in enumerate(cur))
        base=prime(base+1);groups=prime(groups+2)

def intro():
    return ['import Cover.Bank26','import Cover.Sprint','','namespace Upper29.Cover',
      'set_option maxHeartbeats 50000000','set_option maxRecDepth 20000','']

def node(a):
    i=a['i']
    g=f'n26_{i}'
    p=f'page_26_{i}'
    k=f'book_{i}'
    yield f'noncomputable def {g} : Raw := {emit.raw(a["g"])}'
    yield f'noncomputable def {p} : Page := {emit.page(a["page"])}'
    yield f'noncomputable def {k} : Book := {emit.tup(map(hex,table(a["keys"])))}'
    yield emit.proof(f'ok_26_{i}',f'Sprint.valid {k} bank26 {i} {g} {p}')
    yield ''

def rows(path,limit=None):
    with gzip.open(path,'rt')as f:
        yield from(map(json.loads,itertools.islice(f,limit)))

def write(where,records):
    lines=intro()
    for record in records:lines.extend(node(record))
    lines+=['end Upper29.Cover','']
    where.write_text('\n'.join(lines))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('data',type=Path)
    p.add_argument('--dest',type=Path,default=HERE/'Tables')
    p.add_argument('--limit',type=int)
    p.add_argument('--sample',type=int)
    p.add_argument('--chunk',type=int)
    p.add_argument('--shard',type=int,nargs=2)
    args=p.parse_args()
    args.dest.mkdir(exist_ok=True,parents=True)
    def emit_file(block,n,chunk,score):
        if args.shard and block%args.shard[1]!=args.shard[0]: return
        where=args.dest/f'T{block:04d}.lean'
        write(where,chunk)
        print(block,n,len(chunk),score,sum(len(x['keys'])for x in chunk),
             where.stat().st_size,flush=True)
    chunk=[]
    score=block=0
    for n,row in enumerate(rows(args.data,args.limit)):
        if args.sample and n%args.sample!=0: continue
        s=250+row['calls']+row['leaves']*2+len(row['page'][-1])*70
        if args.chunk and chunk and score+s>args.chunk:
            emit_file(block,n-len(chunk),chunk,score)
            block+=1
            score=0
            chunk=[]
        if not args.chunk:
            emit_file(n,n,[row],s)
        else:
            chunk.append(row)
            score+=s
    if chunk:emit_file(block,n+1-len(chunk),chunk,score)
