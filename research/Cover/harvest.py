"""Reproducible compressed worksheet hints for the 27-point continuations.
Every row except the explicit matching obstruction is considered. The
Boolean search will directly read the complete candidate matrices.
"""
from terminal import *
import gzip,os

def compress(a):
    calls=info(a)
    return [a['peak'],[p[0]for p in a['page'][-1]],a['profiles'],calls]

def generate(src,out,first,stop):
    out.mkdir(exist_ok=True,parents=True)
    start=time.time();total=[0]*7
    for i in range(first,stop):
        if i==44:continue
        path=out/f'g{i:04}.gz'
        if path.exists():
            item=json.loads(gzip.decompress(path.read_bytes()))
        else:
            a=solve(src[i])
            item=compress(a)
            t=path.with_suffix(".tmp")
            t.write_bytes(gzip.compress(json.dumps(item,separators=(',',':')).encode(),compresslevel=2,mtime=0))
            t.replace(path)
        total=[u+v for u,v in zip(total,item[-1])]
        print(i,round(time.time()-start,2),*item[-1],flush=True)
    print('total',*total,flush=True)

def inflate(src,out,i):
    item=json.loads(gzip.decompress((out/f'g{i:04}.gz').read_bytes()))
    peak,ids,profiles,stats=item
    g=src[i]
    M=tuple(tuple(dict(c).get(j,0)for j in range(27))for c in g)
    D,W,Z,lines,K=gen.algebra(M)
    if peak:Z=gen.T*W//peak
    packed=[(gen.pack(u),s,p,c,same)for u,s,p,c,same in lines]
    probes=[]
    for j in ids:
        div=math.gcd(D,*K[j])
        u=[v//div for v in K[j]]
        probes.append((j,gen.pack(u),sum(u),D//div))
    page=(D,W,Z,packed,probes)
    screen=localgen.screen(page)
    return dict(g=g,gate=gate(g),page=page,screen=screen,peak=peak,profiles=profiles,
                calls=stats[0],leaves=stats[1],active=stats[2])

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('src',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--stop',type=int,default=8084)
    a=p.parse_args()
    generate(data(a.src),a.out,a.first,a.stop)
