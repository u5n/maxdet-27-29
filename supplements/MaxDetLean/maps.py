"""Check both explicit permutation maps independently of comparison search.
Run: python -B maps.py n reference.txt.gz new.bin maps.raw [--rebuild].
With --rebuild, produce a missing new.bin via the second map first.
"""
from pathlib import Path
from itertools import islice
from tempfile import TemporaryDirectory
import numpy as np
import argparse,hashlib,gzip,math

def sha(p):
    with open(p,'rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def reference(n,source,p):
    width=n*(n-1)//2
    base=n%4 if n==29 else -1
    h=hashlib.sha256()
    roots=set()
    count=0
    with open(source,'rb') as inp:
        compressed=inp.read(2)==b'\x1f\x8b'
    with (gzip.open if compressed else open)(source,'rb') as f,p.open('wb') as sink:
        while lines:=list(islice(f,4096)):
            vals=[]
            for ln in lines:
                ln=ln.rstrip(b'\r\n')
                h.update(ln+b'\n')
                val,_,digits=ln.partition(b' ')
                v=int(val)
                root=math.isqrt(v)
                assert root**2==v
                roots.add(root)
                assert digits.count(b' ')==width-1
                vals.append(digits)
            z=np.fromstring(b' '.join(vals),dtype=np.int16,sep=' ')
            assert z.size==width*len(lines) and np.all(abs(z)<n) and np.all((z-base)%4==0)
            sink.write(((z-base)//4+10).astype(np.uint8).tobytes())
            count+=len(lines)
    print('reference',n,count,'distinct roots',len(roots),'LF sha256',h.hexdigest(),flush=True)
    if compressed:
        assert h.hexdigest()=={
          27:'3451291736f664de9b745348b6bf17a5077a7382edc8829c8e6a7d5efd5ced37',
          29:'40a1122c8d5438117d6a44385dc0fe77f2d0437a87f75a383b30e1679e1d389e'}[n]
    # The temporary file must be closable even on an assertion failure on Windows.
    return np.fromfile(p,dtype='u1').reshape(count,width)

def images(n,src,m):
    a,b=np.tril_indices(n,-1)
    for start in range(0,len(m),2048):
        chunk=m[start:start+2048]
        order=chunk['perm'].astype(np.int32)
        assert np.all(np.sort(order,axis=1)==np.arange(n))
        refs=chunk['index']
        assert np.all(refs<len(src))
        i=order[:,a]
        j=order[:,b]
        mx=np.maximum(i,j)
        index=mx*(mx-1)//2+np.minimum(i,j)
        yield start,src[refs[:,None],index]

def check(n,source,data,perm,rebuild):
    assert n in (27,29)
    width=n*(n-1)//2
    dt=np.dtype([('index','<u4'),('perm','u1',(n,))])
    with TemporaryDirectory() as root:
        ref=reference(n,source,Path(root)/'reference.bin')
        table=np.memmap(perm,dtype=dt,mode='r')
        size=len(table)-len(ref)
        assert size>0
        left,right=table[:len(ref)],table[len(ref):]
        if rebuild:
            with data.open('xb') as new:
                for _,chunk in images(n,ref,right):
                    new.write(chunk.tobytes())
        assert data.stat().st_size==size*width
        obs=np.memmap(data,dtype='u1',mode='r',shape=(size,width))
        for src,tgt,m in [(obs,ref,left),(ref,obs,right)]:
            for i,chunk in images(n,src,m):
                assert np.array_equal(chunk,tgt[i:i+len(chunk)]), i
            print('checked',len(tgt),'maps and',len(tgt)*width,'off-diagonal pairs',flush=True)
        del src,tgt,ref,obs,chunk
        print('generated',size,'sha256',sha(data))
        print('maps',len(table),'sha256',sha(perm))
        print('PASS both directions')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int)
    for f in ['source','data','perm']:p.add_argument(f,type=Path)
    p.add_argument('--rebuild',action='store_true')
    check(**vars(p.parse_args()))
