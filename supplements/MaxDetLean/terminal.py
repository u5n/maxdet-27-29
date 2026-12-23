"""Check the NEW (independently ordered) lists using the released terminal tools.
The permutation maps supply a *claim* for the determinant. Bareiss checks every claim."""
import gzip,hashlib,sys,subprocess as sp,os,tempfile
from pathlib import Path
from collections import Counter
import numpy as np

def run(n,repo,data,perm,jobs):
    sys.path.insert(0,str(repo.resolve()))
    import verify as old
    ref=repo/f'order{n}.txt.gz'
    with gzip.open(ref,'rb') as r:
        values=[ln.split(b' ',1)[0] for ln in r]
    d=np.dtype([('to','<u4'),('perm','u1',(n,))])
    mm=np.memmap(perm,dtype=d,mode='r')
    idx=mm['to'][len(values):]
    width=n*(n-1)//2
    new=np.memmap(data,dtype='u1',mode='r',shape=(len(idx),width))
    assert width*len(idx)==data.stat().st_size
    with tempfile.TemporaryDirectory() as wd:
        work=Path(wd)
        file=work/'new.txt'
        base=1 if n==29 else -1
        tbl=[str(base+(t-10)*4).encode() for t in range(17)]
        with file.open('wb') as dst:
            for k,row in enumerate(new):
                dst.write(values[idx[k]]+b' '+b' '.join(map(tbl.__getitem__,row.tobytes()))+b'\n')
        cut=198087192575 if n==27 else 4429211904320
        print('replaying',n,len(new),'records',flush=True)
        assert old.whole(file,n,cut,jobs)==Counter(ok=len(idx))
        app=work/('columns.exe' if os.name=='nt' else 'columns')
        sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++20','-march=native','-fopenmp',repo/'replay.cpp','-o',app],check=True)
        # The 4th argument disables hard-coded assertion of the published row number.
        r=sp.run([app,str(n),str(jobs),file,'new-order'],stdout=sp.PIPE,check=True,text=True)
        lines=r.stdout.splitlines()
        survivors=[e.split()[1:] for e in lines if e.startswith('survivor ')]
        print('column check',lines[-1],survivors,flush=True)
        assert int(lines[-1].split()[0])==len(new) and int(lines[-1].split()[-1])==len(survivors)
        if n==29:assert not survivors
        else:
            assert survivors
            for j,v in survivors:
                assert int(v)==cut+1 and int(idx[int(j)])==2761
        print('PASS',n,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    n,repo,data,perm,jobs=sys.argv[1:]
    run(int(n),Path(repo),Path(data),Path(perm),int(jobs))
