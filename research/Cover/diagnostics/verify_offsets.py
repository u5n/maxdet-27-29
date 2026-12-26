"""Reproduce the independent progression correction and changed Lean hints.

Requires C++20, OpenMP, GMP headers and a compiler named g++. It does not
run Lean. The complete source build is described in research/README.md.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys,gzip,json,shutil,hashlib
from read_packets import data
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
if not __debug__:raise RuntimeError('assertions required')

def run(tmp):
    tmp=tmp.resolve()
    exe=tmp/'final'
    subprocess.run(['g++','-std=c++20','-O2','-I',str(ROOT),'-fopenmp',
                    str(HERE/'final.cpp'),'-lgmp','-o',str(exe)],check=True,cwd=tmp)
    shell=[sys.executable,'-B']
    with subprocess.Popen([*shell,str(HERE/'read_packets.py'),str(HERE/'gen')],
                          stdout=subprocess.PIPE)as points:
        subprocess.run([str(exe),'stat','end','mask'],stdin=points.stdout,cwd=tmp,check=True)
        assert points.wait()==0
    for k in ['mask','end']:
        old=gzip.decompress((HERE/f'trimmed-{k}.gz').read_bytes()).splitlines(keepends=True)
        new=(tmp/k).read_bytes().splitlines(keepends=True)
        assert len(old)==len(set(old)) and len(new)==len(set(new)) and set(old)<=set(new)
        more=sorted(set(new)-set(old))
        assert b''.join(more)==(HERE/f'additional-{k}.txt').read_bytes()
        print('exact superset',k,len(old),len(new),'added',len(more),flush=True)
    stats=[list(map(int,t.split()))for t in (tmp/'stat').read_text().splitlines()]
    print('nonempty',len(stats),'sums except id and maxloss',[sum(col)for col in list(zip(*stats))[1:-1]],flush=True)
    for i,profiles in data():
        if i in (6161,6654,6694):
            (tmp/f'g{i:04}.gz').write_bytes(gzip.compress(json.dumps([None,None,profiles,None]).encode(),mtime=0))
    subprocess.run([*shell,str(HERE/'resolve.py'),str(HERE/'gen'),str(tmp),
                    str(HERE/'additional-end.txt'),str(tmp/'keys')],check=True)
    assert (tmp/'keys').read_bytes()==(HERE/'additional-resolutions.txt').read_bytes()
    root=HERE.parent
    for folder in ['diagnostics','Tails','Reports','Packets']:
        (tmp/folder).mkdir()
    for f in HERE.glob('additional-*.txt'):shutil.copy(f,tmp/'diagnostics')
    for f in (root/'optional'/'before-offsets').glob('*/*.lean.gz'):
        out=tmp/f.parent.name/f.stem
        out.write_bytes(gzip.decompress(f.read_bytes()))
    for n in (128,138,139):shutil.copy(root/'Packets'/f'J{n:03}.lean',tmp/'Packets')
    subprocess.run([*shell,str(root/'restore_offsets.py'),'--root',str(tmp)],check=True)
    for f in (root/'optional'/'before-offsets').glob('*/*.lean.gz'):
        out=tmp/f.parent.name/f.stem
        raw=out.read_bytes()
        assert raw==(root/out.relative_to(tmp)).read_bytes()
        print('matched',out.relative_to(tmp),hashlib.sha256(raw).hexdigest())
    print('Reproduced all additional offsets, witnesses and five modified inputs.')

if __name__=='__main__':
    with TemporaryDirectory(prefix='maxdet29-')as tmp:run(Path(tmp))
