"""Share one Mathlib load among the final flow declarations.

Run on the output of axis.py. Each proof and all file-local settings
are retained as text. This transformation changes only import structure.
The pre-merge sources can also be recovered using --restore.
"""
import argparse,gzip,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent

def split(b):
    head,body=b.split(b'\n\n',1)
    imports=head.splitlines()
    assert all(x.startswith(b'import ')for x in imports)
    return imports,body

def run(p,restore):
    units=[p/'Flows'/f'F{i:03}.lean' for i in range(7,22)]
    axis=p/'Axis.lean'
    blob=p/'Flows'/'F007_021.lean'
    def backup(f):
        return p/'optional'/'before-fuse'/(str(f.relative_to(p))+'.gz')
    if restore:
        for f in [*units,axis]:
            f.write_bytes(gzip.decompress(backup(f).read_bytes()))
        blob.unlink(missing_ok=True)
        return
    data={f:f.read_bytes()for f in [*units,axis]}
    y=[split(data[f]) for f in units]
    head,tail=split(data[axis])
    assert head[-15:]==[b'import Cover.Flows.'+f.stem.encode()for f in units]
    newaxis=b'\n'.join([*head[:-15],b'import Cover.Flows.F007_021'])+b'\n\n'+tail
    combined=(b'\n'.join(dict.fromkeys(x for imports,_ in y for x in imports))
              +b'\n\n'+b'\n'.join(body for _,body in y))
    assert all(combined.count(body)==1 for _,body in y)
    for orig,b in data.items():
        f=backup(orig)
        f.parent.mkdir(exist_ok=True,parents=True)
        f.write_bytes(gzip.compress(b,mtime=0))
        assert gzip.decompress(f.read_bytes())==b
        print(hashlib.sha256(b).hexdigest(),orig.relative_to(p))
    blob.write_bytes(combined)
    axis.write_bytes(newaxis)
    for f in units:f.unlink()
    for f in [blob,axis]:print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(p))
    print('matched 15 unchanged declaration bodies')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=HERE)
    parser.add_argument('--restore',action='store_true')
    args=parser.parse_args()
    run(args.root,args.restore)
