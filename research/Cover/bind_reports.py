"""Use one Mathlib load for several adjacent terminal reports.
Run after report.py, widen.py and the corresponding edits. The same
declarations appear in the same order and each body is preserved.
Use --restore to get the original split reports again.
"""
from pathlib import Path
from fuse import split
import argparse,gzip,hashlib

BASE=Path(__file__).resolve().parent
GROUPS=[(1,6),(7,10),(11,12),(19,21)]

def run(root, restore):
    def saved(f):
        return root/'optional'/'before-bind-reports'/(str(f.relative_to(root))+'.gz')
    def groups():
        for a,b in GROUPS:
            yield [root/'Reports'/f'B{i:03}.lean' for i in range(a,b+1)],root/'Reports'/f'B{a:03}_{b:03}.lean'
    def module(f):
        return b'import Cover.Reports.'+f.stem.encode()
    summary=root/'Reports.lean'
    originals=[summary]+[f for units,_ in groups()for f in units]
    if restore:
        for f in originals:f.write_bytes(gzip.decompress(saved(f).read_bytes()))
        for _,new in groups():new.unlink(missing_ok=True)
        return
    data={f:f.read_bytes()for f in originals}
    lines,tail=split(data[summary])
    extra={}
    for units,new in groups():
        in_line=[module(f)for f in units]
        at=lines.index(in_line[0])
        assert lines[at:at+len(units)]==in_line
        lines[at:at+len(units)]=[module(new)]
        y=[split(data[f]) for f in units]
        out=(b'\n'.join(dict.fromkeys(x for imports,_ in y for x in imports))
            +b'\n\n'+b'\n'.join(body for _,body in y))
        assert all(out.count(body)==1 for _,body in y)
        extra[new]=out
    extra[summary]=b'\n'.join(lines)+b'\n\n'+tail
    for f,raw in data.items():
        saved(f).parent.mkdir(parents=True,exist_ok=True)
        saved(f).write_bytes(gzip.compress(raw,mtime=0))
        assert gzip.decompress(saved(f).read_bytes())==raw
        print(hashlib.sha256(raw).hexdigest(),f.relative_to(root))
    for f,raw in extra.items():
        f.write_bytes(raw)
        print(hashlib.sha256(raw).hexdigest(),f.relative_to(root))
    for f in originals[1:]:f.unlink()
    print('unchanged declaration bodies',len(originals)-1)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=BASE)
    p.add_argument('--restore',action='store_true')
    x=p.parse_args()
    run(x.root,x.restore)
