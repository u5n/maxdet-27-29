"""Separate the Fits imports from the additional Smaller tables.
A source with suffix .lean.gz is an optional, unverified proposal,
outside the build. Run --restore to materialize all extra sources.
The table subset retained at delivery is fixed by focus.tsv.
With --tails the same procedure applies to alternative terminal
proofs. The selection is explicit in selection.txt and the hashes
of any additional terminal files are in deferred.tsv.
"""
from pathlib import Path
import gzip,sys,re,os,argparse,hashlib
HERE=Path(__file__).resolve().parent

def digest(b):return hashlib.sha256(b).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--restore',action='store_true')
    g.add_argument('--separate',action='store_true')
    g.add_argument('--plan',type=Path)
    p.add_argument('--tails',action='store_true')
    a=p.parse_args()
    lock=HERE/('deferred.tsv' if a.tails else 'focus.tsv')
    if a.plan and a.tails:
        assert not lock.exists()
        active=set((HERE/'selection.txt').read_text().split())
        paths=sorted((HERE/'Tails').glob('T*.lean'))
        assert active <= {f.stem for f in paths}
        lines=[]
        for f in paths:
            if f.stem in active:continue
            name=f.relative_to(HERE)
            assert not (a.plan/name.with_suffix('.olean')).exists()
            lines.append(f'{name}\tdefer\t{digest(f.read_bytes())}')
        lock.write_text(''.join(line+'\n' for line in lines))
        print('Terminal proofs used',len(active),'deferred',len(lines))
    elif a.plan:
        assert not lock.exists()
        refs={t for file in (HERE/'Routes').glob('R*.lean')
              for t in re.findall(r'^import Cover.Tables.(T\d+)',file.read_text(),re.M)}
        assert len(refs)==459
        paths=list((HERE/'Tables').glob('T*.lean'))+list((HERE/'Bridges').glob('B*.lean'))+[HERE/'Index.lean']
        assert len(paths)==1359+85+1
        lines=[]
        for f in sorted(paths):
            name=f.relative_to(HERE)
            obj=a.plan/name.with_suffix('.olean')
            state='required' if f.stem in refs else 'compiled' if obj.exists()else 'defer'
            lines.append(f'{name}\t{state}\t{digest(f.read_bytes())}')
        lock.write_text('\n'.join(lines)+'\n')
        print('Fits imports',len(refs),'total',len(lines))
    else:
        changed=0
        for line in lock.read_text().splitlines():
            rel,state,sha=line.split('\t')
            if state!='defer':continue
            f=HERE/rel
            archive=HERE/'optional'/(rel+'.gz')
            if a.restore:
                archive_data=gzip.decompress(archive.read_bytes())
                assert sha==digest(archive_data)
                if not f.exists():
                    f.write_bytes(archive_data)
                    changed+=1
                assert digest(f.read_bytes())==sha
            else:
                if f.exists():
                    data=f.read_bytes()
                    assert digest(data)==sha
                    archive.parent.mkdir(parents=True,exist_ok=True)
                    if not archive.exists():archive.write_bytes(gzip.compress(data,compresslevel=6,mtime=0))
                    assert gzip.decompress(archive.read_bytes())==data
                    f.unlink()
                    changed+=1
                else:assert digest(gzip.decompress(archive.read_bytes()))==sha
        print('restored'if a.restore else 'placed in optional',changed)
if __name__=='__main__':main()
