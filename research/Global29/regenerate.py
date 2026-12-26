"""Replay all Global29 emitters into a private temporary directory.

Compare all emitted Lean files and the two lists of retained indices.
The original sources are never rewritten by this driver.
"""
from datetime import datetime,timezone
import argparse
import hashlib
import gzip
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def log(*a):
    print(datetime.now(timezone.utc).isoformat(timespec='seconds'),*a,flush=True)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--columns-only',action='store_true',
        help='Replay the separate compressed column certificate proposal.')
    opts=parser.parse_args()
    with TemporaryDirectory() as name:
        base=Path(name)
        out=base/'Global29'
        out.mkdir()
        scripts=['produce.py','rankbuild.py','join.py','matchgen.py','schurgen.py','shorttables.py','extraschur.py','colgen.py']
        if opts.columns_only:scripts=['colgen.py']
        for f in (scripts if opts.columns_only else scripts+['rankgen.py','localgen.py']):
            log('input',digest(HERE/f),f)
            shutil.copy2(HERE/f,out/f)
        for f in ([] if opts.columns_only else ['Cover/Bank26.lean','generators/upper/gen.py']):
            log('input',digest(ROOT/f),f)
            (base/f).parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(ROOT/f,base/f)
        (out/'coldata').mkdir()
        for f in sorted((HERE/'coldata').glob('*.json.gz')):
            log('input',digest(f),f.name)
            shutil.copy2(f,out/'coldata'/f.name)
        for f in scripts:
            log('run',f)
            subprocess.run([sys.executable,'-B',str(out/f)],check=True,cwd=base)
        files=sorted(out.rglob('*.lean'))+sorted(out.rglob('*.txt'))
        failures=[]
        for f in files:
            rel=f.relative_to(out)
            original=HERE/rel
            if original.is_file(): same=digest(f)==digest(original)
            else:
                archive=original.with_suffix(original.suffix+'.gz')
                same=archive.is_file() and f.read_bytes()==gzip.decompress(archive.read_bytes())
            if not same:failures.append(str(rel))
        log('generated',len(files),'failed',failures)
        if failures:sys.exit(1)
if __name__=='__main__':main()
