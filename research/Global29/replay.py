"""Recompile selected Global29 modules in order. The existing Lean 4.36.0
project environment supplies imports via LEAN_PATH. A typical run is
python Global29/replay.py Left26 'Pages/P26_*'
"""
import argparse
import datetime
import hashlib
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')

def log(*a):
    print(stamp(),*a,flush=True)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dest',type=Path,default=Path(os.environ.get('RESBUILD',ROOT/'.build')))
    parser.add_argument('--pause',type=Path)
    parser.add_argument('--mem',type=int,default=1600)
    parser.add_argument('--resume',action='store_true')
    parser.add_argument('--keep',action='store_true')
    parser.add_argument('modules',nargs='+')
    args=parser.parse_args()
    dest=args.dest.resolve()
    os.environ['LEAN_NUM_THREADS']='1'
    os.environ['LEAN_PATH']=str(dest)+os.pathsep+os.environ.get('LEAN_PATH','')
    ver=subprocess.check_output(['lean','--version'],text=True).strip()
    assert 'version 4.36.0,' in ver
    log(ver)
    flags=['lean','-j1','-DElab.async=false','-DwarningAsError=true',f'-M{args.mem}']
    log(*flags)
    errors=[]
    files=[]
    for pattern in args.modules:
        match=sorted(HERE.glob(pattern if pattern.endswith('.lean') else pattern+'.lean'))
        assert match,pattern
        files+=match
    for file in files:
        rel=file.relative_to(ROOT)
        output=dest/rel.with_suffix('.olean')
        output.parent.mkdir(parents=True,exist_ok=True)
        if args.resume and output.exists() and output.stat().st_mtime_ns>file.stat().st_mtime_ns:
            continue
        if args.pause and args.pause.exists():
            log('paused')
            while args.pause.exists():time.sleep(3)
            log('resuming')
        sha=digest(file)
        log('build',rel,'src',sha)
        t=time.monotonic()
        before=resource.getrusage(resource.RUSAGE_CHILDREN)
        p=subprocess.run(flags+['-o',str(output),str(rel)],cwd=ROOT)
        after=resource.getrusage(resource.RUSAGE_CHILDREN)
        log('status',p.returncode,rel,'wall',round(time.monotonic()-t,3),
            'cpu',round(after.ru_utime-before.ru_utime,3),
            'maxrssKiB',after.ru_maxrss,'olean',digest(output) if not p.returncode else '-')
        if p.returncode:
            errors.append(str(rel))
            if not args.keep:break
        assert sha==digest(file)
    log('total_requested',len(files),'errors',errors)
    return int(bool(errors))

if __name__=='__main__':
    sys.exit(main())
