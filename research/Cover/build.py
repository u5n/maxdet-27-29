"""Low-memory direct Lean builder for the additional Cover files.
Requires valid outputs of the prerequisite imports on LEAN_PATH.
Use research/check.py for builds including dependencies and full audits.
"""
from pathlib import Path
import os,subprocess,hashlib,sys,time,datetime,argparse,resource
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def utc(): return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def log(*s): print(utc(),*s,flush=True)
def build(src,dest,mem):
    rel=src.relative_to(ROOT)
    name='.'.join(rel.with_suffix('').parts)
    sha=hashlib.sha256(src.read_bytes()).hexdigest()
    out=dest/rel.with_suffix('.olean')
    out.parent.mkdir(parents=True,exist_ok=True)
    cmd=['lean','-j1','-M'+str(mem),'-DElab.async=false','-DwarningAsError=true','-o',str(out),str(rel)]
    log('build',name,'source_SHA256='+sha)
    log('$',*cmd)
    t=time.monotonic()
    start=resource.getrusage(resource.RUSAGE_CHILDREN)
    p=subprocess.run(cmd,cwd=ROOT)
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    log('exit',p.returncode,name,'wall',round(time.monotonic()-t,2),'cpu',round(usage.ru_utime-start.ru_utime,2),'peak-rss-KiB',usage.ru_maxrss)
    if p.returncode: return False
    assert sha==hashlib.sha256(src.read_bytes()).hexdigest()
    log('output_SHA256='+hashlib.sha256(out.read_bytes()).hexdigest(),name)
    return True

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dest',type=Path,default=Path(os.environ.get('RESBUILD',ROOT/'.build')))
    ap.add_argument('--mem',type=int,default=2000)
    ap.add_argument('--pause',type=Path)
    ap.add_argument('--keep',action='store_true')
    ap.add_argument('--shard',type=int,nargs=2)
    ap.add_argument('sel',nargs='+')
    a=ap.parse_args()
    dest=a.dest.resolve()
    os.environ['LEAN_PATH']=str(dest)+os.pathsep+os.environ.get('LEAN_PATH','')
    os.environ['LEAN_NUM_THREADS']='1'
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    assert 'version 4.36.0,' in version
    log(version)
    bad=[]
    files=[]
    for pattern in a.sel:
        match=sorted(HERE.glob(pattern if pattern.endswith('.lean') else pattern+'.lean'))
        assert match,pattern
        files.extend(match)
    if a.shard:
        i,n=a.shard
        files=files[i::n]
    for file in files:
        if a.pause:
            while a.pause.exists(): time.sleep(5)
        if not build(file,dest,a.mem):
            bad.append(file.name)
            if not a.keep:break
    log('total',len(files),'failures',bad)
    if bad:sys.exit(1)

if __name__=='__main__': main()
