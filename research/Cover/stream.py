"""Compile existing finite reduction modules as their imports arrive.
This convenience script does not certify dependency hashes. See audit.
"""
from pathlib import Path
import os,time,sys,re,argparse,subprocess
import build
from build import HERE,log

def imports(path):
    with path.open() as f:
        for line in f:
            if line.startswith('import '): yield line.split()[1]
            elif line.strip() and not line.startswith('--'): return

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dest',type=Path,default=Path(os.environ['RESBUILD']))
    p.add_argument('--mem',type=int,default=5200)
    p.add_argument('--pause',type=Path)
    p.add_argument('--stop',type=Path)
    p.add_argument('--no-wait',action='store_true')
    p.add_argument('sel',nargs='+')
    a=p.parse_args()
    os.environ['LEAN_NUM_THREADS']='1'
    log(subprocess.check_output(['lean','--version'],text=True).strip())
    log('command',*sys.argv)
    queue=[]
    path=lambda name: a.dest/(name.replace('.','/')+'.olean')
    for pattern in a.sel:
        files=sorted(HERE.glob(pattern+'.lean'))
        assert files,pattern
        for file in files:
            name='.'.join(file.relative_to(HERE.parent).with_suffix('').parts)
            if path(name).exists() and path(name).stat().st_mtime>file.stat().st_mtime:continue
            queue.append((file,[path(i) for i in imports(file) if i.startswith(('Cover.','Global29.'))]))
    bad=[];n=0
    while queue:
        if a.pause:
            while a.pause.exists():time.sleep(4)
        if a.stop and a.stop.exists():
            log('stopped by request');break
        for ind,(file,req) in enumerate(queue):
            if all(obj.is_file() and obj.stat().st_mtime<time.time()-2 for obj in req):
                queue.pop(ind)
                if not build.build(file,a.dest.resolve(),a.mem):bad.append(file.name)
                n+=1
                break
        else:
            if a.no_wait:break
            time.sleep(20)
    log('total',n,'failures',bad,'remaining',len(queue))
    if bad:sys.exit(1)
if __name__=='__main__':main()
