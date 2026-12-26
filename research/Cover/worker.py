"""A resumable scheduler. A completed log is the evidence for any job."""
from pathlib import Path
import os,time,sys,re,argparse,subprocess
import build
from build import HERE,log

def taskset(plan,out,low,high,mods,wait,reverse,last,first):
    for line in plan.read_text().splitlines()[::(-1 if reverse else 1)]:
        s=line.split()
        if len(s)!=4:continue
        try:i,n,k=map(int,s[:3])
        except ValueError:continue
        if k<low or k>high or i>=last or i<first: continue
        if mods and i%mods[1] not in mods[:1]:continue
        src=HERE/'Sheets'/f'H{i:04}.lean'
        obj=out/'Sheets'/f'H{i:04}.olean'
        if obj.exists() and obj.stat().st_mtime>src.stat().st_mtime:continue
        if not src.exists():
            if wait:continue
            raise FileNotFoundError(src)
        yield src

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('plan',type=Path)
    p.add_argument('--dest',type=Path,default=Path(os.environ['RESBUILD'])/'Cover')
    p.add_argument('--mem',type=int,default=1900)
    p.add_argument('--low',type=int,default=0)
    p.add_argument('--high',type=int,default=13200)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--last',type=int,default=8084)
    p.add_argument('--pause',type=Path)
    p.add_argument('--stop',type=Path)
    p.add_argument('--shard',nargs=2,type=int)
    p.add_argument('--reverse',action='store_true')
    p.add_argument('--wait',action='store_true')
    a=p.parse_args()
    os.environ['LEAN_NUM_THREADS']='1'
    log(subprocess.check_output(['lean','--version'],text=True).strip())
    log('command',*sys.argv)
    bad=[];n=0
    tasks=taskset(a.plan,a.dest,a.low,a.high,a.shard,a.wait,a.reverse,a.last,a.first)
    for src in tasks:
        if a.pause:
            while a.pause.exists():time.sleep(4)
        if a.stop and a.stop.exists():
            log('stopped by request')
            break
        if not build.build(src,a.dest.parent.resolve(),a.mem):bad.append(src.name)
        n+=1
    log('total',n,'failures',bad)
    if bad:sys.exit(1)
if __name__=='__main__':main()
