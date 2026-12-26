"""Shared, resumable scheduling for terminal work on a local machine.
Each worker uses private pause/stop switches and common exclusive locks.
Delete stale locks only if the old worker has already finished.
"""
from pathlib import Path
import os,time,sys,re,argparse,subprocess,contextlib
from build import build,HERE,log

def queue(order):
    rows=[]
    for line in (HERE.parent/'logs'/'round2'/'tails.log').read_text().splitlines():
        name,score,count,*ids=line.split()
        g=int(ids[0])//48
        w=int(score)
        if order=='source':cost=(g,int(ids[0]))
        if order=='cheap':cost=(w/len(ids),w)
        if order=='heavy':cost=(-w,w)
        if order=='reverse':cost=(-g,-int(ids[0]))
        if order=='balanced':cost=(abs(w-8500)/len(ids),w)
        rows.append((cost,g,name))
    return [(name,g)for cost,g,name in sorted(rows)]

@contextlib.contextmanager
def own(lock):
    try:fd=lock.open('x')
    except FileExistsError:
        yield False
        return
    try:
        fd.write(str(os.getpid()));fd.close()
        yield True
    finally:lock.unlink(missing_ok=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dest',type=Path,default=Path(os.environ['RESBUILD']))
    p.add_argument('--mem',type=int,default=2200)
    p.add_argument('--order',choices=['source','cheap','heavy','reverse','balanced'],default='cheap')
    p.add_argument('--pause',type=Path)
    p.add_argument('--stop',type=Path)
    p.add_argument('--locks',type=Path,required=True)
    p.add_argument('--omit',nargs='*',default=[])
    a=p.parse_args()
    os.environ['LEAN_NUM_THREADS']='1'
    a.locks.mkdir(exist_ok=True,parents=True)
    log(subprocess.check_output(['lean','--version'],text=True).strip())
    log('command',*sys.argv)
    root=a.dest/'Cover'
    pending=[]
    for name,g in queue(a.order):
        if name in a.omit:continue
        src=HERE/'Tails'/f'{name}.lean'
        dst=root/'Tails'/f'{name}.olean'
        dep=root/'Packets'/f'J{g:03}.olean'
        if src.is_file():pending.append((src,dst,dep,a.locks/name))
    n=0;bad=[]
    while pending:
        if a.pause:
            while a.pause.exists():time.sleep(4)
        if a.stop and a.stop.exists():
            log('stopped by request');break
        later=[];work=False
        while pending:
            src,dst,dep,lock=pending.pop(0)
            if not dep.exists() or dep.stat().st_mtime>time.time()-2:
                later.append((src,dst,dep,lock));continue
            if dst.exists() and dst.stat().st_mtime>src.stat().st_mtime:continue
            with own(lock)as granted:
                if not granted:continue
                if dst.exists() and dst.stat().st_mtime>src.stat().st_mtime:continue
                if not build(src,a.dest.resolve(),a.mem):bad.append(src.name)
                n+=1;work=True;break
        pending=later+pending
        if pending and not work:time.sleep(15)
    log('total',n,'failures',bad,'remaining',len(pending))
    if bad:sys.exit(1)
if __name__=='__main__':main()
