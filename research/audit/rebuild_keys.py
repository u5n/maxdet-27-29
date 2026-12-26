"""Re-elaborate a selected set of proof files against unchanged imports.

Invoke from the same Lean 4.36.0 environment as check.py, with the
already built modules (and only matching versions) on LEAN_PATH. The
outputs go to a temporary location, outside the original search path.
This is a repeatability check of selected files, not a full clean build.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import datetime,hashlib,os,subprocess,time
import build_evidence as evidence
from second import graph
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
LOG=ROOT/'logs'/'round2'/'audit'
KEYS="""Global27.Checkpoint Global27.Ladder Global27.Span
Global29.Orient Global29.Reduce26
Cover.Chain Cover.Manifest Cover.Bind Cover.Live Cover.PoolCheck
Cover.Lift26 Cover.Axis Cover.Retain27 Cover.Ascent
Cover.Tails.T6158 Cover.Tails.T6654 Cover.Tails.T6694
Cover.Reports.B016 Cover.Reports.B017 Cover.Decks Cover.Reports Cover.Conclusion""".split()

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def info(*t):
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'),*t,flush=True)
def run(tmp):
    if not __debug__:raise RuntimeError('assertions required')
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    info(version)
    assert 'version 4.36.0,' in version
    inventory=evidence.objects(LOG/'objects.log')
    plan=graph(LOG/'all-modules.log')
    assert len(KEYS)==len(set(KEYS))and set(KEYS)<=plan.keys()
    ordered=[m for m in plan if m in KEYS]
    os.environ['LEAN_NUM_THREADS']='1'
    for i,name in enumerate(ordered,1):
        src=Path(*name.split('.')).with_suffix('.lean')
        dst=tmp/src.with_suffix('.olean')
        dst.parent.mkdir(exist_ok=True,parents=True)
        h,old=inventory[name]
        assert digest(ROOT/src)==h
        cmd=['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',str(dst),str(src)]
        info('repeat',i,'of',len(ordered),name,'source_SHA256='+h)
        info('$',*cmd)
        t=time.monotonic()
        subprocess.run(cmd,cwd=ROOT,check=True)
        new=digest(dst)
        info('exit 0',name,'output_SHA256='+new,'elapsed',round(time.monotonic()-t,2))
        assert new==old,(name,old,new)
        info('byte-identical',name)
    info('matched',len(ordered),'new outputs to the recorded SHA-256 digests')
if __name__=='__main__':
    with TemporaryDirectory(prefix='repeat-maxdet-')as tmp:run(Path(tmp).resolve())
