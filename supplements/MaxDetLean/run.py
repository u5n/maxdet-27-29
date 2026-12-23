"""Reproduce the independent comparisons. Run from any directory.
Without options checks the local manifest, bundled evidence and proof sources.
The original v1.0.0 inputs are bundled, or pass a clean extraction with --reference."""
from pathlib import Path
import argparse,hashlib,os,subprocess as sp,sys,tempfile,zipfile,shutil,re
root=Path(__file__).resolve().parent
old={
'witness.txt':'fecf6634451d3cda5dee1a430688b5291a6f8d5b2194143c9c03efb2ef77cd97',
'order27.txt.gz':'1c1762511039fb467576433b2abadf800ca6b5ed4f92e80f819ff7b2f772d7dc',
'order29.txt.gz':'75729e7c87c2594e5459cdeec1a988f7703280b6bdf441ca69849b227fe2949f',
'verify.py':'fdf4b778706852ce61fabc7c35ece15a5f3848875da150385ff543982197929f',
'replay.cpp':'891d85326f7d12cca970e16802c10f416a56aba6b99e6062f6e9df76b4c5a1b1'}
raw={27:'76476e8884b3f3996bcf827b06a6aacfdbb2a9c66ebe02cba975d888368f6740',
     29:'5cf089af64fb977863f315a34cf36ec1eb31fc975fa4949bbf41ec9f3af1b484'}
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def manifest():
    rows=(root/'MANIFEST.sha256').read_text().splitlines()
    for ln in rows:
        key,path=ln.split('  ',1)
        assert sha(root/path)==key,path
    print('manifest OK',len(rows),'files',flush=True)
    # This is a hygiene check, not a proof. Compile Exact.lean to check proofs.
    for q in [root/'Exact.lean',*(root/'Exact').glob('*.lean')]:
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by)\b',q.read_text(encoding='utf8')),q
    with zipfile.ZipFile(root/'evidence.zip') as z:
        assert z.testzip() is None
        for name,records,nn in [('all27.log',3887,27),('gen29.log',1095969,29)]:
            log=z.read(name).decode().splitlines()
            assert log[-1].startswith(f'DONE {records} ')
            batches=[int(l.split()[1]) for l in log if l.startswith('batch ')]
            assert batches==list(range(0,2443589,50000) if nn==27 else range(0,49399,1500))
            print(nn,'visits',sum(int(l.split()[5]) for l in log if l.startswith('level ')),
                'pairs',sum(int(l.split()[9]) for l in log if l.startswith('level ')))
def execute(*args):
    print('>',*args,flush=True)
    sp.run(list(map(str,args)),check=True)
def build(p,src,*lib):
    exe=p/(src+('.exe' if os.name=='nt' else ''))
    execute(os.environ.get('CXX','g++'),'-std=c++20','-O3','-march=native','-fopenmp',
        root/(src+'.cpp'),'-o',exe,*lib)
    return exe
# A new process per module avoids Windows faults on repeated environment loads.
# Keep the replayFromImports implementation from the installed toolchain intact.
def replay_modules():
    from concurrent.futures import ThreadPoolExecutor
    modules="Exact.Basics Exact.Pair Exact.Checks Exact.Search Exact.Partition Exact.Replay Exact.Residual Exact Exact.Layer27 Exact.Layer29".split()
    src=Path(sp.check_output(['lean','--print-prefix'],text=True).strip())/'src'/'lean'/'LeanChecker.lean'
    impl=src.read_text(encoding='utf8').split('unsafe def replayFromFresh')[0]
    assert 'discard <| env.toKernelEnv.replay newConstants' in impl
    body="unsafe def main (args : List String) : IO Unit := do\n  initSearchPath (← findSysroot)\n  for arg in args do\n    IO.println s!\"replaying {arg}\"\n    (← IO.getStdout).flush\n    replayFromImports arg.toName\n    IO.println s!\"passed {arg}\"\n    (← IO.getStdout).flush"
    def check(module):
        print('checking', module,flush=True)
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'Sequential.lean'
            f.write_text(impl+body+'\n',encoding='utf8')
            p=sp.run(['lean','-j1','--run',f,module],stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
            print(module,p.returncode,p.stdout.strip(),flush=True)
            return p.returncode==0 and ('passed '+module) in p.stdout
    with ThreadPoolExecutor(2) as pool:
        ok=list(pool.map(check,modules))
    if not all(ok): raise RuntimeError('kernel replay failed')
def main():
    if not __debug__: raise RuntimeError('Assertions required')
    a=argparse.ArgumentParser()
    a.add_argument('--reference',type=Path,help="Optional byte-preserving v1.0.0 checkout")
    a.add_argument('--jobs',type=int,default=6)
    a.add_argument('--replay-modules',action='store_true',help=argparse.SUPPRESS)
    for k in ['maps','full','terminal','lifts','controls','lean']:
        a.add_argument('--'+k,action='store_true')
    o=a.parse_args();assert o.jobs>=1
    os.environ['OMP_NUM_THREADS']=str(o.jobs)
    manifest()
    if o.lean:
        sp.run(['lake','--wfail','build'],cwd=root,check=True)
        sp.run(['lake','env',sys.executable,'-B',str(root/'run.py'),'--replay-modules'],cwd=root,check=True)
    if o.replay_modules:replay_modules()
    if not any([o.maps,o.full,o.terminal,o.lifts,o.controls]):return
    with tempfile.TemporaryDirectory() as wd,zipfile.ZipFile(root/'evidence.zip') as z:
        p=Path(wd)
        def extract(name):
            path=p/name
            with z.open(name) as src,open(path,'wb') as dst:shutil.copyfileobj(src,dst)
            return path
        if o.reference is None:
            ref=p/'reference'
            ref.mkdir()
            for name in [*old,'LICENSE']:extract('reference/'+name)
        else:
            ref=o.reference.resolve()
        for name,h in old.items():assert sha(ref/name)==h,name
        def py(name,*args):execute(sys.executable,'-B','-u',root/(name+'.py'),*args)
        if o.controls or o.full:
            py('positive',ref/'witness.txt',p/'paths')
            execute(build(p,'positive','-lgmp','-lz'),p/'paths')
        if o.full:
            gen=build(p,'census','-lgmp')
            compare=build(p,'compare','-lz')
        if o.lifts:
            lift=build(p,'lifts','-lgmp','-lz')
        for n in [27,29]:
            published=ref/f'order{n}.txt.gz'
            if o.lifts:
                obj=p/f'found{n}.txt'
                execute(lift,n,published,obj)
                # Compare all decimal fields and line boundaries on both LF and CRLF hosts.
                assert obj.read_text('ascii')==extract(f'hits{n}.txt').read_text('ascii')
                src=p/f'Layer{n}.lean'
                py('batches',n,published,obj,619 if n==27 else 512,4,src)
                assert src.read_bytes()==(root/'Exact'/src.name).read_bytes()
                print('regenerated proof inputs match',n,flush=True)
            if not (o.maps or o.full or o.terminal):continue
            fresh=p/f'new{n}.bin'
            if o.full:
                m=p/f'computed{n}.map'
                execute(gen,n,198087192575 if n==27 else 4429211904320,o.jobs,fresh,50000 if n==27 else 1500)
                execute(compare,n,published,fresh,m)
                py('maps',n,published,fresh,m)
                # Exact graph matching above is authoritative across different sort implementations.
                print('same labellings as reference run',sha(fresh)==raw[n],flush=True)
            else:
                m=extract(f'out{n}.map')
                py('maps',n,published,fresh,m,'--rebuild')
                assert sha(fresh)==raw[n]
            if o.terminal or o.full:py('terminal',n,ref,fresh,m,o.jobs)
    print('PASS',o)
if __name__=='__main__':main()
