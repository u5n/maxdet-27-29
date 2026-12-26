#!/usr/bin/env python3
"""Reproduce the Global27 computations and declarations independently.

The project-wide strict builder is research/check.py. This local driver
also works with prerequisite modules already on LEAN_PATH. Without
options it only inspects source files and compares the recorded hashes.
All generated temporary files go under a fresh directory.
"""
from pathlib import Path
from datetime import datetime,timezone
import argparse,hashlib,os,gzip,re,subprocess,sys,tempfile

S=Path(__file__).resolve().parent
G=S.parent
R=G.parent
ROOT=R.parent
check_re=re.compile(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|ofReduceBool|ofReduceNat|implemented_by|extern)\b')
import_re=re.compile(r'^\s*(?:public\s+)?import\s+(Global27[.][\w.]+)\s*$',re.M)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def utc():return datetime.now(timezone.utc).isoformat(timespec='seconds')
def event(*s):print(utc(),*s,flush=True)

def sources():
    mods={};deps={};order=[];busy=set()
    ok={p.split()[-1]:p.split()[-2]for p in (G/'logs/build.log').read_text().splitlines()if ' OK 'in p}
    for path in sorted(G.rglob('*.lean')):
        s=path.read_text()
        hit=check_re.search(s)
        if hit:raise RuntimeError(f'forbidden token in {path}: {hit.group()}')
        rel=path.relative_to(R).as_posix()
        if ok.get(rel)!=sha(path):raise RuntimeError(f'missing or stale build hash: {rel}')
        name=rel[:-5].replace('/','.')
        mods[name]=path
        deps[name]=import_re.findall(s)
    def visit(name):
        if name in order:return
        if name in busy or name not in mods:raise RuntimeError(name)
        busy.add(name)
        for dep in deps[name]:visit(dep)
        order.append(name)
        busy.remove(name)
    for mod in sorted(mods):visit(mod)
    event('verified final strict-build hashes and scanned',len(order),'modules')
    return [(name,mods[name])for name in order]

def run(args,cwd,env=None,stdout=None):
    event('cwd='+str(cwd),'$',*args)
    result=subprocess.run(args,cwd=cwd,env=env,stdout=stdout,check=True)
    event('exit',result.returncode)

def strict(modules,tmp,env):
    dst=tmp/'build'
    for name,p in modules:
        path=dst/Path(*name.split('.')).with_suffix('.olean')
        path.parent.mkdir(parents=True,exist_ok=True)
        run(['lean','-j1','-DElab.async=false','-DwarningAsError=true',
            '-o',path,p.relative_to(R)],R,env)
        event('compiled',name,sha(p))

def audit(modules,tmp,env):
    targets=(G/'logs/targets.txt').read_text().split()
    code=''.join(f'import {name}\n' for name,p in modules)+'\n'
    code+='set_option pp.universes false\nset_option pp.proofs false\n'
    for n in targets:
        code+=f'#check {n}\n#print axioms {n}\n'
    path=tmp/'Inspect.lean'
    path.write_text(code)
    result=tmp/'audit.txt'
    try:
        with result.open('xb')as out:
            run(['lean','-j1','-DElab.async=false','-DwarningAsError=true',path],R,env,out)
    finally:
        print(result.read_text(),flush=True)
    acc=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",result.read_text())
    empty=result.read_text().count('does not depend on any axioms')
    if len(acc)+empty!=len(targets):raise RuntimeError('audit count mismatch')
    for group in acc:
        extra=set(map(str.strip,group.split(',')))-{'propext','Classical.choice','Quot.sound'}
        if extra:raise RuntimeError(f'extra dependency {extra}')
    event('printed and verified',len(targets),'declarations')

def unpack(src,dest):
    with gzip.open(src,'rb')as file:dest.write_bytes(file.read())

def hints(tmp,generate,profiles):
    data=tmp/'edges.data'
    if generate:
        build('edges',tmp)
        with data.open('xb')as out:run([tmp/'edges','14'],tmp,stdout=out)
    else:
        unpack(S/'edges.data.gz',data)
    for i in [7,8,9,10]:
        dest=tmp/f'Levels{i:02}.lean'
        args=[sys.executable,'-B',S/'pages.py',data,str(i),dest]
        if i>7:args.append(str(i-1))
        run(args,tmp)
    for i,width in [(11,56),(12,48)]:
        if not (G/f'Part{i:02}_000.lean').exists():continue
        run([sys.executable,'-B',S/'shards.py',data,str(i),tmp,str(width)],tmp)
    initial=len(list(G.glob('Part12_*.lean')))
    stops=len(list(G.glob('Stop12_*.lean')))
    if stops:
        (tmp/'Levels12.lean').unlink(missing_ok=True)
        run([sys.executable,'-B',S/'waves.py',data,tmp,str(initial)],tmp)
    if (G/'Survivors.lean').exists():
        run([sys.executable,'-B',S/'live.py',data,tmp/'Survivors.lean',str(initial),str(stops)],tmp)
    panels=sorted([p.stem[-2:]for p in G.glob('Panel??.lean')])
    if panels:
        run([sys.executable,'-B',S/'caps.py',data,tmp,*panels],tmp)
    duos=sorted([p.stem[-2:]for p in G.glob('Duo??.lean')])
    if duos:
        run([sys.executable,'-B',S/'duo.py',data,tmp,*duos],tmp)
    if (G/'Ladder.lean').exists():
        run([sys.executable,'-B',S/'ladder.py',data,tmp/'Ladder.lean'],tmp)
    if profiles:
        tests=[('caps',[tmp/'trial'],['7','8','9','10','11']),
               ('tails',[],['7','8','9','10','11']),
               ('ordered',[],['8','11']),('duo',[tmp/'trial'],['8']),('chain',[],[]),('arrange',[],[])]
        (tmp/'trial').mkdir()
        for name,args,sizes in tests:
            out=tmp/(name+'.log')
            with out.open('xb')as dest:
                run([sys.executable,'-B',S/(name+'.py'),data,*args,*sizes],tmp,stdout=dest)
            old=[l for l in (G/'logs'/(name+'.log')).read_text().splitlines()
                if l.startswith(('order ','Panel','row ','sum ','total ','Duo'))]
            if old!=out.read_text().splitlines():
                raise RuntimeError('unexpected '+name+' results')
            event(name,'matched',len(old),'output lines')
    for path in (G/'Deep.lean',G/'PreflightExamples.lean'):
        if not path.exists():continue
        if path.name=='Deep.lean':
            run([sys.executable,'-B',S/'deep.py','1507','25','24','9000',tmp/path.name],tmp)
        else:
            run([sys.executable,'-B',S/'preflight.py',tmp/path.name,'1507,0,0','1507,0,3'],tmp)
    expected={p.name for p in G.glob('*.lean') if
        p.name.startswith(('Levels','Part11_','Part12_','Stop12_','Next12_','Panel','Duo')) or
        p.name in ('Deep.lean','PreflightExamples.lean','Survivors.lean','Ladder.lean')}
    compared=set()
    for path in sorted(tmp.glob('*.lean')):
        actual=G/path.name
        if not actual.exists():continue
        if sha(path)!=sha(actual):raise RuntimeError(f'generator mismatch: {path.name}')
        compared.add(path.name)
    if compared!=expected:raise RuntimeError(f'generated set mismatch: {sorted(compared^expected)}')
    event('regenerated and compared',len(compared),'Lean files')

def cxx(src,dest,tmp):
    run(['g++','-std=c++20','-O3','-march=native','-fopenmp',src,'-lgmp','-o',dest],tmp)

def build(kind,tmp):
    src=tmp/(kind+'.cpp')
    run([sys.executable,'-B',S/(kind+'.py'),src],tmp)
    cxx(src,tmp/kind,tmp)

def sample(tmp):
    out=tmp/'comparison'
    run([sys.executable,'-B',S/'comparison.py',out],tmp)
    for name in ('faithful','lattice'):
        cxx(out/(name+'.cpp'),out/name,out)
        with (out/'sample.txt').open('rb')as inp,(out/(name+'.out')).open('xb')as result:
            subprocess.run([out/name],cwd=out,stdin=inp,stdout=result,check=True)
        event(name,sha(out/(name+'.out')))
    assert (out/'faithful.out').read_bytes()==(out/'lattice.out').read_bytes()
    event('both terminal implementations agree on sample')

def external(tmp,full):
    path=tmp/'faithful.txt'
    if full:
        build('faithful',tmp)
        run([tmp/'faithful',path],tmp)
    else:
        unpack(S/'faithful.txt.gz',path)
    mapping=tmp/'map.txt'
    run([sys.executable,'-B',S/'cross.py',path,'--map',mapping],tmp)
    if not full:
        with gzip.open(S/'map.txt.gz','rb')as file:
            if file.read()!=mapping.read_bytes():raise RuntimeError('permutation map mismatch')
    event('external comparison against original archive',sha(path),sha(mapping))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compile',action='store_true',help='rebuild Global27 using prerequisite oleans from LEAN_PATH')
    p.add_argument('--audit',action='store_true',help='print types and inspect dependencies')
    p.add_argument('--hints',action='store_true',help='rebuild all generated Lean inputs from saved edges')
    p.add_argument('--edges',action='store_true',help='regenerate prefix edges from C++ and check generated Lean inputs')
    p.add_argument('--profiles',action='store_true',help='regenerate all external envelope and profile-count trials')
    p.add_argument('--sample',action='store_true',help='compare both C++ terminal implementations on sampled cores')
    p.add_argument('--cross',action='store_true',help='cross-check saved external labels against order27.txt.gz')
    p.add_argument('--full',action='store_true',help='run the slow auxiliary C++ search before cross-checking')
    args=p.parse_args()
    if args.cross and not args.full and not all((S/name).is_file() for name in
            ('faithful.txt.gz','map.txt.gz')):
        p.error('no completed external dump is included here. Use --full for a complete rerun')
    modules=sources()
    with tempfile.TemporaryDirectory(prefix='Global27-')as path:
        tmp=Path(path)
        env=dict(os.environ)
        env['LEAN_PATH']=str(tmp/'build')+os.pathsep+env.get('LEAN_PATH','')
        env['LEAN_NUM_THREADS']='1'
        if args.hints or args.edges or args.profiles:hints(tmp,args.edges,args.profiles)
        if args.sample:sample(tmp)
        if args.cross or args.full:external(tmp,args.full)
        if args.compile:strict(modules,tmp,env)
        if args.audit:audit(modules,tmp,env)
    event('checks completed')
if __name__=='__main__':main()
