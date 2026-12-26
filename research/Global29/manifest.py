"""Make a deterministic inventory of the Global29 source-only directory.

Use audit.py before this command if any module changed. No Lean process is
started. Times and axiom reports are transcribed from strict build logs.
"""
from collections import Counter
from datetime import datetime
from pathlib import Path
import csv
import hashlib
import re

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
LOG=HERE/'logs'
INDEX=HERE/'FILES.tsv'
SHA=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()

def put(path,fields,rows):
    path.write_text('\t'.join(fields)+'\n'+''.join('\t'.join(row)+'\n'for row in rows))

def group(path):
    name=path.relative_to(HERE).as_posix()
    if name.startswith('logs/column-trials/'):return 'diagnostic'
    if name.startswith('logs/'):return 'record'
    if name.endswith('.lean.gz'):return 'unchecked-proposal'
    if name.endswith('.lean'):return 'strict-module'
    if name.endswith('.py'):return 'python'
    if name.endswith('.md'):return 'guide'
    return 'data'

def stamp(s):
    z=s.replace(' UTC','+00:00')
    return datetime.fromisoformat(z).strftime('%Y-%m-%dT%H:%M:%SZ')

def main():
    with (LOG/'index.tsv').open()as f:
        entries=list(csv.DictReader(f,delimiter='\t'))
    inputs={e['module']:e for e in entries}
    assert set(inputs)=={f.relative_to(ROOT).as_posix()for f in HERE.rglob('*.lean')}
    roles={}
    def assign(name,role):
        if name in roles:return
        roles[name]=role
        source=(ROOT/name).read_text()
        for parent in re.findall(r'^import +(Global29\.[\w.]+)',source,re.M):
            assign(parent.replace('.','/')+'.lean',role)
    for root in ['Orient','RankBridge','RankWalk','Reduce26','Matching',
                 'SchurCases','Local','Jacobi','Branch','Short','Check']:
        assign(f'Global29/{root}.lean','core-results')
    assign('Global29/Schur47.lean','independent-47')
    for root in ['Column','ColumnSet6680']:
        assign(f'Global29/{root}.lean','column-method')
    for name in sorted(inputs):
        assign(name,'older-orientation')
    assert set(roles)==set(inputs)
    times=[]
    axioms={}
    logs={}
    for name,e in inputs.items():
        path=ROOT/name
        assert SHA(path)==e['SHA256']
        logname=e['strict_build_log']
        if logname not in logs:logs[logname]=(LOG/logname).read_text()
        log=logs[logname]
        if 'BUILD SUCCESS' in log:
            lines=log.splitlines()
            assert e['SHA256']+'  '+name in lines
            a,b=map(stamp,(lines[0],lines[-1]))
            for key,deps in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.M):
                assert set(deps.split(', '))<={'propext','Classical.choice','Quot.sound'}
                assert key not in axioms,key
                axioms[key]=(name,logname,deps)
        else:
            start=None
            end=None
            for row in log.splitlines():
                if row.endswith(' build '+name+' src '+e['SHA256']):
                    start=stamp(row.split()[0])
                if start and ' status 0 '+name+' wall ' in row:
                    end=stamp(row.split()[0])
            assert start and end
            a,b=start,end
        assert a<=b
        times.append((a,b,name,roles[name],logname))
    times.sort()
    put(LOG/'timeline.tsv',('start_utc','end_utc','module','group','log'),times)
    put(LOG/'axioms.tsv',('declaration','module','log','recorded_axioms'),
        ((key,*axioms[key])for key in sorted(axioms)))
    print('module groups',dict(Counter(roles.values())))
    print('first and last successful build timestamps',times[0][0],max(t[1]for t in times))
    print('axiom reports',len(axioms))
    selected=sorted(f for f in HERE.rglob('*')if f.is_file()and f!=INDEX and
                    '__pycache__'not in f.parts and f.suffix!='.pyc')
    rows=[(f.relative_to(ROOT).as_posix(),group(f),str(f.stat().st_size),SHA(f))for f in selected]
    put(INDEX,('path_from_research','kind','bytes','sha256'),rows)
    print('file categories',dict(Counter(row[1]for row in rows)))
    print('inventory excludes itself and Python caches',len(rows),SHA(INDEX))

if __name__=='__main__':main()
