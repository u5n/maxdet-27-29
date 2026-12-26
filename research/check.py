#!/usr/bin/env python3
"""Check research proofs in Lean 4.36.0, using the upstream Mathlib lock.

From supplements/MaxDetLean, after lake exe cache get:
    lake env python -B ../../research/check.py --replay

No prebuilt .olean is needed in the research, Closure or Exact projects.
When rebuilding, put the fresh directory first on LEAN_PATH. For an
independent verification, use an empty --dest and do not pass --existing.
"""
import argparse
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
SUPP = PROJECT/'supplements'
EXACT = SUPP/'MaxDetLean'
ADAPTED = HERE/'adapted'
MODULE_RE = re.compile(r'^\s*(?:public\s+)?import\s+([\w.]+)\s*(?:--[^\n]*)?$',re.M)
BANNED = re.compile(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|ofReduceBool|ofReduceNat|implemented_by|extern)\b')


def load_source(name, source):
    spec = importlib.util.spec_from_file_location(name,source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')


def info(*args):
    print(*args,flush=True)


def command(args,cwd,env):
    info(utc(), 'cwd='+str(cwd), '$', *args)
    start = time.monotonic()
    res = subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if res.stdout:
        info(res.stdout.decode('utf8',errors='replace').rstrip())
    info(utc(),f'exit={res.returncode} elapsed={time.monotonic()-start:.2f}')
    res.check_returncode()
    return res.stdout


def files(baseline,first=False):
    roots = {}
    for m in baseline.modules:
        roots[m] = ADAPTED if m=='Closure.Wide27' else (EXACT if m.startswith('Exact') else SUPP)
    for f in HERE.rglob('*.lean'):
        rel = f.relative_to(HERE)
        if rel.parts[0] in ('adapted','audit') or any(x.startswith('.') for x in rel.parts):
            continue
        if first and rel.parts[0] in ('Cover','Global27','Global29'):
            continue
        m = '.'.join(rel.with_suffix('').parts)
        if m in roots:
            raise RuntimeError('duplicate module '+m)
        roots[m] = HERE
    parents,sha = {},{}
    for m,wd in roots.items():
        p = wd/Path(*m.split('.')).with_suffix('.lean')
        data = p.read_bytes()
        sha[m] = hashlib.sha256(data).hexdigest()
        code = data.decode('utf8')
        bad = BANNED.search(code)
        if bad:
            raise ValueError(f'{m} contains forbidden token {bad.group()}')
        ims = MODULE_RE.findall(code)
        for i in ims:
            if i.split('.')[0] not in ('Init','Lean','Std','Mathlib','Batteries','Aesop','Qq') and i not in roots:
                raise ValueError(f'unknown local import {i} in {m}')
        parents[m] = tuple(d for d in ims if d in roots)
    return roots,parents,sha


def order(parents,prefixes,with_deps):
    wanted = set()
    for prefix in prefixes:
        subset = {m for m in parents if m==prefix or m.startswith(prefix+'.')}
        if not subset: raise ValueError('no modules matched '+prefix)
        wanted.update(subset)
    if not prefixes:
        wanted.update(parents)
    seen = set()
    visiting = set()
    ordered = []
    def add(m):
        if m in seen: return
        if m in visiting: raise ValueError('dependency cycle at '+m)
        visiting.add(m)
        for d in parents[m]: add(d)
        visiting.remove(m)
        seen.add(m)
        if with_deps or m in wanted: ordered.append(m)
    for m in sorted(wanted): add(m)
    return ordered


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dest',type=Path,default=HERE/'.build')
    ap.add_argument('--group',nargs='+',default=[],metavar='PREFIX',
                    help='module names or dotted namespace prefixes, default all')
    ap.add_argument('--headline',action='store_true',
                    help='select the dependencies of audit/Main.lean, and run that audit')
    ap.add_argument('--without-deps',action='store_true',
                    help='skip prerequisites already on LEAN_PATH')
    ap.add_argument('--list',action='store_true',help='print planned modules only')
    ap.add_argument('--from-module',help='resume at this exact planned module')
    ap.add_argument('--existing',action='store_true',
                    help='reuse existing outputs, only valid with --replay or --audit')
    ap.add_argument('--replay',action='store_true',
                    help='fresh kernel process per selected module via LeanChecker.replayFromImports')
    ap.add_argument('--audit',action='store_true',help='run the final theorem and axiom audit')
    ap.add_argument('--require-optimal',action='store_true',
                    help='also fail unless both unconditional Exact.Optimal targets pass')
    ap.add_argument('--pause-file',type=Path,help='wait between modules while this file exists')
    ap.add_argument('--first',action='store_true',
                    help='restrict to the first delivery, with its original audits')
    cfg = ap.parse_args()
    baseline = load_source('closure',SUPP/'Closure/check.py')
    baseline.sources()
    load_source('wide',ADAPTED/'verify.py').verify()
    roots,parents,sha = files(baseline,first=cfg.first)
    audit_file = 'Main.lean' if cfg.headline else 'Full.lean'
    if cfg.first:
        audit_file = 'first/'+audit_file
    if (cfg.audit or cfg.require_optimal) and not cfg.headline:
        imports = MODULE_RE.findall((HERE/'audit'/audit_file).read_text(encoding='utf8'))
        included = set(order(parents,[m for m in imports if m in parents],True))
        if included!=set(parents):
            ap.error('new matrix module missing from the full audit: '+str(sorted(set(parents)-included)))
        info('full audit imports',len(included),'local modules')
    if cfg.headline:
        cfg.audit = True
        names = MODULE_RE.findall((HERE/'audit'/audit_file).read_text(encoding='utf8'))
        cfg.group.extend(m for m in names if m in parents)
        if not all(m in parents or m == 'Lean' for m in names):
            ap.error('an audit import is missing')
    mods = order(parents,cfg.group,not cfg.without_deps)
    if cfg.from_module: mods=mods[mods.index(cfg.from_module):]
    info('source scan passed',len(roots),'modules, selected',len(mods))
    if cfg.list:
        for m in mods:
            info(sha[m],m,'<-',*parents[m])
        return
    if cfg.existing and not (cfg.replay or cfg.audit or cfg.require_optimal):
        ap.error('Nothing to do with --existing alone')
    dest = cfg.dest.resolve()
    env = os.environ.copy()
    entries = [dest]+[Path(x).resolve() for x in env.get('LEAN_PATH','').split(os.pathsep) if x]
    env['LEAN_PATH'] = os.pathsep.join(map(str,entries))
    env['LEAN_NUM_THREADS'] = '1'
    baseline.env = env
    if b'version 4.36.0,' not in command(['lean','--version'],EXACT,env):
        raise RuntimeError('expected Lean 4.36.0')
    start = time.monotonic()
    if not cfg.existing: dest.mkdir(parents=True,exist_ok=True)
    for phase in (['build'] if not cfg.existing else []) + (['replay'] if cfg.replay else []):
        for i,m in enumerate(mods,1):
            while cfg.pause_file and cfg.pause_file.exists():
                time.sleep(5)
            rel = Path(*m.split('.'))
            info(utc(),phase,f'{i}/{len(mods)}',m,'source_SHA256='+sha[m])
            if phase=='build':
                out = dest/rel.with_suffix('.olean')
                out.parent.mkdir(parents=True,exist_ok=True)
                command(['lean','-j1','-DElab.async=false','-DwarningAsError=true',
                         '-o',out,rel.with_suffix('.lean')],roots[m],env)
            else:
                tic = time.monotonic()
                baseline.replay([m],1)
                info(utc(),f'replay elapsed={time.monotonic()-tic:.2f}',m)
        info(utc(),phase,'passed',len(mods))
    if cfg.audit or cfg.require_optimal:
        data = command(['lean','-j1','-DElab.async=false','-DwarningAsError=true',
                        HERE/'audit'/audit_file],EXACT,env).decode('utf8')
        absent = []
        targets = ({str(n):f'Order{n}.optimal_if_empty' for n in (27,29)} if cfg.first else
                   json.loads((HERE/'audit/targets.json').read_text(encoding='utf8')))
        for n in (27,29):
            name = re.escape(targets[str(n)])
            record = re.findall(rf'^{name} target={n} optimalType=(true|false) '
                                r'standardAxioms=true binders=(\d+) bodyOptimal=true$',data,re.M)
            if len(record)!=1 or record[0] not in (('true','0'),('false','1')):
                sys.exit(f'Missing, duplicate or malformed optimum audit for {n}')
            if record[0] != ('true','0'):
                absent.append(n)
        if cfg.require_optimal and absent:
            sys.exit('No checked unconditional optimum for: '+', '.join(map(str,absent)))
    info(utc(),f'completed wall={time.monotonic()-start:.2f}')

if __name__=='__main__':
    main()
