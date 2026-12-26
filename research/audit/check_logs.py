#!/usr/bin/env python3
"""Cross-check both rounds of recorded evidence without invoking Lean.
This compares the actual source hashes, local object inventory, build
logs and output of Lean's theorem audit. Verification from scratch is
a separate operation documented in research/README.md.
"""
from pathlib import Path
import json,re,subprocess,sys
import build_evidence as evidence
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
LOG=ROOT/'logs'/'round2'/'audit'

def require(ok,msg):
    if not ok:raise ValueError(msg)

def repeat(script,log,*args):
    data=subprocess.check_output([sys.executable,'-B',str(script),*args])
    require(data==(LOG/log).read_bytes(),f'{log} differs on regeneration')
    return data.decode()

def main():
    source=repeat(ROOT/'check.py','all-modules.log','--audit','--list')
    repeat(HERE/'subgraphs.py','subgraphs.log')
    repeat(HERE/'check_zip.py','exact-examples.log')
    repeat(HERE/'replays.py','replays.log')
    extra=repeat(HERE/'additional.py','additional.log')
    print('\n'.join(extra.strip().splitlines()[-3:]))
    hashes=evidence.sources(LOG/'all-modules.log')
    require(f'full audit imports {len(hashes)} local modules' in source,'full import check absent')
    obj=(LOG/'objects.log').read_text()
    records=evidence.objects(LOG/'objects.log')
    require({m:h for m,(h,_)in records.items()}==hashes,'object inventory disagrees with sources')
    previous=evidence.objects(ROOT/'logs/objects.log')
    require(len(previous)==945 and all(records.get(n)==v for n,v in previous.items()),
            'the 945 historical objects changed')
    print(len(hashes),'modules, including all',len(previous),'historical objects')
    runs=repeat(HERE/'build_evidence.py','build-index.log','--objects',LOG/'objects.log')
    print('\n'.join(runs.strip().splitlines()[-4:]))
    require('pending 0 missing logs 0' in runs,'unindexed additional build record')
    report=(LOG/'full.log').read_text()
    printed=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",report,re.M)
    requested=re.findall(r'^#print axioms ([\w.]+)$',(HERE/'Full.lean').read_text(),re.M)
    require([n for n,_ in printed]==requested and len(requested)==len(set(requested)),'axiom request mismatch')
    indexed=set(re.findall(r'^matched ([\w.]+) ',obj,re.M))
    require(indexed==set(requested),'missing object comparison')
    for n,axes in printed:
        require(not axes or set(axes.split(', '))<={'propext','Quot.sound','Classical.choice'},n)
    print(len(requested),'direct axiom reports agree with the local object inventory')
    targets=json.loads((HERE/'targets.json').read_text())
    absent=[]
    for n in (27,29):
        old=(f'Order{n}.optimal_if_empty target={n} optimalType=false '
             'standardAxioms=true binders=1 bodyOptimal=true')
        require(report.count(old)==1,f'unexpected historical result for {n}')
        name=targets[str(n)]
        marks=re.findall(r'^'+re.escape(name)+rf' target={n} optimalType=(true|false) '
                         r'standardAxioms=true binders=(\d+) bodyOptimal=true$',report,re.M)
        require(len(marks)==1 and marks[0]in [('true','0'),('false','1')],f'bad audit row for {name}')
        if marks[0]!=('true','0'):absent.append(n)
        print(n,name,'whole type is Exact.Optimal',marks[0][0],'binders',marks[0][1])
    if 29 not in absent:
        repeat(HERE/'uncached.py','uncached-stats.log')
        solo=(LOG/'order29.log').read_text()
        name=targets['29']
        row=name+' target=29 optimalType=true standardAxioms=true binders=0 bodyOptimal=true'
        require(solo.count(row)==1 and solo.count('exit=0')==1,'stand-alone check')
        entry=next(line for line in report.splitlines() if line.startswith(repr(name)+' depends on axioms: '))
        require(solo.count(entry)==1,'stand-alone inherited axioms')
        print('Independent order-29 import and statement check agree')
    if absent:
        require('No checked unconditional optimum for: '+', '.join(map(str,absent)) in report,
                'missing strict gate result')
    require(report.rstrip().endswith('exit='+str(int(bool(absent)))),'gate process status')
    print('unresolved orders',absent)
    print('Consistency checks passed. Separate Lean builds establish the theorems.')

if __name__=='__main__':main()
