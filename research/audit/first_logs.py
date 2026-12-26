#!/usr/bin/env python3
"""Cross-reference the delivered source and retained logs without Lean.

This is an integrity and scope check. It cannot replace elaboration or
kernel replay. The expected outcomes refer to this particular release.
"""
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
LOG=ROOT/'logs'


def require(ok,msg):
    if not ok:raise ValueError(msg)


def repeat(script,log,*args):
    data=subprocess.check_output([sys.executable,'-B',str(script),*args])
    require(data==(LOG/log).read_bytes(),f'{log} differs on regeneration')
    return data.decode()


def main():
    source=repeat(ROOT/'check.py','all-modules.log','--audit','--list','--first')
    records=re.findall(r'^([0-9a-f]{64}) ([\w.]+) <-',source,re.M)
    hashes={n:h for h,n in records}
    require(len(hashes)==len(records)==945,'unexpected source list')
    require('full audit imports 945 local modules' in source,'full import check absent')
    obj=(LOG/'objects.log').read_text()
    rows=re.findall(r'^([\w.]+) ([0-9a-f]{64}) [0-9a-f]{64} [^ ]+ (\d+)$',obj,re.M)
    require(len(rows)==len(hashes) and {n:h for n,h,_ in rows}==hashes,
            'object inventory does not cover these source hashes')
    require(sum(int(v) for _,_,v in rows)==47492,'unexpected export count')
    print('945 local sources match the full import plan and object inventory')
    report=(LOG/'full.log').read_text()
    printed=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",report,re.M)
    requested=re.findall(r'^#print axioms ([\w.]+)$',(HERE/'first/Full.lean').read_text(),re.M)
    require([n for n,_ in printed]==requested and len(set(requested))==50,'axiom request mismatch')
    indexed=set(re.findall(r'^matched ([\w.]+) ',obj,re.M))
    require(indexed==set(requested),'missing object comparison')
    for n,axes in printed:
        require(set(axes.split(', '))<={'propext','Quot.sound','Classical.choice'},n)
    print('All 50 direct axiom reports agree in scope with the retained object comparison')
    for n in (27,29):
        row=(f'Order{n}.optimal_if_empty target={n} optimalType=false '
             'standardAxioms=true binders=1 bodyOptimal=true')
        require(report.count(row)==1,f'wrong result for {n}')
        print(row)
    require('No checked unconditional optimum for: 27, 29' in report and
            report.rstrip().endswith('exit=1'),'stronger gate output missing')
    replay=repeat(HERE/'replays.py','replay-index.log','--first')
    print(replay.strip().splitlines()[-1],'indexed individual replays')
    print('Consistency check passed. The unconditional optimum goals are open in the first release.')


if __name__=='__main__':
    main()
