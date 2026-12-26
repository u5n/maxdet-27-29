#!/usr/bin/env python3
"""Index per-module pass lines with matching source hashes in replay logs.

This is a lower bound on extra replay coverage. Only the enumerated log
families and the two recognized message formats are used. A line is
printed immediately after the individual kernel call returns. A process
may have stopped during a later item of the same batch.
"""
from collections import Counter,defaultdict
from pathlib import Path
import re
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import check


def main():
    base=check.load_source('closure',check.SUPP/'Closure/check.py')
    roots,parents,sha=check.files(base,first='--first' in sys.argv)
    evidence=defaultdict(set)
    patterns=['logs/*replay*.log','Archive27/logs/*replay*.log',
              'Archive29/logs/*replay*.log','Order27/logs/replay/*.log']
    if '--first' not in sys.argv:
        patterns.append('logs/round2/audit/replay-*.log')
    for path in sorted(p for g in patterns for p in ROOT.glob(g)):
        hashes={}
        marked=0
        for line in path.read_text().splitlines():
            first=re.search(r'^source_SHA256=([0-9a-f]{64}) ([\w.]+)$',line)
            last=re.search(r'\breplay(?: \d+/\d+)? ([\w.]+) source_SHA256=([0-9a-f]{64})$',line)
            if first:hashes[first.group(2)]=first.group(1)
            if last:hashes[last.group(1)]=last.group(2)
            passed=re.match(r'^passed ([\w.]+)(?: \d+ entries \d+ms)?$',line)
            if passed:
                name=passed.group(1)
                if name in sha and hashes.get(name)==sha[name]:
                    marked+=1
                    evidence[name].add(str(path.relative_to(ROOT)))
                else:
                    print('not counted',path.relative_to(ROOT),name,'missing or changed source hash')
        print(path.relative_to(ROOT),'matching passes',marked)
    for name in sorted(evidence):
        print('indexed',name,sha[name],*sorted(evidence[name]))
    allgroups=Counter(n.split('.')[0] for n in sha)
    count=Counter(n.split('.')[0] for n in evidence)
    print('Indexed individual replay returns with matching current source hash')
    for group in sorted(allgroups):
        print(group,count[group],'/',allgroups[group])
    print('Total',len(evidence),'/',len(sha))
    for group in ('Upper29','Order27','Tetra'):
        if count[group]!=allgroups[group]:
            raise ValueError('Incomplete replay evidence in '+group)


if __name__=='__main__':
    main()
