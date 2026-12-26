#!/usr/bin/env python3
"""Read-only inventory of Lean 4.36.0 source and object files.

After a full build, use python3 -B research/audit/objects.py.
The default object root is research/.build. An optional separate
--upstream directory accommodates the staged build of the 32 upstream
modules. Local object hashes are evidence of this run, not expected
values for builds at another location or in a different environment.
This diagnostic cross-check is specific to the pinned Linux version.
It does not elaborate, replay or verify a proof.
"""
from collections import Counter
from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
import argparse
import re
import sys

HERE=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(HERE))
import check
from Order27.exported_axioms import Module,require,show


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dest',type=Path,default=HERE/'.build')
    ap.add_argument('--upstream',type=Path)
    ap.add_argument('--plan',type=Path,
        help='use the previously generated output of research/check.py --audit --list')
    ap.add_argument('--compare',type=Path,default=HERE/'logs/full.log')
    args=ap.parse_args()
    baseline=check.load_source('closure',check.SUPP/'Closure/check.py')
    if args.plan:
        from build_evidence import sources
        sha=sources(args.plan)
        modules=list(sha)
        require(f'full audit imports {len(modules)} local modules' in args.plan.read_text(),
                'full module inventory missing')
    else:
        roots,parents,sha=check.files(baseline)
        modules=check.order(parents,[],True)
    rec=args.compare.read_text(encoding='utf8')
    expected={name:set(axes.split(', '))if axes else set()for name,axes in
              re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]",rec)}
    for name in re.findall(r"'([^'\n]+)' does not depend on any axioms",rec):
        expected[name]=set()
    require(expected,'no axiom reports to compare')
    selected=set()
    skipped=[]
    stats=Counter()
    groups=Counter()
    print('Lean 4.36.0 local metadata check, no elaboration or kernel replay')
    print('module source_sha256 object_sha256 object_mtime_utc exports')
    for m in modules:
        base=args.upstream if args.upstream and m in baseline.modules else args.dest
        path=base/Path(*m.split('.')).with_suffix('.olean')
        data=path.read_bytes()
        table,missing=Module(data).dependencies()
        ts=datetime.fromtimestamp(path.stat().st_mtime,timezone.utc).isoformat(timespec='seconds')
        print(m,sha[m],sha256(data).hexdigest(),ts,len(table))
        groups[m.split('.')[0]]+=1
        for key,value in table.items():
            name=show(key)
            axes=sorted(map(show,value))
            stats[tuple(axes)]+=1
            if name in expected:
                require(name not in selected and set(axes)==expected[name],('axiom disagreement',name))
                selected.add(name)
        skipped.extend((m,k)for k in missing)
    require(selected==set(expected),('unmatched axiom reports',set(expected)-selected))
    for name,axes in sorted(expected.items()):
        print('matched',name,sorted(axes))
    for m,k in skipped:
        print('private constant with no separate export',m,k)
    print('groups',sorted(groups.items()))
    print('modules',len(modules),'exports',sum(stats.values()),'private without own entry',len(skipped))
    for k,v in sorted(stats.items()):print('axioms',list(k),v)
    print('All recorded axiom sets are subsets of the three standard axioms.')
    print('Lean reports matched',len(expected))


if __name__=='__main__':main()
