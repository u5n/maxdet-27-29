"""Index strict Global29 builds, checking source hashes.

No compilation happens in this script. For a fresh build use replay.py.
With --artifacts, also compare saved object hashes when a log has them
and check existence of all other object files under RESBUILD.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
LOG=HERE/'logs'
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def names():
    graph={}
    for f in HERE.rglob('*.lean'):
        code=f.read_text()
        rel=f.relative_to(ROOT).as_posix()
        graph[rel]=[m.replace('.','/')+'.lean' for m in
          re.findall(r'^import +(Global29\.[\w.]+)',code,re.M)]
        assert not re.search(r'\b(?:axiom|sorry|admit|native_decide|ofReduceBool)\b',code),rel
    seen=set()
    live=set()
    def visit(n):
        if n in seen:return
        assert n not in live,n
        live.add(n)
        for u in graph[n]:yield from visit(u)
        live.remove(n)
        seen.add(n)
        yield n
    for file in sorted(graph):yield from visit(file)

def logs():
    for file in sorted(LOG.glob('*.log')):
        t=file.read_text()
        if '-DElab.async=false' not in t or '-DwarningAsError=true' not in t:continue
        name=file.name
        if 'BUILD SUCCESS' in t:
            z=re.search(r'^([0-9a-f]{64})  (Global29/[\w/]+.lean)$',t,re.M)
            if z:
                yield z[2],z[1],name,'-'
        builds={}
        for row in t.splitlines():
            a=row.split()
            if len(a)==5 and a[1]=='build' and a[3]=='src':builds[a[2]]=a[4]
            if len(a)>=9 and a[1:3]==['status','0'] and a[3] in builds:
                yield a[3],builds[a[3]],name,a[-1]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',action='store_true')
    parser.add_argument('--order',action='store_true')
    parser.add_argument('--write',type=Path)
    args=parser.parse_args()
    required=list(names())
    if args.order:
        for n in required:print(n[len('Global29/'):-5])
        return 0
    out=['module\tSHA256\tstrict_build_log\tobject_SHA256_if_logged']
    records={(p,s):(l,o)for p,s,l,o in logs()}
    bad=[]
    for p in required:
        s=sha(ROOT/p)
        l,o=records.get((p,s),('-','-'))
        if l=='-':bad.append(p)
        elif args.artifacts:
            obj=Path(os.environ['RESBUILD'])/Path(p).with_suffix('.olean')
            if not obj.is_file()or(o!='-'and sha(obj)!=o):bad.append(p)
        out.append('\t'.join([p,s,l,o]))
    if args.write:args.write.write_text('\n'.join(out)+'\n')
    print('required',len(required),'matching',len(required)-len(bad),'unconfirmed',len(bad))
    if bad:print('first missing',bad[:8])
    return int(bool(bad))
if __name__=='__main__':sys.exit(main())
