"""Link each additional source to a successful run in its original log.
The object inventory is a second, optional cross-check. This is not a
substitute for rerunning Lean.
"""
from pathlib import Path
from collections import Counter
import re,argparse,sys

ROOT=Path(__file__).resolve().parents[1]
DIR=ROOT/'logs'/'round2'
SHA='[a-f0-9]{64}'

def module(s):return s[:-5].replace('/','.')
def sources(plan):
    return {m:h for h,m in re.findall(r'^('+SHA+r') ([\w.]+) <-',plan.read_text(),re.M)}
def objects(obj):
    return {m:(s,h) for m,s,h in re.findall(r'^([\w.]+) ('+SHA+') ('+SHA+') ',obj.read_text(),re.M)}
def recorded():
    rows={}
    def put(f,name,src,obj='-'):
        rows[name,src]=(f.relative_to(ROOT).as_posix(),obj)
    for f in sorted(DIR.glob('*.log')):
        data=f.read_text(errors='replace')
        for m,src,ret,obj in re.findall(
                r'^[^ \n]+ build (Cover\.[\w.]+) source_SHA256=('+SHA+r')\n'
                r'[^\n]*\$ lean -j1[^\n]*-DElab.async=false -DwarningAsError=true[^\n]*\n'
                r'(?:[^\n]*\n){0,8}?[^\n]*?exit (0) \1 wall [^\n]+\n'
                r'[^\n]*output_SHA256=('+SHA+r') \1$',data,re.M):
            put(f,m,src,obj)
    for f in sorted((ROOT/'Global29'/'logs').glob('*.log')):
        data=f.read_text(errors='replace')
        if '-DElab.async=false -DwarningAsError=true'not in data:continue
        for m,src,obj in re.findall(
                r'^[^ \n]+ build (Global29/[\w/]+\.lean) src ('+SHA+r')\n'
                r'(?:[^\n]*\n){0,5}?[^ \n]+ status 0 \1 [^\n]* olean ('+SHA+r')$',data,re.M):
            put(f,module(m),src,obj)
        if 'BUILD SUCCESS' in data:
            for src,m in re.findall(r'^('+SHA+r')  (Global29/[\w/]+\.lean)$',data,re.M):
                put(f,module(m),src)
    f=ROOT/'Global27'/'logs/build.log'
    for src,m in re.findall(r'^\S+ OK \S+ ('+SHA+r') (Global27/[\w/]+\.lean)$',f.read_text(),re.M):
        put(f,module(m),src)
    return rows

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plan',type=Path,default=DIR/'audit/all-modules.log')
    p.add_argument('--objects',type=Path)
    p.add_argument('--progress',type=Path,help='only inspect existing results in this object tree')
    a=p.parse_args()
    marks=recorded()
    src=sources(a.plan)
    assert len(src)>=945
    obs=objects(a.objects)if a.objects else None
    if obs is not None:
        assert {m:s for m,(s,_)in obs.items()}==src
    first=sources(ROOT/'logs/all-modules.log')
    assert len(first)==945 and all(src.get(m)==h for m,h in first.items())
    if obs is not None:
        times={m:t for m,t in re.findall(r'^([\w.]+) '+SHA+' '+SHA+
                r' (\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\+00:00) ',a.objects.read_text(),re.M)}
        assert set(times)==set(src)
        edges=[(n,d) for n,s in re.findall(r'^'+SHA+r' ([\w.]+) <-(.*)$',
                a.plan.read_text(),re.M)if n not in first for d in s.split()]
        late=[(n,d)for n,d in edges if times[n]<times[d]]
        assert not late,late
        print('new direct imports checked for timestamp order',len(edges))
    counts=Counter()
    missing=[]
    pending=[]
    indexed=0
    print('module source_sha256 build_log build_object_sha256')
    for m,s in sorted(src.items()):
        if m in first:continue
        if a.progress and not (a.progress/(m.replace('.','/')+'.olean')).exists():
            pending.append(m);continue
        if (m,s) not in marks:missing.append(m);continue
        path,obj=marks[m,s]
        if obj!='-':
            indexed+=1
            if obs is not None: assert obs[m][1]==obj,(m,obs[m],obj)
        counts[m.split('.')[0]]+=1
        print(m,s,path,obj)
    print('historical',len(first),'new',sum(counts.values()),'breakdown',sorted(counts.items()))
    print('direct object hashes in additional build logs',indexed)
    print('compared against object inventory',obs is not None)
    print('pending',len(pending),'missing logs',len(missing))
    for m in missing:print('missing',m)
    if missing:sys.exit(1)
if __name__=='__main__':main()
