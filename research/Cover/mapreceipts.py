"""Carry the independently matched terminal certificates across Trim.

Coordinates u and l change when slots are removed. Resolve the original
labels by an exact dictionary lookup on all six data fields, with the
original addresses restored. No identical word need be chosen twice.
"""
import argparse,collections,gzip,hashlib,sys
from pathlib import Path
from trim import unpack
from prefix import HERE

def run(path):
    db=HERE/'diagnostics'
    source={}
    with gzip.open(db/'termdata.gz','rt') as t,gzip.open(db/'resolutions.gz','rt') as r:
        for a,b in zip(t,r,strict=True):
            key=tuple(map(int,a.split()))
            assert key not in source
            source[key]=b
    assert len(source)==48872
    print('initial terminal records',len(source))
    prev=-1
    kinds=collections.Counter()
    seen=collections.defaultdict(set)
    labels=set()
    with (path/'trimmed-resolutions').open('w')as out:
        for s in (path/'trimmed-end').open():
            i,k,l,t,y,d=map(int,s.split())
            if i!=prev:
                assert i>prev
                prev=i
                ids=unpack(path/'trim',i)[5]
            key=(i,ids[k],ids[l],t,y,d)
            answer=source.pop(key)
            if answer.startswith('R '):mode='rank'
            else:
                typ,p,index,_=answer.split()
                assert typ=='L'
                p=int(p)
                labels.add(p)
                mode='odd'if p<21730 else 'free'
            kinds[mode]+=1
            seen[mode].add(i)
            out.write(answer)
    print('retained',sum(kinds.values()),dict(kinds),'other',len(source))
    print('distinct registered indices',len(labels),'cores by type',{k:len(v)for k,v in seen.items()})
    for name in ('trimmed-pairs','trimmed-end','trimmed-mask','trimmed-resolutions'):
        b=(path/name).read_bytes()
        destination=db/(name+'.gz')
        destination.write_bytes(gzip.compress(b,mtime=0))
        assert gzip.decompress(destination.read_bytes())==b
        print(hashlib.sha256(b).hexdigest(),name,'lines',b.count(b'\n'))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    a=p.parse_args();run(a.path)
