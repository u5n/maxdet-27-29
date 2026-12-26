#!/usr/bin/env python3
"""Reproduce the non-Lean deletion calculations with Python and C++20.

The default operation compares all certificate tables to the supplied
files. Use --emit DIR only when regenerating into a new directory.
"""

import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from math import isqrt
from pathlib import Path
import subprocess
import tempfile

from frontier import BASE,R,actual,bareiss,depth,graph,parts,prepare,signature
from square import kernel
from exceptional import work
from cover import iso,key,obstruction,read

HERE=Path(__file__).resolve().parent
ARCHIVE=HERE.parents[2]/"order27.txt.gz"
REFERENCE="1c1762511039fb467576433b2abadf800ca6b5ed4f92e80f819ff7b2f772d7dc"
SHAPES={4:(2,1,1,0,0,0),5:(2,2,1,0,0,0),6:(2,2,2,0,0,0),10:(2,2,2,2,1,1)}
VALUES={4:41008724608407416340480,5:40745658448315621785600,
        6:40473741836494213632000,10:39256600278625399530000}

def setup():
    assert sha256(ARCHIVE.read_bytes()).hexdigest()==REFERENCE
    archive=list(read(ARCHIVE))
    assert len(archive)==3868
    buckets=defaultdict(list)
    for i,(k,G) in enumerate(archive):
        buckets[k,key(G)].append(i)
    print("archive SHA256",REFERENCE,flush=True)
    return archive,buckets

def permutations(archive,buckets):
    out=["index\tearlier\tk\tpermutation"]
    for group in buckets.values():
        if len(group)<2:continue
        seen=[]
        for i in group:
            k,G=archive[i]
            for j in seen:
                eq=iso(G,archive[j][1])
                if eq is not None:
                    assert j<i and archive[j][0]==k
                    out.append(f"{i}\t{j}\t{k}\t"+' '.join(map(str,eq)))
                    break
            else:
                seen.append(i)
    assert len(out)==100
    print("archive entries with an explicit earlier permutation",len(out)-1,flush=True)
    return out

class Destinations:
    """Every square candidate receives a local mark or a checked permutation."""

    def __init__(self,archive,buckets):
        self.archive=archive
        self.buckets=buckets
        self.out=["scan\tserial\tk\tmatrix_SHA256\tobstruction\twitness"]
        self.sizes=Counter()
        self.reached=defaultdict(set)

    def test(self,label,k,G):
        assert bareiss(G)==4**26*k**2
        fingerprint=sha256(' '.join(str(G[i][j]) for i in range(27)
                                     for j in range(i)).encode()).hexdigest()
        code=k,key(G)
        rows=[]
        for i in self.buckets.get(code,()):
            eq=iso(G,self.archive[i][1])
            if eq is not None:
                rows.append((i,eq))
                self.reached[label].add(i)
        if rows:
            i,perm=rows[0]
            assert k==self.archive[i][0] and i!=2761
            kind="archive"
            proof=f"{i} "+' '.join(map(str,perm))
        else:
            p=obstruction(G)
            assert p,(label,k,fingerprint)
            kind="prime"
            proof=str(p)
        self.sizes[label]+=1
        self.out.append(f"{label}\t{self.sizes[label]}\t{k}\t{fingerprint}\t{kind}\t{proof}")
        return kind

def standard(exe,folder,k,base):
    """Yield every terminal accepted by the outward-rounded filter."""
    with (folder/"profiles").open("w") as stream:
        active=prepare(stream,k,base)
    with (folder/"profiles").open() as src,(folder/"leaves").open("w") as dst:
        subprocess.run([exe],stdin=src,stdout=dst,check=True)
    stages=[[0,0,0] for _ in range(k)]
    seen=set()
    totals=Counter()
    with (folder/"leaves").open() as f:
        for line in f:
            kind,*words=line.split()
            idx,*data=map(int,words)
            assert idx in active and idx not in seen
            if kind=="done":
                assert len(data)==1+3*k and data[0]==totals[idx]
                assert data[0]<=data[-1] and (k==2 or data[0]==data[-1])
                for i,v in enumerate(data[1:]):stages[i//3][i%3]+=v
                seen.add(idx)
                continue
            assert kind=="hit" and len(data)==2*k
            L=active[idx]
            masks=data[::2]
            signs=data[1::2]
            assert all(0<=u<1<<sum(L) for u in masks)
            assert all(0<=u<1<<i for i,u in enumerate(signs))
            totals[idx]+=1
            yield idx,L,masks,signs
    assert seen==set(active)
    print("level / profile choices / actual masks / accepted signed extensions")
    for i,row in enumerate(stages):print(i+1,*row)
    print("terminals sent to Python",sum(totals.values()),flush=True)

def matrix(L,masks,signs):
    edges=[[3 if s>>j&1 else -1 for j in range(i)] for i,s in enumerate(signs)]
    return actual(L,masks,edges)

def relaxation(exe,folder,k):
    cutoff=BASE[k]
    winner=graph(SHAPES[k])
    counts=Counter()
    results=Counter()
    for _,L,masks,signs in standard(exe,folder,k,cutoff):
        G=matrix(L,masks,signs)
        q,r=divmod(bareiss(G),4**26)
        assert not r and q>0
        if q<cutoff:
            counts["small"]+=1
            continue
        d=depth(G)
        counts[d]+=1
        assert d<=k
        if d==k:
            assert q<=VALUES[k]
            if q==VALUES[k]:assert iso(G,winner) is not None
            results[q,signature(G)]+=1
    assert max(v for v,s in results)==VALUES[k]
    print("terminal counts by minimum deletion size",dict(counts))
    for (v,s),copies in sorted(results.items(),reverse=True):
        print("presentations",copies,"D",v,"component degree sequences",s)
    print("relaxation layer",k,"passed",flush=True)

def integral(exe,folder,k,targets):
    cutoff=R**2 if k==2 else BASE[6]
    label=f"ordinary{k}"
    hist=Counter()
    current=None
    for idx,L,masks,signs in standard(exe,folder,k,cutoff):
        if idx!=current:
            current=idx
            det=kernel(k,L)
        value=det(masks,signs)
        if value<cutoff:
            hist["small"]+=1
            continue
        q=isqrt(value)
        hist["large"]+=1
        if q*q!=value:continue
        G=matrix(L,masks,signs)
        assert bareiss(G)==value*4**26
        dist=depth(G)
        assert dist<=k
        hist[dist]+=1
        if dist==k:hist[targets.test(label,q,G)]+=1
    print(label,"exact counts",dict(hist),"archive indices hit",len(targets.reached[label]),flush=True)

def exceptional(targets):
    hist=Counter()
    label="exceptional2"
    for L in parts(25):
        for q,G in work(L,hist):
            assert depth(G)==2
            hist[targets.test(label,q,G)]+=1
    print(label,"exact counts",dict(hist),"archive indices hit",len(targets.reached[label]),flush=True)

def witnesses():
    for d,shape in SHAPES.items():
        G=graph(shape)
        v=VALUES[d]
        assert bareiss(G)==4**26*v
        assert depth(G)==d
        assert v>=R**2 and isqrt(v)**2!=v
        print("witness distance",d,"deleted matching sizes",shape,"D",v,"nonsquare")
    assert BASE[6]>40420537762168229068800>40117198483591004160000
    assert isqrt(BASE[6])==201180868465

def table(file,rows,emit):
    data=('\n'.join(rows)+'\n').encode()
    if emit:
        with (emit/file).open("xb") as out:out.write(data)
    else:
        assert (HERE/file).read_bytes()==data,file
    print(file,len(rows)-1,"records SHA256",sha256(data).hexdigest(),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',type=Path,help="write tables to a new directory")
    args=parser.parse_args()
    if args.emit:args.emit.mkdir()
    archive,buckets=setup()
    targets=Destinations(archive,buckets)
    table("repetitions.tsv",permutations(archive,buckets),args.emit)
    witnesses()
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        exe=folder/"filter"
        subprocess.run(["g++","-O3","-std=c++20","-Wall","-Wextra","-Werror",
                        str(HERE/"frontier.cpp"),"-o",str(exe)],check=True)
        for k in (4,5,6):relaxation(exe,folder,k)
        for k in (2,3,4,5):integral(exe,folder,k,targets)
    exceptional(targets)
    assert targets.sizes==Counter(ordinary2=1786,exceptional2=75,ordinary3=81)
    represented=targets.reached["ordinary2"]|targets.reached["exceptional2"]
    assert len(represented)==401
    print("archive indices reached at distance 2, including repeated rows",len(represented))
    print("archive indices reached at distance 3 in the higher scan",sorted(targets.reached["ordinary3"]))
    table("coverage.tsv",targets.out,args.emit)
    print("All external checks passed. No Lean compilation is performed by this script.")

if __name__=="__main__":
    main()

