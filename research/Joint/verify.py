#!/usr/bin/env python3
"""Reproduce the 18-by-18 joint shifted-class test, from source.

The two C++ programs generate one-sided candidates. Python checks the
determinants and ranks again and tests all ordered pairs with two moments.
The optional second pass reverses the rank-six pivot order and uses another
determinant evaluation. It shares substantial code with the primary pass.
"""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import time
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'Tetra'))
from profiles import det,rank,gram,full,power

UNIT=2**28*7**12
MATRIX=(320,5,5,18,4,3,3,1,1,1,1,1,1,5,1,-3,1,1)


def check(ok,why):
    if not ok:
        raise ValueError(why)


def alphabets():
    # Integer Schur bounds on one or two arbitrary outside vertices.
    s=18
    d=28+s
    h=29*d-s
    V=d*28**(s-1)
    def passes(value,k):
        return V*value*h**(11-k)>=(UNIT*320)**2*d**11
    alphabet=range(-27,30,4)
    single=[i for i in alphabet if passes(29*d-s*i*i,1)]
    double=sorted({z for i in single for j in single for z in alphabet
                   if passes((29*d-s*i*i)*(29*d-s*j*j)-(d*z-s*i*j)**2,2)})
    check(single==[-3,1] and double==[-11,-7,-3,1,5,9,13],'Schur alphabets')
    print('Schur alphabets',single,double)


def load(row):
    q,r,n,*vals=row
    sizes=tuple(vals[:n])
    pairs=vals[n:]
    check(320<=q<343 and 4<=r<=6 and n>=r and sum(sizes)==29 and sizes[0]>=18
          and min(sizes)>0 and n*(n-1)==2*len(pairs),('fields',row))
    A=[[1]*n for _ in sizes]
    for i in range(n):
        for j in range(i):
            A[j][i]=A[i][j]=pairs[i*(i-1)//2+j]
    check(len(set(map(tuple,A)))==n and all(-11<=v<=13 and v%4==1 for v in pairs),('blocks',row))
    check(rank(A)==r,('rank',row))
    check(det(gram(full(sizes,A)))==(UNIT*q)**2,('Bareiss',row))
    pp,tr=power(sizes,A)
    needs=set((28*pp[0][i][i]+pp[1][i][i],28*pp[1][i][i]+pp[2][i][i])for i in range(n))
    return (q,r,tr),sizes,A,needs


def integers(sizes,A,wanted):
    # Exact integer loop, with the large class sum singled out. The diagonal
    # of A is one. For u=(v,x), u^T A u = v^2+2*v*row+x^T B x.
    first={a for a,_ in wanted}
    B=[a[1:] for a in A[1:]]
    supply=set()
    count=0
    for x in product(*(range(-w,w+1,2)for w in sizes[1:])):
        row=sum(v*y for v,y in zip(A[0][1:],x))
        y=[sum(a*b for a,b in zip(x,z)) for z in B]
        Q=sum(a*b for a,b in zip(x,y))
        k=-sizes[0]
        k+=(1-k-sum(x))%4
        for v in range(k,sizes[0]+1,4):
            count+=1
            a=v*v+2*v*row+Q
            if a not in first:continue
            b=sizes[0]*(v+row)**2+sum(w*(v*t+l)**2 for w,t,l in zip(sizes[1:],A[0][1:],y))
            if (a,b) in wanted:supply.add((a,b))
    return supply,count


def run(keys):
    alphabets()
    src=[]
    groups=defaultdict(list)
    nbyrank=Counter()
    boxes=0
    for row in sorted(keys):
        data=load(row)
        groups[data[0]].append(len(src))
        nbyrank[data[0][1]]+=1
        boxes+=prod(v+1 for v in data[1])
        src.append(data)
    print('Full 29 by 29 determinants',len(src),'ranks',sorted(nbyrank.items()))
    print('q distribution',sorted(Counter(k[0]for k,*_ in src).items()))
    print('Trace keys',len(groups),'ordered pairs',sum(len(g)**2 for g in groups.values()))
    check(nbyrank=={4:1,5:1126,6:145},'unexpected rank counts')
    kept=0
    directed=0
    entries=0
    for group in groups.values():
        wanted=set().union(*(src[j][3]for j in group))
        supply={}
        for i in group:
            supply[i],count=integers(src[i][1],src[i][2],wanted)
            entries+=count
        for i in group:
            for j in group:
                if not src[j][3]<=supply[i]:continue
                directed+=1
                if src[i][3]<=supply[j]:
                    print('Survivor',keys[i],keys[j])
                    check(keys[i]==keys[j]==MATRIX,'unexpected pair')
                    kept+=1
    print('Sum vectors before and after normalization',boxes,entries)
    print('First direction',directed,'both directions',kept)
    check(kept==1,'expected one ordered pair')


def parse(path):
    rows=[]
    for line in path.read_text().splitlines():
        *row,multiplicity=map(int,line.split())
        check(multiplicity>0,'multiplicity')
        rows.append(tuple(row))
    check(len(rows)==len(set(rows)),'duplicate compressed keys')
    return rows


def build(src,label,out,sanitize=False,alternate=False):
    exe=out/label
    txt=exe.with_suffix('.txt')
    cpp=ROOT/(src+'.cpp')
    args=[os.environ.get('CXX','g++'),'-O3','-std=c++20','-Wall','-Wextra']
    if sanitize:args.extend(['-fsanitize=undefined','-fno-sanitize-recover=all'])
    if alternate:args.append('-DALTERNATE')
    print(label,'source',sha256(cpp.read_bytes()).hexdigest(),*args,flush=True)
    t=time.monotonic()
    subprocess.run(args+[str(cpp),'-o',str(exe)],check=True)
    with txt.open('wb')as f:
        subprocess.run([str(exe)],stdout=f,check=True)
    print(label,'elapsed',round(time.monotonic()-t,2),'SHA-256',sha256(txt.read_bytes()).hexdigest(),flush=True)
    return txt


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--sanitize',action='store_true')
    ap.add_argument('--alternate',action='store_true')
    ap.add_argument('--table-only',action='store_true',help='verify just the supplied table and moment rejection')
    a=ap.parse_args()
    if not __debug__:raise RuntimeError('Run without Python optimization')
    expected=[tuple(map(int,u.split()))for u in (ROOT/'keys.txt').read_text().splitlines()]
    check(expected==sorted(set(expected)),'invalid checked-in table')
    if not a.table_only:
        with tempfile.TemporaryDirectory()as td:
            out=Path(td)
            low=parse(build('small','small',out,a.sanitize))
            six=parse(build('six','primary',out,a.sanitize))
            check(sorted(low+six)==expected,'primary search mismatch')
            if a.alternate:
                rev=parse(build('six','alternate',out,alternate=True))
                check(sorted(rev)==sorted(six),'alternative search mismatch')
                print('All rank-six compressed keys coincide under reversed pivot ordering.',flush=True)
    run(expected)


if __name__=='__main__':main()
