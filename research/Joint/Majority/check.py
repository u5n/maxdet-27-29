#!/usr/bin/env python3
"""Computer-assisted proof for a strict shifted-class majority.
Uses integer arithmetic in both generation and the final certificates.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import argparse
import os
import subprocess
import sys
import tempfile
import time
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from verify import check,parse,UNIT,det,rank,gram,full
from single import reduced,vectors,test,dot
SPECIAL=930
P=[0,0,-2,0,1,-3,2,2,3,0,-3,-3,-2,-3,0,-3,-3,-2,-3,0,-3,-1,-1,-3,2,0,-3,3,3,-1,-3,2,0,3,-3,-3,3]


def generate(mode,sanitize,out):
    args=[os.environ.get('CXX','g++'),'-O3','-std=c++20','-Wall','-Wextra']
    if sanitize:args.extend(['-fsanitize=undefined','-fno-sanitize-recover=all'])
    if mode=='reverse':args.append('-DALTERNATE')
    text=ROOT/('small.cpp'if mode=='small'else 'six.cpp')
    exe=out/mode
    dest=out/(mode+'.txt')
    print('source',mode,sha256(text.read_bytes()).hexdigest(),*args,flush=True)
    t=time.monotonic()
    subprocess.run(args+[str(text),'-o',str(exe)],check=True)
    with dest.open('wb')as f:subprocess.run([str(exe)],stdout=f,check=True)
    print('finished',mode,'elapsed',round(time.monotonic()-t,2),
          'SHA256',sha256(dest.read_bytes()).hexdigest(),flush=True)
    return parse(dest)


def letters():
    d=43
    h=29*d-15
    V=d*28**14
    def accept(value,k):
        return V*value*h**(14-k)>=(UNIT*320)**2*d**14
    alphabet=range(-27,30,4)
    single=[i for i in alphabet if accept(29*d-15*i*i,1)]
    double=sorted({z for i in single for j in single for z in alphabet
        if accept((29*d-15*i*i)*(29*d-15*j*j)-(d*z-15*i*j)**2,2)})
    check(single==[-3,1] and double==[-11,-7,-3,1,5,9,13],'Schur alphabets')
    print('Schur alphabets',single,double,flush=True)


def read(key):
    q,r,n,*v=key
    w=tuple(v[:n])
    check(320<=q<343 and 4<=r<=6 and n>=r and sum(w)==29 and w[0]>=15 and min(w)>0
          and len(v)==n*(n+1)//2,'fields')
    A=[[1]*n for _ in w]
    for i in range(n):
        for j in range(i):
            x=v[n+i*(i-1)//2+j]
            check(x%4==1 and -11<=x<=13,'entry')
            A[j][i]=A[i][j]=x
    check(len(set(map(tuple,A)))==n,'duplicate classes')
    check(rank(A)==r and det(gram(full(w,A)))==(UNIT*q)**2,'rank or full determinant')
    return w,A


def special(w,A):
    B,d=reduced(w,A)
    U=list(vectors(w,B,d))
    n=len(w)
    pairs=[(i,j)for i in range(n)for j in range(i+1)]
    t=(29,*(28*w[i]*(i==j)+w[i]*A[i][j]*w[j]for i,j in pairs))
    check(len(P)==len(t),'quadratic length')
    scores=[dot(P,(1,*(u[i]*u[j]for i,j in pairs)))for u in U]
    print('Integer separator',len(U),'vectors, minimum',min(scores),'forced total',dot(P,t),flush=True)
    check(len(U)==74 and min(scores)==0 and dot(P,t)==-234,'separator failed')
    return len(U)


def audit(keys):
    stats=Counter()
    cert=[]
    ranks=Counter()
    for index,key in enumerate(keys):
        w,A=read(key)
        ranks[key[1]]+=1
        if len(w)<=6:
            stats['six or fewer']+=1
            continue
        if index==SPECIAL:
            stats['integer']+=1
            cnt=special(w,A)
            coeffs=P
            kind='Z'
        else:
            cnt,coeffs=test(w,A)
            stats['modular' if cnt else 'empty']+=1
            kind='F31'
        stats['energy_vectors']+=cnt
        cert.append(' '.join(map(str,[index,kind,cnt,*coeffs])))
    print('All full determinants and ranks checked',sorted(ranks.items()),flush=True)
    print('Exclusion',stats,'total unequal-row counts above six',len(cert),flush=True)
    check(len(keys)==1657 and len(cert)==1196,'unexpected counts')
    return '\n'.join(cert)+'\n'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--sanitize',action='store_true')
    ap.add_argument('--alternate',action='store_true')
    ap.add_argument('--table-only',action='store_true')
    ap.add_argument('--save',type=Path)
    args=ap.parse_args()
    if not __debug__:raise RuntimeError('Run without Python optimization')
    letters()
    keys=[tuple(map(int,s.split()))for s in (ROOT/'keys.txt').read_text().splitlines()]
    check(keys==sorted(set(keys)),'invalid supplied table')
    if not args.table_only:
        with tempfile.TemporaryDirectory()as td:
            out=Path(td)
            a=generate('small',args.sanitize,out)
            b=generate('reverse',args.sanitize,out)
            check(sorted(a+b)==keys,'generator mismatch')
            if args.alternate:
                c=generate('forward',False,out)
                check(sorted(b)==sorted(c),'cross-check mismatch')
                print('All rank-six keys agree in both pivot orders.',flush=True)
    data=audit(keys)
    if args.save:args.save.write_text(data)
    else:
        check(data==(ROOT/'separators.txt').read_text(),'certificate mismatch')
        print('All separator rows match.',flush=True)


if __name__=='__main__':main()
