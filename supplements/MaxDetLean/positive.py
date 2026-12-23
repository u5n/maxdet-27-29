from math import prod
from pathlib import Path
from itertools import combinations
import sys

def det(G,I):
    A=[[G[i][j] for j in I] for i in I]
    old=1
    for k in range(len(I)-1):
        for j in range(k+1,len(I)):
            for i in range(k+1,len(I)):
                A[j][i],rem=divmod(A[k][k]*A[j][i]-A[j][k]*A[k][i],old)
                assert rem==0
        old=A[k][k]
    return A[-1][-1]

def make(ref,dest):
    w=Path(ref).read_text().splitlines()
    with open(dest,'w') as o:
        for n in (27,29):
            c=w.index(str(n))+1
            X=[[1 if t=='+' else -1 for t in r] for r in w[c:c+n]]
            for name,M in [('rows',X),('columns',list(zip(*X)))]:
                print(n,name,file=o)
                Z=[[prod(r)*v for v in r] for r in M]
                G=[[sum(a*b for a,b in zip(r,s)) for s in Z] for r in Z]
                def best(I,k):return max(combinations(I,k),key=lambda J:det(G,J))
                A=tuple(range(n))
                layers=[A,best(A,n-2)]
                while len(layers[-1])>2:
                    layers.append(best(layers[-1],len(layers[-1])-1))
                for I in reversed(layers):
                    row=''
                    for j,i in enumerate(I):
                        for k in I[:j]:
                            t,r=divmod(G[i][k]-(-1 if n==27 else 1),4)
                            assert r==0
                            row+=chr(75+t)
                    print(row,file=o)
if __name__=='__main__':make(*sys.argv[1:])
