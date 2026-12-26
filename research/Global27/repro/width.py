"""Exact auxiliary tests at the independence-number cutoff.

The second test concerns only the arithmetic relaxation. The resulting
positive definite matrix does not have square determinant.
"""
from fractions import Fraction as Q
from math import prod,isqrt
from frame import frame

R=198087192576
T=4**26*R**2

def main():
    # Check all scalar inequalities used for a complement of size 12.
    slack=[]
    for s in range(1,13):
        for d in range(8):
            debt=Q(d*d,42+s*d)
            ticket=1+(debt-Q(23,60))/Q(42,5)
            x=Q(11,10)*ticket
            w=1+Q(s*d,42)
            assert x**s>=w and x>0
            slack.append((x**s-w,s,d))
    U=28**14*24**12*Q(11,10)**12*Q(42,5)
    assert U<T
    print('minimum nonempty-cell slack',*min(slack))
    print('bound over target',U/T, float(U/T))
    # A 14-by-14 fixed minor and five cells with disjoint two-entry profiles.
    g=[[27 if i==j else -1 for j in range(27)]for i in range(27)]
    cells=(3,3,3,3,1)
    a=14
    for j,n in enumerate(cells):
        for i in range(a,a+n):
            for t in [2*j,2*j+1,*range(a,i)]:g[i][t]=g[t][i]=3
        a+=n
    assert a==27 and all(g[i][j]==-1 for i in range(14)for j in range(i))
    # Positive leading determinants are asserted in frame().
    D=frame(g)[4]
    exact=28**13*24**13*prod(1+Q(s*5,42)for s in cells)*(14-sum(Q(s*25,42+s*5)for s in cells))
    assert D==exact and D>T and D!=isqrt(D)**2
    print('fourteen-pin relaxation, determinant',D)
    print('over target',Q(D,T),D/T)
    print('between consecutive squares',isqrt(D),isqrt(D)+1)
if __name__=='__main__':main()
