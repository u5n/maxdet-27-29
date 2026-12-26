"""Small integer checks in minimum.md."""
from itertools import combinations_with_replacement,product
from math import isqrt


def squarefree(n):
    for k in range(2,isqrt(n)+1):
        while n%(k*k)==0:
            n//=k*k
    return n


def check():
    L=[v for v in range(-27,29,4) if v!=1]
    assert [squarefree(a*a-1) for a in L]==[182,33,10,14,30,3,2,6,5,42,2,110,39]
    triangles=[(a,b,c) for a,b,c in combinations_with_replacement(L,3)
               if 1+2*a*b*c==a*a+b*b+c*c]
    assert triangles==[(-3,-3,17)]
    labels=[]
    for t in (1,3,5,7):
        E=(399-7*t*t)//2
        assert E>0 and not any((a+c)*(29-a-c)+36*a*c==E
                               for a in range(1,29) for c in range(1,29-a))
        labels += [(t,a,v) for a,v in product(range(1,15),L)
                   if a*(29-a)*(v*v-1)==8*E]
    assert labels==[(3,1,-7),(3,8,-3),(7,1,-3)]
    s=[(a,u,v) for a in (1,8) for u,v in product(range(-28,29,2),repeat=2)
       if a*u*u+(29-a)*v*v==1568]
    assert s==[(8,-14,0),(8,14,0)]
    print('Rank-two arithmetic',triangles,labels,s)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    check()
