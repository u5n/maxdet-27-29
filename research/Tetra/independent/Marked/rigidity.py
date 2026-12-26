"""Finite check of the row and column support alternatives in Rigidity.md.

Enumerate counts of +1,-1,0 in each shifted class, retaining only
necessary conditions for a rank-one change preserving the other Gram.
No divisibility argument about *which classes* must be full is used.
"""
from collections import Counter
from itertools import product
from math import comb

COLUMN=((1,1,1),(1,1,5),(1,5,1))
ROWS={
    10:((18,7,3,1),(-3,1,-7)),
    21:((21,6,1,1),(-3,1,-11)),
}


def signs(n):
    return [(a+b,a-b) for a in range(n+1) for b in range(n+1-a)]


def scan(size,A,row_side):
    tested=0
    possible=Counter()
    for shape in product(*(signs(n) for n in size)):
        tested+=1
        support,u=zip(*shape)
        s=sum(support)
        if s<4 or s%2:
            continue
        r=[sum(a*b for a,b in zip(v,u)) for v in A]
        # u^t G u = s^2 t.
        t,rem=divmod(28*s+sum(a*b for a,b in zip(u,r)),s*s)
        if rem or not 1<=t<=29:
            continue
        h=s*t-28
        if not all((a+b==0 or c==h) and (a==b or c==-h) and
                   (a==n or (abs(c)<=s*t and (c-s*t)%(2*s)==0))
                   for a,b,c,n in zip(support,u,r,size)):
            continue
        # M v = (28 u + r) / s. On the row side the sum over O
        # has modulus at most 14 t, since each column sum on O
        # is -4, -14 or -12. On the other side all row sums have
        # modulus at most 15 except for one row of sum 21.
        end=len(u)-int(row_side)
        q,rem=divmod(sum(28*u[i]+r[i]*size[i] for i in range(end)),s)
        assert not rem
        if abs(q)>(14*t if row_side else 15*t+6):
            continue
        assert (s,t)==(14,2)
        if row_side:
            assert not support[-1] and sum(u)==0
        else:
            assert not any(u)
        possible[s,t]+=1
    assert tested==prod_count(size)
    assert possible and set(possible)=={(14,2)}
    return tested,possible


def prod_count(size):
    count=1
    for n in size:
        count*=comb(n+2,2)
    return count


def pairs(size):
    return sum(comb(n,2) for n in size)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("Changed columns",scan((22,4,3),COLUMN,False))
    for kind,(size,a) in ROWS.items():
        A=[(1,1,1,x) for x in a]+[a+(1,)]
        print("Changed rows, type",kind,scan(size,A,True))
        x,y=pairs(size),pairs((22,4,3))
        elementary=29+2*comb(29,2)
        print("Degrees, column / row / both / either",
              elementary+y,elementary+x,x+y,2*elementary)


if __name__=='__main__':
    main()
