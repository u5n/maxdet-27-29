"""Generate hints for Global29.Jacobi.drop on ordinary integer determinants.

factorint is a speed hint only. A supplied factor must satisfy all
the conditions of the proof independently, even if it is composite.
"""
import math
from functools import lru_cache

def scan(a,b,n=128):
    sign=1
    for _ in range(n):
        if b==1:return sign
        if not a:return 0
        c=a if a%2 else b-a
        if (c%4==3 and b%4==3)!=(a%2==0 and b%4==3):
            sign=-sign
        a,b=b%c,c
    return 0

def drop(D,e,m):
    return m%2==1 and e%m==0 and math.gcd(m,e//m)==1 and math.gcd(m,D)==1 and scan(-D%m,m)==-1

@lru_cache(maxsize=16384)
def factors(n):
    try:
        from sympy import factorint
        return tuple(sorted((int(p),int(k)) for p,k in factorint(n).items()))
    except ImportError:
        items=[]
        p=3
        while p*p<=n:
            if n%p==0:
                k=0
                while n%p==0:
                    n//=p
                    k+=1
                items.append((p,k))
            p+=2
        if n>1:items.append((n,1))
        return tuple(items)

@lru_cache(maxsize=32768)
def witness(D,e):
    if D<=0 or e<=0:return 0
    n=e//(e & -e)
    while (g:=math.gcd(n,D))>1:n//=g
    # Prefer a small prime divisor for a shorter reciprocal certificate.
    for p,k in factors(n):
        if k%2==0:continue
        if drop(D,e,p**k):return p**k
    return 0
