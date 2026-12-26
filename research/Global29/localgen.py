"""Integer data generator for the optional 27-to-28 local sieve.

screen(page) returns (root, [(prime, jump, evenMask, oddMask), ...]).
Both root and jump are square roots of the factors skipped in the test.
allow(screen, e) expects the actual (unscaled) positive determinant.
No correctness depends on the choice of jumps or on this program.
"""
PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)

def valuation(p,n):
    assert n>0
    d=0
    while n%p==0:
        d+=1
        n//=p
    return d,n

def score(p,d,u):
    if p==2:
        return ((u%8)//2+2*(d%2)*(u%8 in (3,5)))%4
    if d%2==0:
        return 0
    return (p%4==3)+2*(pow(u,(p-1)//2,p)!=1)

def screen(page,primes=PRIMES,root=1<<27):
    D,W,_,lines,_=page
    assert D>0 and W>0 and len(lines)==27
    vals=[W//a[3] for a in lines]
    assert all(W%a[3]==0 and a[3]>0 for a in lines)
    filters=[]
    for p in primes:
        assert p in PRIMES
        d,u=valuation(p,D)
        m=sum(score(p,*valuation(p,b))for b in vals)
        mod=8 if p==2 else p
        masks=[sum(1<<r for r in range(mod) if r%p and
            (m+score(p,d+k,u*r)+score(p,k,r))%4==0) for k in (0,1)]
        cnt=sum(v.bit_count() for v in masks)
        if cnt==2*(mod-mod//p):
            continue
        jump=1 if p==2 else p**max(0,(d-3)//2)
        unit_count=mod-mod//p
        priority=(masks[0].bit_count()+masks[1].bit_count()/p)/unit_count
        filters.append((priority,(p,jump,*masks)))
    return root,[v for _,v in sorted(filters)]

def render(s):
    root,vs=s
    return '⟨'+str(root)+',['+','.join('⟨'+','.join(map(str,v))+'⟩'for v in vs)+']⟩'

def allow(s,e):
    root,vs=s
    if root==0 or e%(root*root):
        return True
    e//=root*root
    for p,jump,a,b in vs:
        if jump==0 or e%(jump*jump):
            continue
        t=e//(jump*jump)
        for _ in range(10):
            if t%p:
                if not (a >> (t%(8 if p==2 else p)))&1:
                    return False
                break
            t//=p
            a,b=b,a
    return True

def dead(s):
    return any(a==0 and b==0 for _,_,a,b in s[1])
