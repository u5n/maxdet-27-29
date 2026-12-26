"""Untrusted synthesis of integer inputs for the packed formal checker."""
from math import isqrt
CUT=(2**26*198087192576-1)**2

def root(q,e):
    if e==1:return q
    if e==2:return isqrt(q)
    high=1<<((q.bit_length()+e-1)//e)
    while True:
        k=((e-1)*high+q//(high**(e-1)))//e
        if k>=high:break
        high=k
    assert high**e<=q<(high+1)**e
    return high

def code(row):
    return sum((int(x)+32)<<(6*i) for i,x in enumerate(row))

def flat(g):
    return code([x for row in g for x in row])

def expand(u,r):
    g=[[((u>>(6*(i*r+j)))&63)-32 for j in range(r)] for i in range(r)]
    assert flat(g)==u
    return g

def decimal(n):
    return f'0x{n:x}'

def frame(g):
    r=len(g);d=1;k=[];t=[]
    for i in range(r):
        x=g[i][:i]
        assert g[i][i]==27 and all(g[j][i]==x[j] for j in range(i))
        u=[sum(b*c for b,c in zip(a,x)) for a in k]
        t.append([-y for y in u]+[d]+[0]*(r-i-1))
        e=27*d-sum(y*z for y,z in zip(x,u))
        assert e>0
        j=[[e*k[a][b]+u[a]*u[b] for b in range(i)]for a in range(i)]
        assert all(y%d==0 for row in j for y in row)
        k=[[y//d for y in row]+[-v]for row,v in zip(j,u)]+[[-v for v in u]+[d]]
        d=e
    a=t+k
    h=max((abs(x) for row in a for x in row),default=0).bit_length()
    big=sum((x+(1<<h))<<((h+12)*(r*i+r-1-j))for i,row in enumerate(a)for j,x in enumerate(row))
    lo=root(CUT*d**(26-r),27-r) if r<27 else 0
    return (r,h,big,flat(g),d,lo)

def show(frame):
    r,h,b,g,d,l=frame
    return f'⟨{r},{h},{decimal(b)},{decimal(g)},{d}⟩',str(l)
