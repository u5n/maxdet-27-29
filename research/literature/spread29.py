"""Small, independent exact check of the restricted spread family in Sanchez.
Python 3.11+, no external input. All comparisons use integers or rationals.
This is not a general Gram census. See AUDIT_zh.md for normalization."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm

def require(test):
    if not test:
        raise ArithmeticError('failed consistency check')

def summaries(count, edge, L):
    for h in range(count+1):
        Q = (2*h)*(L//(7+edge)) + (2*(count-h))*(L//(7-edge))
        for s in range(-h,h+1,2):
            yield (h,2*s,2*s*(L//(7+edge)),Q)

def gram(p3,p5,m3,m5,u):
    n=[1,p3,p5,u,2*m3,2*m5]
    G=[[i*j for j in n] for i in n]
    for j,b in enumerate(n):
        G[j][j]+=28*b
    for j,c in [(1,-4),(2,4)]:
        G[j][0]+=c*n[j]
        G[0][j]+=c*n[j]
    G[4][4]-=8*m3
    G[5][5]+=8*m5
    return [G[i][j] for i in range(6) for j in range(i+1)]+[13*m3,17*m5]

def project(v,h3,h5):
    return [v[i]*v[j] for i in range(6) for j in range(i+1)] + [h3,h5]

def span_excludes(cols,target,p):
    piv={}
    for row in cols+[target]:
        b=[e%p for e in row]
        for i in range(len(b)):
            if b[i]==0:continue
            if i not in piv:
                if row is target:return True
                piv[i]=[(x*pow(b[i],-1,p))%p for x in b]
                break
            b=[(x-b[i]*q)%p for x,q in zip(b,piv[i])]
    return False

def exclude(c3,c5,p3,p5):
    m3,m5=c3-p3,c5-p5
    p=p3+p5
    u=28-p-2*(m3+m5)
    L=lcm(6,7,8,7*(49-p))
    star=L//(7*(49-p))
    base=(p+u)*(L//7)
    a=7+p3-p5
    B=4*L+base+a*a*star+2*m3*(L//6)+2*m5*(L//8)
    cols=[]
    rr=range(-u,u+1,2)
    for x,y,(h3,t3,b3,q3),(h5,t5,b5,q5) in product(range(-p3,p3+1,2),range(-p5,p5+1,2),summaries(m3,-1,L),summaries(m5,1,L)):
        z=7+x-y
        Q=base+z*z*star+q3+q5
        M=(Q-4*L)*B
        if M<0:continue
        m=isqrt(M)
        if m*m!=M:continue
        for root in sorted({m,-m}):
            W=root-a*z*star-b3-b5
            if W%(L//7):continue
            s=W//(L//7)-x-y
            if s in rr:
                cols.append(project([1,x,y,s,t3,t5],h3,h5))
    if not cols:return 0,'empty'
    target=gram(p3,p5,m3,m5,u)
    if span_excludes(cols,target,31):return len(cols),'span mod 31'
    # The remaining star has a homogeneous 28-vertex principal minor.
    require((c3,c5,p3,p5)==(14,0,14,0))
    return len(cols),'use separate 28-panel lemma'

def main():
    ct=[0]*3
    squares=[]
    for c5 in range(11):
        for c3 in range(31-3*c5):
            if c3+c5==0:continue
            states=0
            start=len(squares)
            for p3,p5 in product(range(c3+1),range(c5+1)):
                m3,m5=c3-p3,c5-p5
                p=p3+p5
                u=28-p-2*(m3+m5)
                if u<0:continue
                states+=1
                B=4+F(p+u,7)+F((7+p3-p5)**2,7*(49-p))+F(m3,3)+F(m5,4)
                d=F(7**(p+u)*(49-p)*48**(m3+m5),7)*B
                require(d.denominator==1)
                k=isqrt(d.numerator)
                if k*k==d:squares.append((k,c3,c5,p3,p5))
            ct[0 if not states else 1 if len(squares)==start else 2]+=1
    low=sum(k<320*7**12 for k,*_ in squares)
    high=sum(k>=329*7**12 for k,*_ in squares)
    print('signatures none / nonsquare / square',ct)
    print('square placements low / band / high',low,len(squares)-low-high,high)
    require(ct==[2,139,34] and (low,len(squares),high)==(7,44,26))
    print('k c3 c5 p3 p5 profiles test')
    results=[]
    for k,*s in sorted(squares,reverse=True):
        if k>=320*7**12:
            n,kind=exclude(*s)
            results.append(kind)
            print(k,*s,n,kind)
    require(results.count("empty")==9 and results.count("span mod 31")==27 and len(results)==37)
    # The all-background (Barba) case has nonsquare determinant.
    h=57*7**28
    require(isqrt(h)**2!=h)
if __name__=='__main__': main()
