"""Emit the certified two-row matching cases. Run with Python 3.10+.

A complete proposed profile is (E,alpha,y). Repetition of the same
profile or of a profile with the same energy is safe. No symmetry
restrictions are assumed. Every generation claim used by the final
theorem is rechecked in the kernel.
"""
from fractions import Fraction
import math
from pathlib import Path
import sys
import localgen

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'generators'/'upper'))
import gen
GOAL=1188957517256767569920**2
gen.T=GOAL
CASES={
    8:(13,1,[]),
    11:(12,1,[(26,25,1)]),
    41:(11,4,[(26,2,-1),(26,3,-1)]),
    43:(10,3,[(25,24,-1),(26,23,-1),(26,25,-1)]),
    48:(11,3,[(26,25,1)]),
    51:(10,3,[(24,23,1),(26,25,1)]),
    92:(8,8,[(24,2,-1),(24,3,-1),(25,4,-1),(25,5,-1),(26,6,-1),(26,7,-1)]),
    93:(8,5,[(21,3,-1),(21,4,-1),(24,23,-1),(25,22,-1),(26,24,-1),(26,25,-1)])}

def inverse(H):
    n=len(H)
    G=[[Fraction(x) for x in row]+[Fraction(i==j)for j in range(n)]for i,row in enumerate(H)]
    for i in range(n):
        pivot=G[i][i]
        G[i]=[x/pivot for x in G[i]]
        for j in range(n):
            if j!=i and G[j][i]:
                G[j]=[v-G[j][i]*x for v,x in zip(G[j],G[i])]
    a=math.lcm(*(x.denominator for row in G for x in row[n:]))
    return a,[[int(x*a)for x in row[n:]] for row in G]

def vec(n,h):
    if n==0:
        yield [],h
        return
    for v in range(-2,3):
        c=3*v*v+v
        if c<=h:
            for tail,b in vec(n-1,h-c):
                yield [v]+tail,b

def profiles(fuel):
    for u in range(fuel//2+1):
        for j in range(min(u,fuel//2-u)+1):
            P=2*j-u
            for T in range(abs(P),2*u+1,2):
                yield P,6*u+T

def sparse(M):
    return str([[(j,t)for j,t in enumerate(row)if t] for row in M]).replace(' ','')

def struct(*fields):
    return '⟨'+','.join(map(str,fields))+'⟩'

def arr(vs):
    return '['+','.join(vs)+']'

def tree(i,n,h,limit=290):
    from functools import cache
    @cache
    def work(n,h):
        if n==0:
            return len(list(profiles(h)))
        return sum(work(n-1,h-c) for c in (10,2,0,4,14) if c<=h)
    decl=[]
    def visit(y,n,h):
        if n==0 or work(n,h)<=limit:
            proof='by decide +kernel'
        else:
            args=[]
            for x in range(-2,3):
                c=3*x*x+x
                if c>h:
                    args.append('(by decide +kernel)')
                else:
                    child=visit([x]+y,n-1,h-c)
                    args.append(f'(plan{i}.enter {y} {h} {n-1} ({x}) {child})')
            proof=f'plan{i}.step {y} {h} {n-1}\n    '+'\n    '.join(args)
        k=f'sub{i}_{len(decl)}'
        decl.append(f'private theorem {k} : plan{i}.walk {y} {h} {n} = true :=\n  {proof}\n')
        return k
    name=visit([],n,h)
    print('    tree',i,len(decl),'declarations',flush=True)
    return '\n'.join(decl)+f'\ntheorem done{i} : plan{i}.done = true := {name}'

def emit(i):
    m,q,residual=CASES[i]
    n=27-2*m
    raw=[[0]*27 for _ in range(27)]
    for x,y,v in residual+[(q+2*j,q+2*j+1,-1)for j in range(m)]:
        raw[x][y]=raw[y][x]=v
    ix=[*range(q),*range(q+2*m,27)]
    H=[[28*(j==k)+4*raw[j][k] for k in ix] for j in ix]
    a,K=inverse(H)
    t=list(map(sum,K))
    b=(12+m)*a+12*sum(t)
    W=192*a*b
    stride=W//12
    D,V,Z,ls,adj=gen.algebra(raw)
    lines=[(gen.pack(row),s,d,c,str(same).lower())for row,s,d,c,same in ls]
    page=(D,V,Z,lines,[])
    root=2**(27+max(0,(localgen.valuation(2,D)[0]-62)//2))
    sc=localgen.screen(page,root=root)
    U=[[x*W//D for x in row] for row in adj]
    r=[sum(row)//(48*a) for row in U]
    assert all(48*a*r[j]==sum(row) for j,row in enumerate(U))
    assert 48*a*(sum(r)+48*a)==W
    assert 1000*W<=28076*U[q][q] and (28076**2-8000**2)*D<=1000000*GOAL
    lo=1000000*GOAL//(28076*D)
    fuel=((29000-lo)*2268-972001)//288000
    assert lo>=26105 and 0<=fuel<=19,(i,lo,fuel)
    target=GOAL*W**2
    kept=set()
    cnt=vv=0
    for y,h in vec(n,fuel):
        vv+=1
        Ky=[gen.dot(row,y) for row in K]
        beta=6*a-24*gen.dot(t,y)
        start=28*W-3072*b*gen.dot(y,Ky)
        for P,Q in profiles(h):
            cnt+=1
            alpha=beta-a*P
            E=start+64*alpha**2-stride*Q
            if not lo*W<1000*E<=28076*W: continue
            if not localgen.allow(sc,D*E//W):continue
            if any(U[j][j]*E+(768*b*Ky[k]+384*alpha*t[k])**2>W**2
                    for k,j in enumerate(ix)): continue
            kept.add((E,alpha,tuple(y)))
    peak=max((x[0]for x in kept),default=0)
    lo=GOAL*1000*W//(D*peak)
    fuel=min(((29000-lo)*2268-972001)//288000,11 if lo>=26941 else 19)
    assert lo*W<=1000*peak and lo*peak*D<=1000*GOAL*W
    first_vv,first_cnt=vv,cnt
    vv=cnt=0
    for y,h in vec(n,fuel):
        vv+=1
        cnt+=len(list(profiles(h)))
    tops=sorted((x for x in kept if D*x[0]**2>target),reverse=True)
    pairs=0
    for E,x,X in kept:
        for F,y,Y in tops:
            if F<E or D*E*F<=target:continue
            pairs+=1
            cross=64*x*y-3072*b*gen.dot(X,[gen.dot(row,Y) for row in K])
            base=(cross+8*W)%stride-8*W
            for k in range(193):
                N=D*(E*F-(base+stride*k)**2)
                if N>target and N%(W*W)==0:
                    z=N//(W*W)
                    t0=1280000000000000000000
                    for _ in range(5): t0=(t0+z//t0)//2
                    assert t0**2<z<(t0+1)**2
    print(i,'first',first_vv,first_cnt,'lo',lo,'fuel',fuel,'extras',vv,'trials',cnt,'views',len(kept),
          'tops',len(tops),'ordered pairs',pairs,flush=True)
    ps=struct(D,V,Z,arr(struct(*v)for v in lines),'[]')
    ts=arr(struct(E,alpha,list(y))for E,alpha,y in tops)
    s='''import Global29.SchurKernel
import Cover.Fit27

/- Generated by Global29/schurgen.py. -/
namespace Global29.Schur
open Upper29.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000

'''
    s+=f'''def plan{i} : Plan :=
  ⟨{struct(sparse(raw))},
   {ps},
   {localgen.render(sc)}, {m}, {n}, {q}, {a}, {b},
   {t}, {sparse(K)}, {r},
   {U},
   {lo}, {fuel}, {peak}, {ts}⟩

theorem legal{i} : plan{i}.legal (fit27.get {i}) = true := by decide +kernel

theorem done{i} : plan{i}.done = true := by decide +kernel

end Global29.Schur
'''
    if i in (41,43,48,51,92,93):
        s=s.replace('import Global29.SchurKernel','import Global29.SchurTree')
        s=s.replace(f'theorem done{i} : plan{i}.done = true := by decide +kernel',tree(i,n,fuel))
    (HERE/f'Schur{i}.lean').write_text(s)

if __name__=='__main__':
    for i in CASES:emit(i)

def cases():
    parts=['import Global29.Schur']+[f'import Global29.Schur{i}'for i in CASES]+[
        '', '/- Generated by Global29/schurgen.py. -/', 'namespace Global29.Schur',
        'open Exact Upper29 Upper29.Cover', '',
        'variable {G : Sq 29} {R : Set29} {w : Fin 27 → I} {d : ℕ}', '']
    for i in CASES:
        parts += [f'theorem reject{i} (c : Candidate G d) (mx : Maximum G R)',
            f'    (place : Presented G R (fit27.get {i}) w) (high : goal < G.det) : False :=',
            f'  reject legal{i} done{i} c mx place high', '',f'#check reject{i}',f'#print axioms reject{i}','']
    parts+=['end Global29.Schur','']
    (HERE/'SchurCases.lean').write_text('\n'.join(parts))

if __name__=='__main__':
    cases()
