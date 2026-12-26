"""Audit the terminal square files against the upstream 27-order archive.

Checks every lower triangle, its exact determinant and all fifteen local
marks using plain Python. Uses colour refinement only as a speed-up. A
match always requires a permutation matching every matrix entry.
"""
from pathlib import Path
from collections import defaultdict,Counter
from math import isqrt
import argparse,gzip,hashlib
from local_words import PRIMES,diagonalize,mark,parse
ROOT=Path(__file__).resolve().parents[3]
N=27
DOM=range(N)
R=198087192576

def rows(path):
    op=gzip.open if path.suffix=='.gz' else open
    with op(path,'rt') as f:
        for l in f:
            assert l.strip()
            G,D=parse(l)
            assert D>=R*R and isqrt(D)**2==D
            assert all(x in (-1,3,-5,7,27) for row in G for x in row)
            t=[G[i][j] for i in DOM for j in range(i)]
            assert 27 not in t and sum(x in (-5,7) for x in t) <=1
            yield l.strip(),G,D

def refine(g):
    a=tuple(0 for _ in DOM)
    for _ in DOM:
        b=[(a[i],tuple(sorted(zip(g[i],a))))for i in DOM]
        order={x:i for i,x in enumerate(sorted(set(b)))}
        t=tuple(order[x] for x in b)
        if t==a:return t,tuple(sorted(b))
        a=t
    return a,tuple(sorted(b))

def perm(g,h,c,d):
    if g==h:return tuple(DOM)
    if Counter(c)!=Counter(d):return None
    p=[-1]*N;used=set()
    def back(todo):
        if not todo:
            assert sorted(p)==list(DOM) and all(g[i][j]==h[p[i]][p[j]] for i in DOM for j in DOM)
            return tuple(p)
        def ok(i):
            return [k for k in DOM if k not in used and c[i]==d[k] and
                    all(g[i][j]==h[k][p[j]] for j in DOM if p[j]!=-1)]
        _,i,targets=min((len(v:=ok(i)),i,v)for i in todo)
        seen=set()
        for k in targets:
            # Equal shifted rows are interchangeable under transpose.
            word=tuple(3 if k==l else h[k][l] for l in DOM)
            if word in seen:continue
            seen.add(word)
            used.add(k);p[i]=k
            val=back([j for j in todo if j!=i])
            if val is not None:return val
            used.remove(k);p[i]=-1
    return back(list(DOM))

def audit(g,D,full=False):
    # Fraction-free symmetric elimination. The current diagonal is D_i,
    # the determinant of the leading i-submatrix. The pivot D_i / D_(i-1)
    # has the same square class as D_i * D_(i-1).
    a=[row[:i+1] for i,row in enumerate(g)]
    den=1;p=[]
    for i in DOM:
        d=a[i][i]
        assert d>0
        p.append(den*d)
        for j in range(i+1,N):
            row=a[j]
            c=row[i]
            for k in range(i+1,j+1):
                row[k],rem=divmod(d*row[k]-c*a[k][i],den)
                assert not rem
        den=d
    assert den==D*4**26
    if full:
        _,other,det=diagonalize(g)
        assert det==den
        assert all(isqrt(x*y)**2==x*y for x,y in zip(other,p,strict=True))
    return tuple(q for q in PRIMES if sum(mark(q,x) for x in p)%4)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('file',nargs='?',type=Path)
    ap.add_argument('--raw',action='store_true')
    ap.add_argument('--full-pivots',action='store_true',help='also verify square classes by triangular congruence')
    ap.add_argument('--map',type=Path)
    ap.add_argument('--ready-log',type=Path,help='after archive checks, wait for the optional producer exit log')
    args=ap.parse_args()
    archive=ROOT/'order27.txt.gz'
    print('Archive',archive.name,'SHA256',digest(archive),flush=True)
    exact={};group=defaultdict(list)
    refs=[];owner=[];classes=set();bad=Counter()
    for j,(l,g,D) in enumerate(rows(archive)):
        assert l not in exact
        exact[l]=j;refs.append(g)
        assert not audit(g,D,args.full_pivots)
        c,key=refine(g);a=(D,key)
        targets=[k for k,d in group[a] if perm(g,refs[k],c,d)!=None]
        if not targets:group[a].append((j,c));classes.add(j)
        owner.append(min(targets,default=j))
    print('Archive rows',len(refs),'permutation classes',len(classes),flush=True)
    if not args.file:return
    if args.ready_log:
        import time
        until=time.monotonic()+300
        while True:
            lines=args.ready_log.read_text().splitlines()
            if 'exit=0'in lines:break
            if any(v.startswith('exit=')for v in lines) or time.monotonic()>until:
                raise RuntimeError('producer incomplete')
            time.sleep(1)
    print('Independent run',args.file.name,'SHA256',digest(args.file),flush=True)
    dest=set();found=set();items=[];labels=set()
    for i,(l,g,D) in enumerate(rows(args.file)):
        assert l not in labels;labels.add(l)
        failed=() if l in exact else audit(g,D,args.full_pivots)
        if failed:
            assert args.raw
            bad[failed[0]]+=1
            items.append(f'{i} veto {failed[0]}')
            continue
        if l in exact:
            j=exact[l];dest.add(j)
            assert refs[j]==g
            items.append(f'{i} exact {j}')
        else:
            c,key=refine(g)
            for j,d in group[D,key]:
                p=perm(g,refs[j],c,d)
                if p is not None:break
            else:raise AssertionError(('Unmatched survivor',i))
            items.append(f'{i} perm {j} '+' '.join(map(str,p)))
        found.add(owner[j])
    fails=sum(bad.values())
    print('Retained rows',len(labels),'locally excluded',fails,'first veto prime',dict(sorted(bad.items())))
    print('Exact rows',len(dest),'additional permuted rows',len(labels)-len(dest)-fails)
    print('Reached classes',len(found),'missed classes',len(classes-found))
    assert found==classes
    if args.map:
        with open(args.map,'x') as f:
            for t in items:print(t,file=f)
        print('Mapping SHA256',digest(args.map))
    print('OK')
if __name__=='__main__':main()
