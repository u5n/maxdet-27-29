"""Integer verification; run with Python 3.11+ and assertions enabled."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
from math import prod, isqrt, gcd
from itertools import product
import sys, hashlib
if not __debug__:
    raise RuntimeError("assertions required")
ROOT=Path(__file__).resolve().parent
R={11:320,15:25515,19:3411968,23:662671875,27:546*6**11,29:320*7**12}

def parts(n,m=100):
    if not n:
        yield ()
    for j in range(min(m,n),0,-1):
        for q in parts(n-j,j):
            yield (j,)+q

def block(n,p):
    h=(n-3)//4
    a=prod(h+j for j in p)
    return h**(sum(p)-len(p))*(4*a-sum(j*(a//(h+j)) for j in p))

def U(n,k):
    return max((block(n,p),p) for p in parts(k))

def bareiss(A,pd=False):
    B=[list(r) for r in A]
    n=len(B)
    d=sgn=1
    ds=[1]
    for k in range(n):
        if B[k][k]==0 and not pd:
            i=next((i for i in range(k+1,n) if B[i][k]),None)
            if i is None:return 0
            B[k],B[i]=B[i],B[k]
            sgn=-sgn
        v=B[k][k]
        if pd:assert v>0
        for i in range(k+1,n):
            for j in range(i if pd else k+1,n):
                x,t=divmod(v*B[i][j]-B[i][k]*B[k][j],d)
                assert not t
                B[i][j]=x
                if pd:B[j][i]=x
        ds.append(v)
        d=v
    return ds if pd else d*sgn

def factors(k):
    p=2
    while p*p<=k:
        if k%p==0:
            yield p
            while k%p==0:k//=p
        p=3 if p==2 else p+2
    if k>1:yield k

def symbol(x,y,p):
    i=j=0
    while x%p==0:i+=1;x//=p
    while y%p==0:j+=1;y//=p
    if p==2:
        return ((x-1)//2*((y-1)//2)+i*((y*y-1)//8)+j*((x*x-1)//8))%2
    return (i*j*((p-1)//2)+j*(pow(x,(p-1)//2,p)!=1)+i*(pow(y,(p-1)//2,p)!=1))%2

def hasse(ds,k):
    # determinant prefix vs next diagonal entry in its square class.
    return [p for p in sorted({2,*factors(k)}) if
        sum(symbol(d,d*e,p) for d,e in zip(ds,ds[1:]))%2]

def gram(A):
    return [[sum(a*b for a,b in zip(x,y)) for x in A] for y in A]

def classes(A):
    n=len(A)
    b=n-3 if n%4==3 else n-1
    cells=defaultdict(list)
    for i,row in enumerate(A):
        cells[tuple(x-b*(i==j) for j,x in enumerate(row))].append(i)
    return list(cells.values())

def read_rows(path,n):
    with open(path,encoding="ascii") as f:
        for line in f:
            d,*z=map(int,line.split())
            assert len(z)==n*(n-1)//2
            A=[[n if i==j else 0 for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(i):A[i][j]=A[j][i]=z[i*(i-1)//2+j]
            yield d,A

def matrix(lines,n):
    data=[next(lines).strip() for _ in range(n)]
    assert all(len(r)==n and not set(r)-set('+-') for r in data)
    return [[1 if c=='+' else -1 for c in r] for r in data]

def witnesses():
    ans={}
    with (ROOT/'witness.txt').open() as f:
        for n in [23,27,29]:
            assert int(next(f))==n
            a=matrix(f,n)
            assert abs(bareiss(a))==2**(n-1)*R[n]
            ds=bareiss(gram(a),True)
            assert ds[-1]==(2**(n-1)*R[n])**2
            if n==27:
                G=gram(a)
                assert all(G[i][j]==(27 if i==j else 3 if (i+1)//7==(j+1)//7 else -1)
                           for i in range(27) for j in range(27))
                import re
                text=(ROOT/'Solution.lean').read_text(encoding='utf8')
                codes=[sum((v<0)<<j for j,v in enumerate(r)) for r in a]
                assert codes==list(map(int,re.findall(r'\d+',text.split('List Nat :=')[1].split(']')[0])))
            print("witness",n,R[n],abs(bareiss(a)))
            ans[n]=a
        assert not f.read().strip()
    return ans

def numeric():
    for n in (11,15,19,23,27):
        u,p=U(n,n)
        loss=Q((u-R[n]**2)*n*n,u)
        assert loss>=Q(363,28)
        print("relaxation",n,u,p,isqrt(u),"scaled record loss",loss)
    a=U(27,25)[0]
    assert a==1036520917757853696000 and u==41939062234274385100800
    assert 250*(3*25*27-250)**24*27**2 < R[27]**2*4**26*3**25*24**24
    v=Q(16*R[27]**2,a)
    assert v==Q(75712,125)
    assert v+16*(5-(648-v)/36)>16*u/a
    for _ in range(3):v+=Q(20,107)*(v-Q(13589,25))
    assert v>16*u/a
    print("27 correction floor vs ceiling",v,Q(16*u,a))
    for n in (29,33):
        b=2*n-1
        assert isqrt(b)**2!=b
        print("Barba and fixed pair",n,isqrt(b*((n-1)//4)**(n-1)),
             isqrt((b*(n-1)**2-4*(3*n-4))*(n-1)**(n-3)//4**(n-1)))
    for rem,s,t in [(0,12,32),(2,8,12)]:
        assert all(x*x-s*x+t>=0 for x in range(rem,29,4))
        assert (784+28*t)//s==140
    assert 168*28**13==2**28*294*7**12
    assert 4*32**13//2**28==549755813888<R[29]

def paley():
    # F_3[z]/(z^3-z-1)
    f=list(product(range(3),repeat=3))
    def square(x):
        a,b,c=x
        return ((a*a+2*b*c)%3,(2*a*b+2*b*c+c*c)%3,(b*b+2*a*c+c*c)%3)
    sq={square(x) for x in f[1:]}
    assert len(sq)==13
    H=[[1]*28]+[[1]+[1 if tuple((i-j)%3 for i,j in zip(x,y)) in sq else -1 for x in f] for y in f]
    assert gram(H)==[[28*(i==j) for j in range(28)] for i in range(28)]
    return H

def emit(a):
    return '\n'.join(''.join('+' if v==1 else '-' for v in r) for r in a)

def seeds(w,path):
    import random
    rng=random.Random(20261222)
    H=paley()
    with open(path,'w',encoding='ascii',newline='\n') as f:
        def save(tag,a):
            assert bareiss(a)!=0
            print(tag,len(a),file=f)
            print(emit(a),file=f)
        for n in (27,29):
            save("record",w[n])
            save("random",w[n])
        for k in (1,2,3):
            m=29-k
            while True:
                a=[[H[i][j] if i<m and j<m else rng.choice([-1,1]) for j in range(29)] for i in range(29)]
                if bareiss(a):break
            save('H28-'+str(k),a)
        a=[[(-1)**((i&j).bit_count()) for i in range(3,32)] for j in range(3,32)]
        assert abs(bareiss(a))==4*32**13
        save('H32-minor',a)

def results(path):
    count=0
    with open(path) as f:
        for line in f:
            n,k=map(int,line.split())
            a=matrix(f,n)
            assert abs(bareiss(a))==k*2**(n-1)
            print("heuristic result",n,k)
            count+=1
            if k>R[n]:print(emit(a))
    assert count==8
def check_batch(args):
    n,cut,rows=args
    hist=Counter()
    for row in rows:
        d,*z=map(int,row.split())
        k=isqrt(d)
        assert k>cut and k*k==d and len(z)==n*(n-1)//2
        assert all((x-n)%4==0 and abs(x)<n for x in z)
        A=[[0]*n for _ in range(n)]
        p=0
        for i in range(n):
            A[i][i]=n
            for j in range(i):
                A[i][j]=A[j][i]=z[p]
                p+=1
        ds=bareiss(A,True)
        assert ds[-1]==d*4**(n-1)
        bad=hasse(ds,k)
        hist['bad' if bad else 'ok']+=1
    return hist

def whole(path,n,cut,jobs):
    from concurrent.futures import ProcessPoolExecutor
    from itertools import islice
    def work():
        with open(path,'rb') as f:
            while rows:=list(islice(f,384)):
                yield n,cut,rows
    h=Counter()
    with ProcessPoolExecutor(jobs) as pool:
        for j,r in enumerate(pool.map(check_batch,work())):
            h.update(r)
            if j%200==199:print("checked",n,sum(h.values()),flush=True)
    print("independent Bareiss and Hasse",n,dict(h),flush=True)
    return h
def small_cases(tmp,tree,cols,jobs):
    reference=tmp/"control23"
    run(tree,23,690000000,2,jobs,reference)
    form=list(read_rows(reference,23))
    assert len(form)==31 and len({d for d,_ in form})==23
    for d,a in form:
        ds=bareiss(a,True)
        assert ds[-1]==d*4**22 and isqrt(d)**2==d
        assert not hasse(ds,isqrt(d))
    print("control 23, local only, 31 representations at 23 roots",flush=True)
    for n in [11,15,19,23,27]:
        rho=1-Q(363,28*n*n)
        p=U(n,n)[0]*rho
        v=16*p/U(n,n-2)[0]
        w=Q(2*(n-2),3*n)
        assert 4*p>(n-3)*U(n,n-1)[0]
        assert p*4**(n-1)*(n-1)**(n-1)>3*n*(n*(n-3))**(n-1)
        assert min(16*rho,4*rho*(v/(n-5-w)-(n-1-w)))>Q(363,28)
        cut=isqrt(int(p))
        path=tmp/f"small{n}"
        run(tree,n,cut,0,jobs,path)
        ids=columns(cols,n,jobs,path,True)
        assert not ids["live"]
        for d,a in read_rows(path,n):assert bareiss(a,True)[-1]==d*4**(n-1)

def run(*args,**kw):
    import subprocess
    return subprocess.run(list(map(str,args)),check=True,**kw)

def compile_program(tmp,name):
    import os
    exe=tmp/(name+(".exe" if sys.platform=="win32" else ""))
    run(os.environ.get("CXX","g++"),"-std=c++20","-O3","-fopenmp","-march=native",
        ROOT/(name+".cpp"),"-o",exe,*([] if name in ("search","replay") else ["-lgmp"]))
    return exe

def columns(exe,n,jobs,path,dual):
    import subprocess
    log=path.with_suffix(".output")
    with log.open("wb") as f:
        run(exe,n,jobs,path,*(["dual"] if dual else []),stdout=f)
    counts=Counter()
    with log.open() as f, path.open("rb") as data:
        for j,(entry,row) in enumerate(zip(f,data,strict=True)):
            index,decision,cnt=entry.split()
            assert int(index)==j and int(cnt)>=0
            assert decision in {"norm","span","orth","moment","live"}
            counts[decision]+=1
            if decision=="live":
                d,*z=map(int,row.split())
                if n!=27 or d!=R[27]**2:raise RuntimeError(f"open terminal {n} {j} {d}")
                g=[[27 if i==l else z[max(i,l)*(max(i,l)-1)//2+min(i,l)]
                     for i in range(27)] for l in range(27)]
                c=classes(g)
                assert sorted(map(len,c))==[6,7,7,7]
                assert all(g[i][l]==(27 if i==l else 3 if x==y else -1)
                           for x in c for y in c for i in x for l in y)
    print("columns",n,"dual" if dual else "single",dict(counts),flush=True)
    return counts

def digest(path,lines=False):
    h=hashlib.sha256()
    with path.open("rb") as f:
        if lines:
            for row in f:h.update(row.rstrip(b'\r\n')+b'\n')
        else:
            for data in iter(lambda:f.read(1<<20),b''):h.update(data)
    return h.hexdigest()

def witness_figure():
    """Optional vector illustration for the paper. Requires ReportLab only."""
    from reportlab.pdfgen import canvas
    from reportlab.lib.colors import HexColor
    with (ROOT/'witness.txt').open() as f:
        matrices={}
        for n in (23,27,29):
            assert int(next(f))==n
            matrices[n]=matrix(f,n)
    p=canvas.Canvas('signs.pdf',pagesize=(490,255),invariant=1,pageCompression=1)
    p.setTitle('Sign matrices attaining the two lower bounds')
    p.setAuthor('Haozun Huang')
    for n,x in [(27,16),(29,262)]:
        a=matrices[n]
        assert abs(bareiss(a))==R[n]*2**(n-1)
        w=n*7.6
        y=224-w
        p.setFillColor(HexColor('#172c40'))
        p.setFont('Helvetica-Bold',9)
        p.drawString(x,244,'A    ORDER  27' if n==27 else 'B    ORDER  29')
        p.setStrokeColor(HexColor('#a8b6c0'))
        p.setLineWidth(0.35)
        p.rect(x,y,w,w)
        p.setFont('Helvetica',6.5)
        for i in range(n):
            if i==0 or (i+1)%5==0 or i==n-1:
                p.setFillColor(HexColor('#405568'))
                p.drawCentredString(x+7.6*(i+.5),228,str(i+1))
                p.drawRightString(x-3,224-7.6*(i+.5)-2.25,str(i+1))
            for j in range(n):
                if a[i][j]<0:
                    p.setFillColor(HexColor('#174762'))
                    p.rect(x+7.6*j+.46,224-7.6*(i+1)+.46,6.68,6.68,stroke=0,fill=1)
        if n==27:
            p.setLineWidth(0.7)
            p.setStrokeColor(HexColor('#bf6433'))
            for i in (6,13,20):
                p.line(x-2,224-7.6*i,x+w+2,224-7.6*i)
    p.showPage()
    p.save()


def main():
    import argparse,gzip,shutil,tempfile,subprocess
    parser=argparse.ArgumentParser()
    for k in ("leaves","full","search","small","lean","independent"):
        parser.add_argument("--"+k,action="store_true")
    parser.add_argument("--jobs",type=int,default=6)
    args=parser.parse_args()
    assert args.jobs>=1
    for line in (ROOT/"MANIFEST.sha256").read_text().splitlines():
        h,file=line.split("  ",1)
        assert digest(ROOT/file)==h,file
    print("manifest passed")
    numeric()
    w=witnesses()
    meta={
        "27":{"cut":198087192575,
              "sha256_lf":"3451291736f664de9b745348b6bf17a5077a7382edc8829c8e6a7d5efd5ced37",
              "hasse":{"ok":3868},"columns":{"span":2638,"norm":1228,"live":1,"orth":1}},
        "29":{"cut":4429211904320,
              "sha256_lf":"40a1122c8d5438117d6a44385dc0fe77f2d0437a87f75a383b30e1679e1d389e",
              "hasse":{"ok":1062989},"columns":{"moment":533436,"norm":529553}}}
    assert meta['27']['cut']==R[27]-1 and meta['29']['cut']==R[29]
    assert meta['27']['columns']['live']==1 and not meta['29']['columns'].get('live',0)
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        if args.lean:
            for pat in ["*.lean","lean-toolchain","lake*","comparator.json"]:
                for f in ROOT.glob(pat):
                    if f.is_file():shutil.copyfile(f,tmp/f.name)
            run("lake","--wfail","build",cwd=tmp)
            for name in ("Solution","Challenge","ImportCheck"):
                run("lake","env","leanchecker",name,cwd=tmp)
        if args.search:
            seeds(w,tmp/"start")
            run(compile_program(tmp,"search"),tmp/"start",tmp/"best",512,args.jobs)
            results(tmp/"best")
        if args.small or args.full or args.leaves:
            cols=compile_program(tmp,"columns")
        if args.small or args.full:
            ctl=compile_program(tmp,"control")
            run(ctl,ROOT/'witness.txt',tmp/'positive')
            data=run(cols,29,args.jobs,tmp/'positive','dual',stdout=subprocess.PIPE).stdout
            assert [x.split()[1] for x in data.splitlines()]==[b'live',b'live']
            print("two positive order-29 controls recovered")
            tree=compile_program(tmp,"tree")
            small_cases(tmp,tree,cols,args.jobs)
        if args.independent:
            replay=compile_program(tmp,"replay")
            if args.small or args.full:
                controls=run(replay,29,args.jobs,tmp/'positive','controls',stdout=subprocess.PIPE).stdout
                assert controls.splitlines()[-1]==b"2 / 2 empty 0 missing 0 live 2"
        for n in (27,29):
            spec=meta[str(n)]
            path=tmp/f"order{n}.txt"
            if args.full:
                if n==27:run(tree,n,spec['cut'],2,args.jobs,path)
                else:run(compile_program(tmp,"order29"),spec['cut'],args.jobs,path)
            elif args.leaves or args.independent:
                with gzip.open(ROOT/f"order{n}.txt.gz","rb") as src,path.open("wb") as dst:
                    shutil.copyfileobj(src,dst)
            else:continue
            assert digest(path,True)==spec["sha256_lf"]
            if args.independent:
                data=run(replay,n,args.jobs,path,stdout=subprocess.PIPE).stdout.decode("ascii").splitlines()
                assert [s for s in data if s.startswith("survivor ")]==(
                    ["survivor 2761 198087192576"] if n==27 else [])
                assert data[-1]==("3868 / 3868 empty 1228 missing 2639 live 1" if n==27 else
                                  "1062989 / 1062989 empty 529553 missing 533436 live 0")
                print("separate column implementation",n,data[-1],flush=True)
                if not (args.leaves or args.full):continue
            assert whole(path,n,spec["cut"],args.jobs)==Counter(spec["hasse"])
            assert columns(cols,n,args.jobs,path,n==29)==Counter(spec["columns"])
            if n==27:
                strict=tmp/'strict27.txt'
                with path.open('rb') as f,strict.open('wb') as dst:
                    for row in f:
                        if int(row.split(None,1)[0])>R[27]**2:dst.write(row)
                assert columns(cols,27,args.jobs,strict,True)==Counter(norm=1192,moment=2287)
    print("PASS",args,flush=True)
if __name__=="__main__":main()
