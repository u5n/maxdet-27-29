"""Lean 4 validation of the Hadamard supplement. See RESULT.md."""
import argparse
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile
root=Path(__file__).resolve().parent
base=root.parent/"MaxDetLean"
env=dict(os.environ)
env["PYTHONUTF8"]="1"
if env.get("LEAN_PATH"):
    env["LEAN_PATH"]=os.pathsep.join(str(Path(x).resolve()) for x in env["LEAN_PATH"].split(os.pathsep) if x)
orig="Basics Pair Checks Search Partition Layer27 Layer29 Residual Replay".split()
parts="""Bareiss Transport Rows Trees Split Border Layout Sharper Panel
Scale Meet Support Pairs Quadratic Certificate Congruence Orbits Wide29 Wide27 Batches Final Vanishing""".split()
modules=["Exact."+x for x in orig]+["Exact"]+["Closure."+x for x in parts]

def source(module):
    path=Path(*module.split(".")).with_suffix(".lean")
    return (root.parent if module.startswith("Closure.") else base)/path

def run(args,cwd=root.parent):
    p=sp.run(list(map(str,args)),cwd=cwd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT)
    log=p.stdout.decode("utf8",errors="replace").strip()
    if p.returncode:
        print(log[:2000],flush=True)
        raise RuntimeError(f"{args} returned {p.returncode}")
    return log

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def sources():
    if (root/"MANIFEST.sha256").exists():
        for s in (root/"MANIFEST.sha256").read_text("utf8").splitlines():
            h,name=s.split("  ",1)
            if digest(root/name)!=h:raise RuntimeError("different file "+name)
    for s in (base/"MANIFEST.sha256").read_text("utf8").splitlines():
        h,name=s.split("  ",1)
        if name.endswith((".lean",".toml","json","lean-toolchain")) and digest(base/name)!=h:
            raise RuntimeError("different base file "+name)
    for m in modules:
        s=source(m).read_text("utf8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)\b",s):
            raise RuntimeError("source check "+m)
    print("Source scan passed for",len(modules),"Lean modules",flush=True)

def build(dest,mods):
    dest.mkdir(exist_ok=True,parents=True)
    env["LEAN_PATH"]=str(dest)+os.pathsep+env.get("LEAN_PATH","")
    for m in mods:
        out=dest/Path(*m.split(".")).with_suffix(".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        src=source(m)
        where=base if m.split(".")[0]=="Exact" else root.parent
        print("build",m,flush=True)
        threads="-j1" if m=="Closure.Vanishing" else "-j4"
        log=run(["lean",threads,"-DwarningAsError=true","-o",out,src.relative_to(where)],where)
        if log:print(log,flush=True)

def replay(mods,jobs):
    src=Path(run(["lean","--print-prefix"]))/"src/lean/LeanChecker.lean"
    checker=src.read_text("utf8").split("unsafe def replayFromFresh")[0]
    if "env.toKernelEnv.replay newConstants" not in checker:
        raise RuntimeError("unexpected LeanChecker version")
    # Load the unmodified replayFromImports routine from the pinned toolchain.
    # Use a fresh process per module for Windows compatibility.
    main="""
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for arg in args do
    replayFromImports arg.toName
    IO.println s!"passed {arg}"
"""
    def check(m):
        with tempfile.TemporaryDirectory() as wd:
            f=Path(wd)/"Verify.lean"
            f.write_text(checker+main,encoding="utf8")
            msg=run(["lean","-j1","--run",f,m])
            if msg!="passed "+m:raise RuntimeError(m+": "+msg[:1024])
            print(msg,flush=True)
    heavy=["Closure.Wide27","Exact.Layer27","Exact.Layer29","Closure.Wide29"]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(check,sorted(mods,key=lambda x:heavy.index(x) if x in heavy else 100)))
    print("Kernel replay passed",len(mods),flush=True)

def bareiss(g):
    """Exact integer determinant, positive principal pivots required here."""
    a=[row[:] for row in g]
    previous=1
    for i in range(len(a)-1):
        pivot=a[i][i]
        if pivot<=0:raise ValueError("non-positive pivot")
        for j in range(i+1,len(a)):
            for l in range(i+1,len(a)):
                a[j][l],rem=divmod(pivot*a[j][l]-a[j][i]*a[i][l],previous)
                if rem:raise ValueError("inexact division")
        previous=pivot
    return a[-1][-1]

def ordering_count(n,k,fields):
    """External cost diagnosis only. Count class words attaining the maximum
    one-point deletion at every step, then divide by class automorphisms."""
    from functools import lru_cache
    from math import prod
    vals=iter(map(int,fields.split()))
    g=[[n]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            g[i][j]=g[j][i]=next(vals)
    if next(vals,None) is not None:raise ValueError("extra entry")
    groups=[]
    for i in range(n):
        for row in groups:
            j=row[0]
            if all(g[i][x]==g[j][x] for x in range(n) if x!=i and x!=j):
                row.append(i)
                break
        else:
            groups.append([i])
    sizes=tuple(map(len,groups))
    # Each class contributes a scalar part on its zero-sum subspace.
    diag=[n-g[c[0]][c[1]] if len(c)>1 else 0 for c in groups]
    mat=[[g[a[0]][b[0]]-(diag[i] if i==j else 0)
          for j,b in enumerate(groups)] for i,a in enumerate(groups)]
    for i,a in enumerate(groups):
        for j,b in enumerate(groups):
            if any(g[x][y]!=mat[i][j]+(diag[i] if x==y else 0) for x in a for y in b):
                raise ValueError("partition mismatch")
    @lru_cache(None)
    def volume(s):
        support=[i for i,m in enumerate(s) if m]
        if not support:return 1
        z=prod(diag[i]**(s[i]-1) for i in support)
        rows=[[(diag[i] if i==j else 0)+mat[i][j]*s[j] for j in support] for i in support]
        return z*bareiss(rows)
    @lru_cache(None)
    def words(s):
        if not any(s):return 1
        children=[s[:i]+(v-1,)+s[i+1:] for i,v in enumerate(s) if v]
        high=max(map(volume,children))
        return sum(words(t) for t in children if volume(t)==high)
    profiles=[(v,tuple(sorted(zip(sizes,mat[i])))) for i,v in enumerate(sizes)]
    def aut(prefix):
        i=len(prefix)
        if i==len(sizes):return 1
        return sum(aut(prefix+(j,)) for j in range(len(sizes)) if j not in prefix
                   and profiles[i]==profiles[j] and mat[i][i]==mat[j][j]
                   and all(mat[i][a]==mat[j][b] for a,b in enumerate(prefix)))
    if bareiss(g)!=(2**(n-1)*k)**2 or volume(sizes)!=bareiss(g):
        raise ValueError("incorrect determinant")
    numerator=words(sizes)
    denominator=aut(())
    result,rem=divmod(numerator,denominator)
    if rem:raise ValueError("invalid orbit count")
    return numerator,denominator,result

def inputs():
    """Bind the eight explicit arrays to the separately archived data."""
    import ast,gzip,math,zipfile
    digests={name:h for h,name in (s.split("  ",1) for s in
             (base/"MANIFEST.sha256").read_text("utf8").splitlines())}
    if digest(base/"evidence.zip")!=digests["evidence.zip"]:
        raise RuntimeError("different base evidence.zip")
    with zipfile.ZipFile(base/"evidence.zip") as z:
        for n,threshold,record in [(27,201674852352,198087192576),(29,4844450520350,4429211904320)]:
            text=(root/f"Wide{n}.lean").read_text("utf8")
            pattern=rf"def w{n}i(\d+) : Duo where\s+t := \{{\s+raw := (\[.*?\])\s+L :="
            tables={int(i):ast.literal_eval(s) for i,s in re.findall(pattern,text,re.S)}
            previous=(base/f"Exact/Layer{n}.lean").read_text("utf8")
            used=set(map(int,re.findall(r"⟨(\d+), \d+, 0x",previous)))
            if len(used)!=(619 if n==27 else 512) or (used & set(tables)):
                raise RuntimeError("overlap or unexpected number of previous certificates")
            count=above=0
            top={}
            with z.open(f"reference/order{n}.txt.gz") as data,gzip.GzipFile(fileobj=data) as f:
                for i,line in enumerate(f):
                    first,fields=line.split(b" ",1)
                    value=int(first)
                    k=math.isqrt(value)
                    if k*k!=value:raise RuntimeError((i,k))
                    count+=1
                    if k>record:above+=1
                    if i=={27:573,29:15000}[n]:
                        c,a,b=ordering_count(n,k,fields)
                        print("Greedy ordering sample",n,"index",i,"k",k,"words",c,
                              "class automorphisms",a,"different arrays",b,flush=True)
                    if k<threshold:continue
                    g=tables[i]
                    if len(g)!=n or any(len(row)!=n for row in g):raise ValueError("bad dimension")
                    if any(g[a][a]!=n for a in range(n)):raise ValueError("bad diagonal")
                    if any(g[a][b]!=g[b][a] for a in range(n) for b in range(a)):raise ValueError("bad symmetry")
                    if [g[a][b] for a in range(n) for b in range(a)]!=list(map(int,fields.split())):
                        raise ValueError("different record")
                    if bareiss(g)!=(2**(n-1)*k)**2:raise ValueError("bad determinant")
                    top[i]=k
            if set(top)!=set(tables) or len(top)!=(2 if n==27 else 6):
                raise RuntimeError("incomplete sample")
            print("Archive",n,"rows",count,"above",above,"old verified",len(used),
                  "additional",len(top),"distinct k",len(set(top.values())),flush=True)
            print("Exact Bareiss and raw matrix agreement",sorted(top.items()),flush=True)

def check_examples(log, layers=False):
    """Regression comparisons only. They never produce Lean theorems."""
    rows=[s for s in log.splitlines() if s.startswith("order=")]
    if layers:
        keep=[s for s in rows if " count=" in s or s.startswith(("order=27 ","order=29 "))]
        want=[f"order={n} count=1 result=false" for n in (3,5,7)]
        want.append("order=9 count=0 result=true")
        for n,counts in [(27,[(1,1),(3,3),(5,4),(15,10)]),(29,[(1,1),(2,2),(4,3),(11,6)])]:
            want.extend(f"order={n} level={i} before={a} after={b}"
                        for i,(a,b) in enumerate(counts,1))
    else:
        keep=rows
        want=[f"order={n} cut={r} count={c} rejectedAll={str(c==0).lower()}"
              for n,r,c in [(3,0,1),(3,1,0),(5,2,1),(5,3,0),(7,9,0),(9,56,0)]]
        want.extend(f"order={n} witnessPassed=true columns={c}" for n,c in [(27,49),(29,25)])
        want.extend(f"order={n} batch={c} rejectedAll=true" for n,c in [(27,2),(29,6)])
    if keep!=want:
        raise RuntimeError(f"unexpected comparison rows {keep!r}")
    return log

def proof_status(require_optimal):
    """Read the types themselves. A conditional theorem can have clean axioms."""
    with tempfile.TemporaryDirectory() as wd:
        f=Path(wd)/"Status.lean"
        f.write_text("""import Lean
import Closure.Vanishing
open Lean Meta
run_meta do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let bounds : List (Name × Nat × Nat × Nat) := [
    (``Exact.Flat.global27, 27, 13293406466724593664, 16945019271937785856),
    (``Exact.Flat.global29, 29, 1188957517256767569920, 1354695540889427640320)]
  for (name,n,d,u) in bounds do
    let decl ← getConstInfo name
    let target := mkApp2 (mkConst ``And)
      (mkApp2 (mkConst ``Exact.Attained) (mkNatLit n) (mkNatLit d))
      (mkApp2 (mkConst ``Exact.Upper) (mkNatLit n) (mkNatLit u))
    let same ← isDefEq decl.type target
    let deps ← Lean.collectAxioms name
    let clean := deps.all fun x => allowed.contains x
    IO.println s!"{name} boundsType={same} standardAxioms={clean}"
  let checks : List (Name × Nat × Nat) := [
    (``Exact.Light.reduce27, 27, 13293406466724593664),
    (``Exact.Light.reduce29, 29, 1188957517256767569920),
    (``Exact.Quotient.if_checked27, 27, 13293406466724593664),
    (``Exact.Quotient.if_checked29, 29, 1188957517256767569920)]
  for (name,n,d) in checks do
    let decl ← getConstInfo name
    let target := mkApp2 (mkConst ``Exact.Optimal) (mkNatLit n) (mkNatLit d)
    let same ← isDefEq decl.type target
    let deps ← Lean.collectAxioms name
    let clean := deps.all fun x => allowed.contains x
    IO.println s!"{name} optimalType={same} standardAxioms={clean}"
""",encoding="utf8")
        log=run(["lean","-j1","-DwarningAsError=true",f])
    print(log,flush=True)
    rows=log.splitlines()
    if len(rows)!=6 or not all(s.endswith(" standardAxioms=true") for s in rows):
        raise RuntimeError("unexpected theorem dependencies or status output")
    for n in (27,29):
        if f"Exact.Flat.global{n} boundsType=true standardAxioms=true" not in rows:
            raise RuntimeError(f"unverified interval for {n}")
    missing=[n for n in (27,29) if not any(
        s.endswith(f"{n} optimalType=true standardAxioms=true") for s in rows)]
    if require_optimal and missing:
        raise SystemExit("No unconditional Optimal theorem at the checked entry points for "+
                         ", ".join(map(str,missing)))

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--dest",type=Path,default=root.parent/".local/closure/rebuild")
    p.add_argument("--existing",action="store_true",help="use previously built modules in LEAN_PATH")
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--only",nargs="+",choices=modules)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--status",action="store_true",help="audit theorem types and dependencies")
    p.add_argument("--require-optimal",action="store_true",help="fail unless both target theorems are closed")
    p.add_argument("--controls",action="store_true")
    p.add_argument("--layers",action="store_true",help="measure representative merging on small orders and through depth four")
    p.add_argument("--inputs",action="store_true")
    p.add_argument("--decide-order",type=int,choices=(27,29),help="attempt the unresolved equality in the kernel")
    p.add_argument("--pair",type=int,nargs=2,metavar=("I","J"),
                   help="with --decide-order: check this pair of Light.jobs branches")
    p.add_argument("--remaining",action="store_true",help="use the final reduced domain with --decide-order")
    p.add_argument("--quotient",action="store_true",help="try the separate layer-merged generator")
    p.add_argument("--heartbeats",type=int,default=5000000)
    p.add_argument("--memory",type=int,default=3400)
    o=p.parse_args()
    print(run(["lean","--version"]),flush=True)
    mods=o.only or modules
    if not o.only:sources()
    if o.inputs:inputs()
    if not o.existing:build(o.dest.resolve(),mods)
    if o.replay:replay(mods,o.jobs)
    if o.status or o.require_optimal or (o.replay and not o.only):proof_status(o.require_optimal)
    if o.controls:print(check_examples(run(["lean","--run",root/"Final.lean"])),flush=True)
    if o.layers:
        with tempfile.TemporaryDirectory() as wd:
            f=Path(wd)/"Measure.lean"
            f.write_text("import Closure.Vanishing\n#eval Exact.Quotient.benchmark\n",encoding="utf8")
            print(check_examples(run(["lean",f]),layers=True),flush=True)
    if (o.pair or o.remaining or o.quotient) and not o.decide_order:raise ValueError("missing --decide-order")
    if o.decide_order:
        n=o.decide_order
        if o.heartbeats<0 or o.memory<=0:raise ValueError("invalid resource budget")
        goal=f"Final.need{n}"
        done=[]
        if o.quotient:
            if o.pair or o.remaining:raise ValueError("the two catalogue definitions are distinct")
            goal=f"Exact.Quotient.list{n}"
        elif o.remaining:
            if n==27 and not o.pair:raise ValueError("give --pair I J with 0 <= I <= J < 3")
            if n==29 and o.pair:raise ValueError("order 29 has one remaining branch")
            if n==29:goal="(Light.jobs29 0)"
            else:
                i,j=o.pair
                if not 0<=i<=j<3:raise ValueError("bad branch indices")
                goal=f"(Light.rest27 {i} ++ Light.rest27 {j})"
        elif o.pair:
            i,j=o.pair
            if not 0<=i<=j<(4 if n==27 else 3):raise ValueError("bad branch indices")
            goal=f"(Light.jobs{n} {i} ++ Light.jobs{n} {j})"
            certified={27:{0:"stop27zero"},29:{1:"stop29one",2:"stop29two"}}[n]
            done=["Light."+certified[z] for z in sorted({i,j}) if z in certified]
        proof="rw [Direct.equivalent]"
        if done:
            # Empty branches already have kernel certificates. Use them before expansion.
            rules=", ".join(done)
            if len(done)==len(set(o.pair)):
                proof=f"simp only [{rules}]\n  rfl"
            else:
                rule="List.nil_append" if o.pair[0] in certified else "List.append_nil"
                proof=f"simp only [{rules}, {rule}]\n  rw [Direct.equivalent]\n  decide +kernel"
        else:
            proof+="\n  decide +kernel"
        with tempfile.TemporaryDirectory() as wd:
            attempt=Path(wd)/f"Decision{n}.lean"
            attempt.write_text(f"""import Closure.Vanishing
open Exact
set_option maxHeartbeats {o.heartbeats}
set_option maxRecDepth 18000
theorem decision{n} : Tree.testPairs {goal} = true := by
  {proof}
#print axioms decision{n}
""",encoding="utf8")
            print(run(["lean","-j1","-DwarningAsError=true",f"-M{o.memory}",attempt]),flush=True)

if __name__=="__main__":main()
