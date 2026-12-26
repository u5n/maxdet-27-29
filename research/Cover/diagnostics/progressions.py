"""Diagnose the finite 16-step progression budget in the external hints.

Find unmasked positions that require full permutation restoration even
when the unbounded square filter found no candidate. The Lean files
independently verify all masks and all restored positions.
"""
from pathlib import Path
import re,sys
folder=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(folder))
from widen import PLAN
T=1188957517256767569920**2
rows={}
for f in sorted(folder.glob('Sheets/*.lean')):
    for k,D in re.findall(r'def s(\d+) : Sheet :=\s+[^\n]*?⟨(\d{33,}),',f.read_text()):
        rows[int(k)]=int(D)
assert len(rows)==8075
omit={}
for f in [*folder.glob('Tails/*.lean'),*folder.glob('Spread/Root*.lean')]:
    for k,val in re.findall(r'def omit(\d+) : Nat := (0x[0-9a-f]+)',f.read_text()):
        omit[int(k)]=int(val,16)
assert len(omit)==1562
observed={}
seen=set()
for f in sorted(folder.glob('Packets/*.lean')):
    for h in f.read_text().split('noncomputable def p')[1:]:
        i=int(h.split()[0])
        assert i not in seen
        seen.add(i)
        D=rows[i]
        db=h.splitlines()[1:]
        k,head=db[0].split('⟩,[',1)
        n,tags,dets=[int(x,16)for x in k.split(',')[-3:]]
        if not n:continue
        e=dets%(1<<144)
        if 49*(e*e-T*D)<=4096*D*D:continue
        if 6761<=i<=6780:
            print(i,'star')
            continue
        vals=[dets>>(144*j)&((1<<144)-1)for j in range(n)]
        assert vals==sorted(vals,reverse=True)
        extras={}
        for a,row in enumerate([head,*db[1:]]):
            if a>=n or 49*(vals[a]*e-T*D)<=4096*D*D:break
            z=int(row.strip().split(',')[0][1:],16)
            q=z%2**80
            V=[((z>>(80+64*j))%(2**64))-2**63 for j in range(27)]
            assert sum(V)==(z>>1808)%2**72-2**71
            start=(z>>1880)%2**16
            slots={int(m)for m in re.findall(r'\((\d+),\[',row)}
            for b in range(start,n):
                N=49*(vals[a]*vals[b]-T*D)
                if N<=4096*D*D:break
                w=tags>>(108*b)
                dot=sum(u*(4*((w>>(4*(26-j)))%16)-27)for j,u in enumerate(V))
                x=(7*(q-dot)%(4*q))*(D//q)
                y=min(x,4*D-x)+64*D
                mask=omit.get(i,0)
                if N>y*y and not (((mask>>a)|(mask>>b))&1) and b not in slots:
                    extras.setdefault(a,[]).append(b)
        if extras:
            observed[i]=[extras.get(a,[])for a in range(max(extras)+1)]
            print(i,'extra slots',observed[i])
assert len(seen)==5849
assert observed==PLAN
print(len(seen),'registered core packets',sum(len(g)for plan in PLAN.values()for g in plan),'additional positions')
