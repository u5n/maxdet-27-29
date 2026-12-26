"""External refinement of self-dual classes by symmetric representatives.

Each class contributes all ways to make it symmetric by reordering
columns, then the orbits under simultaneous permutations. Every count
in this script is separate from the Lean verifications.
"""
from collections import Counter
from hashlib import sha256
from time import monotonic
from pack import GROUP, POLARITIES, induced, inverse, extend, SOURCE, A
from enumerate_core import matrix, mapped
from labels import labels

S=range(10)
K=range(29)


def conjugate(t,u):
    v=inverse(u)
    return tuple(u[t[v[k]]] for k in S)


def analyse(p,r,m,aut):
    X=matrix(r,p,m)
    group=[]
    traces={}
    choices={}
    for t in GROUP:
        u=induced(t)
        if all(u[b] in p for b in p) and all(u[b] in r for b in r):
            a=tuple(p.index(u[b]) for b in p)
            b=tuple(r.index(u[c]) for c in r)
            if all(mapped(m[i],b)==m[a[i]] for i in A):
                alpha,beta=extend(a,t),extend(b,t)
                assert all(mapped(X[i],beta)==X[alpha[i]] for i in K)
                group.append(t)
        if t not in POLARITIES or any(u[b] not in r for b in p):
            continue
        b=tuple(r.index(u[tag]) for tag in p)
        if any((m[i]>>b[j] ^ m[j]>>b[i])&1 for i in A for j in range(i)):
            continue
        pi=extend(b,t)
        assert all(((X[i]>>pi[j])^(X[j]>>pi[i]))&1==0 for i in K for j in K)
        tr=sum(2*((X[i]>>pi[i])&1)-1 for i in K)
        assert tr==(-7 if t[4]>=7 else 1)
        traces[t]=tr
        choices[t]=tuple(mapped(row,inverse(pi)) for row in X)
    assert group and len(group)==aut and traces
    remaining=set(traces)
    by_trace=Counter()
    representatives=[]
    while remaining:
        t=min(remaining)
        orbit={conjugate(t,u) for u in group}
        assert t in orbit<=remaining
        assert all(traces[w]==traces[t] for w in orbit)
        by_trace[traces[t]]+=1
        representatives.append(choices[t])
        remaining-=orbit
    return Counter(traces.values()),by_trace,representatives

def main(report=None):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    start=monotonic()
    data=[labels(line.split()[1]) for line in (SOURCE/"labels.txt").read_text().splitlines()]
    totals,orbits,splits=Counter(),Counter(),Counter()
    rows=[]
    for line in (SOURCE/"classes.txt").read_text().splitlines():
        n,i,aut,dual,*m=map(int,line.split())
        if n!=dual:
            continue
        r=data[i]
        v=[sum(1<<j for j in A if r[j]>>b & 1) for b in S]
        p=[sum(((u&v[b]).bit_count()-(3 if b<4 else 2))<<b for b in S) for u in m]
        counts,hist,representatives=analyse(p,r,m,aut)
        if report is not None:
            report[n]=representatives
        totals.update(counts)
        orbits.update(hist)
        splits[(hist[1],hist[-7])]+=1
        rows.append(f"{n} {counts[1]} {counts[-7]} {hist[1]} {hist[-7]}\n")
    assert sorted(splits.items())==[((0,1),2),((1,0),262),((1,1),8),((2,0),64)]
    print("Self-dual H classes",len(rows))
    print("Column permutations by trace",sorted(totals.items()))
    print("Simultaneous permutation orbits by trace",sorted(orbits.items()))
    print("Per H class, count of +1 and -7 orbits",sorted(splits.items()))
    print("Table SHA256",sha256("".join(rows).encode("ascii")).hexdigest())
    print("Elapsed seconds",round(monotonic()-start,3))


if __name__=="__main__":
    main()
