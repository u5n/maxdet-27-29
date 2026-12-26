#!/usr/bin/env python3
"""Combine existing transfer proofs in reverse, starting at dead ends.

The edge data only selects labels.  The kernel checks each inclusion,
transition and residual count.  A partial final layer is supported.
"""
from pathlib import Path
import sys,hashlib
from edges import parsed
from frame import flat
from pages import source,dest,step
from waves import combine

def make(path,data,parts,waves):
    assert 0<=parts<=19 and 0<=waves<=19 and parts+waves>0
    rows={10:[],11:[]}
    for line in data:
        r=int(line.split(' ',1)[0])
        if r in rows:
            g,e=parsed(line)
            rows[r].append((flat(g),[flat(q)for _,_,q in e]))
    assert len(rows[10])==431 and len(rows[11])==890
    assert set(q for _,out in rows[10]for q in out)==set(q for q,_ in rows[11])
    text='import Global27.Progress\nimport Global27.Levels11\n'
    text+=''.join(f'import Global27.Part12_{i:03}\n'for i in range(parts))
    text+=''.join(f'import Global27.Stop12_{i:03}\n'for i in range(waves))
    text+='''
/-! Backward propagation of already checked dead ends. -/
namespace Global27.Survivors
open Exact Matrix Packed Packed.Pages
open Upper29.Cover (Maximum)
set_option maxHeartbeats 500000000
set_option maxRecDepth 60000
variable {G X : Sq 27} {s : Set27} {k : ℕ}

'''
    dead=set()
    for r in (11,10):
        stop=890 if r==11 else 431
        nodes=[i for i,(_,out)in enumerate(rows[r][:stop])if all(x in dead for x in out)]
        if r==11:
            head=[i for i in nodes if i<parts*48]
            tail=[i for i in nodes if i>=parts*48]
            nodes=head+tail[:waves*48]
        dead={rows[r][i][0]for i in nodes}
        assert len(dead)==len(nodes)>0
        subset=[f'W{r:02}_{i:05}'for i in nodes]
        tree,n=combine(r,subset,f'Backward{r}')
        text+=tree
        text+=f'def Gone{r} := {source(n)}\n'
        text+=f'def Live{r} := prune Level{r} Gone{r}\n\n'
        if r==11:
            text+=f'''theorem stopped11 : Transfer 11 Gone11 [] := by
  have z : {dest(n)} = [] := by decide +kernel
  rw [← z]
  exact {step(n)}

theorem dead11 : Dead 11 Gone11 :=
  Dead.jump (by decide) stopped11 (Dead.empty 12)

theorem maximum (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k)
    (z : s.card=11) (m : Maximum G s) : Held G s 11 Live11 :=
  maximum_prune (by decide) frontier11 stopped11 c hk z m

'''
        else:
            text+=f'''theorem dead10 : Dead 10 Gone10 :=
  Dead.jump (by decide) {step(n)}
    (Dead.select dead11 (by decide +kernel))

'''
        text+=f'''theorem count{r} : Live{r}.length={len(rows[r])-len(nodes)} := by decide +kernel

theorem every{r} (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) :
    ∃ t, Active G t ∧ Reach G cut t ∧ t.card={r} ∧ Held G t {r} Live{r} :=
  every_prune (by decide) frontier{r} dead{r} c hk

theorem verify{r} (jobs : Solved {r} Live{r}) :
    Exact.Optimal 27 13293406466724593664 :=
  solved_optimal (by decide) frontier{r} (solve_prune dead{r} jobs)

theorem compute{r} (ok : Spacing.closeFrom {r} Live{r}=true) :
    Exact.Optimal 27 13293406466724593664 :=
  verify{r} (compute ok)

'''
        print('order',r,'discarded',len(dead),'left',len(rows[r])-len(dead))
    text+='''theorem rigidity (jobs : Solved 11 Live11)
    (s : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs) :
    X.det.natAbs=13293406466724593664 ∧
    (∃ e : Equiv.Perm I, gram X=Archive27.winner.submatrix e e) ∧
    (∃ e : Equiv.Perm I, gram Xᵀ=Archive27.winner.submatrix e e) :=
  solved_rigidity (by decide) frontier11 (solve_prune dead11 jobs) s n big

end Global27.Survivors
'''
    with path.open('x')as f:f.write(text)
    print(path.name,hashlib.sha256(text.encode()).hexdigest())

if __name__=='__main__':
    with open(sys.argv[1])as data:make(Path(sys.argv[2]),data,int(sys.argv[3]),int(sys.argv[4]))
