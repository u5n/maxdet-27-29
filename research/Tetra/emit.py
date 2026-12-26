"""Generate pure Lean arithmetic tests for 67 compressed input matrices."""
from pathlib import Path
from collections import Counter
from profiles import power,shells

HERE=Path(__file__).resolve().parent
FINAL=HERE/'Finite.lean'


def certs(data):
    M,T,P=[],[],[]
    for W,A in data:
        p,t=power(W,A)
        M.append([tuple(28*p[k][j][j]+p[k+1][j][j] for k in range(2))
                  for j in range(len(W))])
        T.append(t[1])
        P.append(set(key[:2] for key in shells(W,p)))
    D={(i,j):set(m)-P[i] for i,t in enumerate(T) for j,m in enumerate(M) if T[j]==t}
    retained={(i,j) for (i,j),s in D.items() if not s and not D[j,i]}
    assert retained=={(10,24),(21,24),(24,10),(24,21)}
    todo=set(D)-retained
    banned=[[]for _ in data]
    while todo:
        C=Counter((i,v) for i,j in todo for v in D[i,j])
        (i,v),count=min(C.items(),key=lambda t:(-t[1],t[0]))
        used={(x,y) for x,y in todo if x==i and v in D[x,y]}
        assert len(used)==count
        todo-=used
        todo-={(y,x) for x,y in used}
        banned[i].append(v)
    return T,M,banned


def vec(v):
    assert len(v)<=6
    return '⟨'+','.join(map(str,list(v)+[0]*(6-len(v))))+'⟩'


def render(data):
    T,M,banned=certs(data)
    s=(HERE/'Finite.lean.in').read_text(encoding='utf8')
    n=len(data)
    assert n==67
    for i,(w,a) in enumerate(data):
        rows=','.join(vec(v)for v in list(a)+[() for _ in range(6-len(a))])
        s+=f'def g{i} : Input := ⟨{i},{vec(w)},\n  {rows},\n  {banned[i]}⟩\n'
        s+=f'def s{i} : Summary := ⟨{i},{T[i]},{M[i]},{banned[i]}⟩\n'
        s+=f'theorem test{i} : checked g{i} = true := by decide +kernel\n\n'
    def names(prefix):
        return ',\n  '.join(','.join(prefix+str(j) for j in range(i,min(i+9,n)))
                               for i in range(0,n,9))
    s+='def inputs : List Input :=\n  ['+names('g')+']\n'
    s+='def table : List Summary :=\n  ['+names('s')+']\n\n'
    s+='''theorem all_checked : inputs.all checked = true := by
  simp only [inputs,List.all_cons,List.all_nil,Bool.and_self,
  '''+names('test')+''']

theorem alignment : inputs.map summarize = table := by decide +kernel

theorem pairs : (table.all fun g => table.all fun h =>
    possible g h == expected g.label h.label) = true := by decide +kernel

theorem finite_shell :
    inputs.length = 67 ∧ inputs.all checked = true ∧
      ((inputs.map summarize).all fun g => (inputs.map summarize).all fun h =>
      possible g h == expected g.label h.label) = true := by
  refine ⟨rfl,all_checked,?_⟩
  rw [alignment]
  exact pairs

#check finite_shell
#print axioms finite_shell
end Tetra
'''
    return s
