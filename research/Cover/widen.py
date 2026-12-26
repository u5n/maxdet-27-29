"""Restore the few addresses extending beyond either 16-step progression.
This increases the set of exact relative-permutation tests. Each added
address gets an empty proposed list of square witnesses, so verification
fails if restoring it can produce an unaccounted-for square.
Run after spread.py, cluster.py and the terminal packet generators.
"""
import re,hashlib,argparse
from pathlib import Path
HERE=Path(__file__).resolve().parent
PLAN={6255:[[0,3]],6680:[[0,1],[0,1]],6687:[[0]],6730:[[0,1,2],[2],[1]],6855:[[0]]}
def update(path,text):
    if not path.exists()or path.read_text()!=text:path.write_text(text)
    print(path.relative_to(HERE),hashlib.sha256(text.encode()).hexdigest())
def work(i,spec,only):
    base=f'p{i}'
    tag=base+'wide'
    orig=f'Cover.Packets.J{i//48:03}'
    alt=f'Cover.Widen.Extra{i}'
    names=[f'b{n}'for n in range(len(spec))]
    pat=' :: '.join(names+['rest'])
    body=' :: '.join([f'({b}.1, {b}.2 ++ ['+', '.join(f'({x},[])'for x in xs)+'])'for b,xs in zip(names,spec)]+['rest'])
    text=f"""import {orig}
import Cover.Census

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

noncomputable def {tag} : Packet :=
  ⟨{base}.trim, match {base}.blocks with
    | {pat} => {body}
    | xs => xs⟩

theorem widen{i} {{s : Sheet}} {{n h m : Nat}} (ok : {base}.census s n h m = true) :
    {tag}.census s n h m = true := ok

end Upper29.Cover.Ends.Fast
"""
    path=HERE/'Widen'/f'Extra{i}.lean'
    path.parent.mkdir(exist_ok=True)
    update(path,text)
    if only:return
    for f in [HERE/'Tails'/f'T{i}.lean',*sorted((HERE/'Spread').glob(f'X{i}_*.lean'))]:
        src=re.sub(rf'\b{base}\b',tag,f.read_text())
        if 'import '+alt not in src:
            src='import '+alt+'\n'+src
        update(f,src)
    num=(i//96)//4
    path=HERE/'Reports'/f'B{num:03}.lean'
    src=path.read_text()
    assert f'ready{i}'in src
    update(path,src.replace(f'auth ready{i} ',f'auth (widen{i} ready{i}) '))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--only',type=int,nargs='+')
    p.add_argument('--headers',action='store_true')
    a=p.parse_args()
    for i,xs in PLAN.items():
        if not a.only or i in a.only:work(i,xs,a.headers)
