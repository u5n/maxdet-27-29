"""Balanced bundle lookup for short-vector certificates."""
from pathlib import Path
import argparse,re
from prefix import HERE
from deck import save

def run(dest):
    rows=[]
    for file in sorted((dest/'Odd/Data').glob('L*.lean')):
        text=file.read_text()
        for w,body in re.findall(r'noncomputable def (w[0-9_]+).*?:= \[(.*?)\]',text,re.DOTALL):
            n=body.count('⟨')
            rows.append((w,n))
    assert len(rows)==680 and sum(n for w,n in rows)==21730
    assert all(n==32 for w,n in rows[:-1])and rows[-1][1]==2
    lines=['import Cover.Odd.Collection','','namespace Upper29.Cover.Ends.Fast',
           'open OddLift','set_option maxRecDepth 4000','set_option maxHeartbeats 10000000','',
           'inductive Pages where','  | last (b : Bundle)','  | fork (left right : Pages)','',
           'def Pages.get : Pages → Nat → Bundle',
           '  | .last b, _ => b',
           '  | .fork x y, k => if k%2 = 0 then x.get (k/2) else y.get (k/2)','']
    def tree(parts):
        if len(parts)==1:
            w,n=parts[0]
            return f'(.last ⟨{w},{n},{w}_ok,rfl⟩)'
        return '(.fork '+tree(parts[::2])+'\n    '+tree(parts[1::2])+')'
    lines+=['noncomputable def odds : Pages :=','  '+tree(rows),'','end Upper29.Cover.Ends.Fast','']
    save(dest/'Odds.lean',lines)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dest',type=Path,default=HERE)
    a=p.parse_args();run(a.dest)
