"""Bundle kernel-tested short witnesses and index the independent leaves."""
from pathlib import Path
import argparse,re
ROOT=Path(__file__).resolve().parent
def tree(xs):
    if len(xs)==1:return xs[0]
    h=len(xs)//2
    return f'(Bundle.pair {tree(xs[:h])}\n    {tree(xs[h:])})'
def group(data,dest,k):
    layers=sorted((data/'Data').glob('L*.lean'))
    assert len(layers)==170
    (dest/'Bundles').mkdir(exist_ok=True)
    mods=[];allgroups=[]
    for off in range(0,len(layers),k):
        name=f'U{off//k:03}';defn='block'+name
        lines=['import Cover.Odd.Bundle']
        args=[]
        for src in layers[off:off+k]:
            lines.append(f'import Cover.Odd.Data.{src.stem}')
            text=src.read_text()
            for w,body in re.findall('noncomputable def (w[0-9_]+).*?:= \\[(.*?)\\]',text,re.DOTALL):
                args.append(f'⟨{w},{body.count("⟨")},{w}_ok,rfl⟩')
        assert args
        lines+=['','namespace Upper29.Cover.OddLift',
            'set_option maxRecDepth 4000','set_option maxHeartbeats 20000000','',
           f'noncomputable def {defn} : Bundle :=','  '+tree(args),'','end Upper29.Cover.OddLift','']
        mods.append('import Cover.Odd.Bundles.'+name)
        allgroups.append(defn)
        (dest/'Bundles'/f'{name}.lean').write_text('\n'.join(lines))
    mods+=['','namespace Upper29.Cover.OddLift',
            'set_option maxRecDepth 4000','set_option maxHeartbeats 20000000','',
            'noncomputable def collection : Bundle :=','  '+tree(allgroups),'',
            'theorem count : collection.rows.length = 21730 := by rw [collection.size];rfl',
            '','end Upper29.Cover.OddLift','']
    (dest/'Collection.lean').write_text('\n'.join(mods))
def gate(data,dest):
    entries=[line.split(',')for line in (data/'dispatch.csv').read_text().splitlines()[1:]]
    old=[int(x)for x,v in entries if v=='old']
    source=[int(line.split(',')[0])for line in (ROOT.parents[1]/'Archive29/selection.csv').read_text().splitlines()[1:]]
    assert source==sorted(set(source))and len(source)==1988
    source.extend([856494,865387,864752,866461,808841,858226])
    pos=[source.index(i)for i in old];assert len(pos)==120
    out=['import Cover.Gate','import Cover.Odd.Collection','import Cover.Odd.Modular','',
      'namespace Upper29.Cover.OddLift',
      'set_option maxRecDepth 15000','set_option maxHeartbeats 20000000','',
      f'def previous : List ℕ := {pos}','',
      'noncomputable def labels : List Tag := list collection.rows modular previous','',
      'theorem modular_size : modular.length = 694 := by decide +kernel','',
      'theorem labels_length : labels.length = 22566 := by',
      '  rw [labels,length,count,modular_size];rfl','',
      'theorem labels_rejected : Rejects labels := rejects_all collection.ok',
      '','end Upper29.Cover.OddLift','']
    (dest/'All.lean').write_text('\n'.join(out))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path,default=ROOT)
    p.add_argument('--dest',type=Path,default=ROOT)
    p.add_argument('--chunk',type=int,default=16)
    a=p.parse_args();a.dest.mkdir(exist_ok=True,parents=True)
    group(a.data,a.dest,a.chunk);gate(a.data,a.dest)
