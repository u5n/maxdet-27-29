"""Build the audit imports from the actual local dependency graph.
Update audit/targets.json with the declarations selected for the two
orders. The gate in check.py validates their types from Lean's output.
"""
from pathlib import Path
import json,sys,argparse,re
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
import check

def graph(path=None):
    if path:
        rows={}
        for t in path.read_text().splitlines():
            row=re.fullmatch(r'([0-9a-f]{64}) ([\w.]+) <-(.*)',t)
            if row:rows[row[2]]=tuple(row[3].split())
        assert len(rows)>=945
        return rows
    base=check.load_source('closure',check.SUPP/'Closure/check.py')
    return check.files(base)[1]

def additions(targets):
    names=[
      'Global27.fast_optimal','Global27.fast_rigidity','Global27.Width.bound','Global27.Width.two_bases',
      'Global27.Checkpoint.count','Global27.Checkpoint.every','Global27.Checkpoint.compute_optimal',
      'Global27.Checkpoint.compute_rigidity','Global27.Checkpoint.verify_optimal',
      'Global27.Envelope.Tail.upper','Global27.Envelope.density','Global27.Envelope.pair_bound',
      'Global27.Envelope.roots','Global27.Envelope.from_roots',
      'Global27.Envelope.Panel08.count','Global27.Envelope.Panel08.maximum',
      'Global27.Envelope.Panel08.verify','Global27.Envelope.Panel08.classify',
      'Global27.Envelope.Duo08.heads','Global27.Envelope.Duo08.pairs',
      'Global27.Envelope.Duo08.every','Global27.Envelope.Duo08.verify',
      'Global27.Envelope.Layout08.count','Global27.Envelope.Layout08.every',
      'Global27.Envelope.Layout08.verify','Global27.Envelope.Layout08.classify',
      'Global27.Envelope.both_eight',
      'Global27.Envelope.Panel07.count','Global27.Envelope.Panel07.maximum',
      'Global27.Envelope.Panel07.verify','Global27.Envelope.Panel07.classify',
      'Global27.Envelope.Rise.lift','Global27.Envelope.Rise.count','Global27.Envelope.Rise.first',
      'Global27.Envelope.Rise.pairs','Global27.Envelope.Rise.established',
      'Global27.Envelope.Rise.maximum','Global27.Envelope.Rise.both','Global27.Envelope.Rise.optimal',
      'Global27.Envelope.Rise.captures','Global27.Envelope.Rise.positions','Global27.Envelope.Rise.controls',
      'Global29.orient','Global29.Fits.strict','Global29.reduce26','Global29.Matching.no_rows',
      'Global29.Matching.reject44','Global29.Jacobi.alive','Global29.Schur.reject',
      'Global29.Column.exclude','Global29.Column.legal6680',
      'Global29.Schur.reject8','Global29.Schur.reject47','Global29.Short.alive',
      'Upper29.Cover.coverage26','Upper29.Cover.Sprint.flows','Upper29.Cover.Filter.retain27',
      'Upper29.Cover.Ends.passed','Upper29.Cover.Ends.to_core',
      'Upper29.Cover.OddLift.labels_length','Upper29.Cover.OddLift.labels_rejected',
      'Upper29.Cover.Ends.pool_cleared','Upper29.Cover.Ends.deck_length','Upper29.Cover.Ends.deck_weight',
      'Upper29.Cover.Ends.Fast.widen6255','Upper29.Cover.Ends.Fast.widen6680',
      'Upper29.Cover.Ends.Fast.pass6255','Upper29.Cover.Ends.Fast.pass6680',
      'Upper29.Cover.Ends.Fast.recovered6161','Upper29.Cover.Ends.Fast.recovered6654',
      'Upper29.Cover.Ends.Fast.recovered6694','Upper29.Cover.Ends.Fast.pass6161',
      'Upper29.Cover.Ends.Fast.pass6654','Upper29.Cover.Ends.Fast.pass6694',
      'Upper29.Cover.Ends.Fast.proved','Upper29.Cover.Ends.Fast.remaining',
      'Upper29.Cover.Ends.Fast.remaining_pairs','Upper29.Cover.Ends.Fast.residual_task',
      *targets.values()]
    return list(dict.fromkeys(names))

def run(a):
    targets=json.loads((HERE/'targets.json').read_text())
    items=additions(targets)
    p=graph(a.plan)
    roots=sorted(set(p).difference({v for row in p.values()for v in row}))
    extra=['Global27.Harvest','Global27.Exchange','Global27.Checkpoint','Global27.Layout08','Global27.Clustered','Global27.Span','Global29.Schur47',
           'Global29.Column','Global29.ColumnSet6680','Cover.Conclusion']
    for name in ('Main','Full'):
        src=(HERE/'first'/(name+'.lean')).read_text()
        before,after=src.split('import Lean\n',1)
        exist=set(check.MODULE_RE.findall(before))
        additions_lean=sorted(set(roots if name=='Full'else extra)-exist)
        lines=['import '+m for m in additions_lean]
        report=''.join(f'#check {n}\n#print axioms {n}\n'for n in items if f'#print axioms {n}\n'not in src)
        text=before+'\n'.join(lines)+'\nimport Lean\n'+after
        text=text.replace('open Lean Meta\n',report+'\nopen Lean Meta\n')
        text=text.replace('set_option maxHeartbeats 100000000 in','set_option maxHeartbeats 400000000 in')
        q=chr(96)*2
        needle='('+q+'Order29.optimal_if_empty,29,1188957517256767569920)'
        text=text.replace(needle+']',needle+',\n'+
          '     ('+q+targets['27']+',27,13293406466724593664),\n'+
          '     ('+q+targets['29']+',29,1188957517256767569920)]')
        assert all('('+q+v+',' in text for v in targets.values())
        (HERE/(name+'.lean')).write_text(text)
        print(name,len(additions_lean),'new direct imports',text.count('#print axioms '),'axiom reports')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--plan',type=Path,help='precomputed output of research/check.py --list')
    run(ap.parse_args())
