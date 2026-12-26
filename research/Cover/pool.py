"""Encode and crosscheck the 836 unlabelled records separately."""
import sys,argparse
from pathlib import Path
from prefix import HERE,emit
from bridge import divide
from deck import save
sys.path.insert(0,str(HERE/'Odd'))
import verify

def render(g):
    cols=[[(i,t)for i,v in enumerate(row)if(t:=(v-28*(i==j)-1)//4)]for j,row in enumerate(g)]
    return emit.raw(cols)

def run(dest,chunk):
    (dest/'Free').mkdir(exist_ok=True)
    records=[(i,render(g))for mode,i,k,g,j in verify.records()if mode!='odd']
    assert len(records)==836
    groups=[]
    lines=['import Upper29.Kernel','','namespace Upper29.Cover.Ends','set_option maxRecDepth 2500','']
    for k in range(0,len(records),chunk):
        number=f'{k//chunk:03}'
        name='free'+number
        lines+=[f'def {name} : List Raw := [',',\n'.join('  '+g for i,g in records[k:k+chunk])+']','']
        proof=['import Cover.FreeTheory','import Cover.Pool','','namespace Upper29.Cover.Ends',
               'set_option maxRecDepth 24000','set_option maxHeartbeats 100000000','',
               f'theorem {name}_clear : Cleared {name} :=',
               f'  verified_clear {k} (by decide +kernel)','','end Upper29.Cover.Ends','']
        save(dest/'Free'/f'P{number}.lean',proof)
        groups.append((k,number,name))
    expr=divide(groups,lambda t:t[2],lambda k,x,y:f'({x} ++ {y})')
    lines+=['def pool : List Raw :=','  '+expr,'','end Upper29.Cover.Ends','']
    save(dest/'Pool.lean',lines)
    final=[f'import Cover.Free.P{t[1]}'for t in groups]
    expr=divide(groups,lambda t:t[2]+'_clear',lambda k,x,y:f'(Cleared.merge {x} {y})')
    final+=['','namespace Upper29.Cover.Ends','','theorem pool_cleared : Cleared pool :=',
            '  '+expr,'','end Upper29.Cover.Ends','']
    save(dest/'PoolCheck.lean',final)
    print('items',len(records),'groups',len(groups))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--chunk',type=int,default=24)
    a=p.parse_args();run(a.dest,a.chunk)
