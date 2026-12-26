"""Disjoint dispatch of unresolved odd-lift labels at the strict cut.

The eight integer vectors in dual.json were found by linear programming
and are checked independently. There is no solver dependency here.
"""
import argparse,sys,json,math,collections,subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent
SRC=HERE.parents[1]
A=SRC/'Archive29'
sys.path[:0]=[str(A),str(SRC/'Global29')]
import prepare,extras,rankgen

def emit_packets(dest,spot,lines):
    p=[(int(i),w,v)for i,(w,v)in json.loads((HERE/'dual.json').read_text()).items()]
    vals=[extras.one(i,lines[i],list(w),v)for i,w,v in p]
    dispatch=['import Archive29.Extra','import Cover.Puncture','',
      'namespace Upper29.Cover.OddLift','open Archive29',
      'set_option maxHeartbeats 100000000','set_option maxRecDepth 16000','']
    dispatch+=['noncomputable def inequalities : List Row := [',
        '  '+',\n  '.join(map(prepare.code,vals))+']',
        'theorem inequalities_ok : inequalities.all Row.inequalityOK = true := by decide +kernel','']
    dispatch+=['def compact : List Compact := [','  '+',\n  '.join(small(i,lines[i])for i in sorted(spot['small']))+']','']
    dispatch+=['noncomputable def holes : List Puncture := [',
       '  '+',\n  '.join(puncture(i,j,lines[i])for i,j in sorted(spot['mask'].items()))+']','',
       'theorem holes_ok : holes.all Puncture.test = true := by decide +kernel',
       '','end Upper29.Cover.OddLift','']
    (dest/'Mixed.lean').write_text('\n'.join(dispatch))

def graph(s):
    d,*vals=map(int,s.split())
    assert len(vals)==406 and math.isqrt(d)**2==d
    M=[[0]*29 for j in range(29)]
    for i in range(29):
        for j in range(i):
            h=vals[i*(i-1)//2+j]
            assert h%4==1
            M[i][j]=M[j][i]=(h-1)//4
    return M

def small(idx,s):
    M=list(map(tuple,graph(s)))
    rows=list(dict.fromkeys(M))
    assert len(rows)<=6
    order=[M.index(q)for q in rows]
    labels=[rows.index(q)for q in M]
    blocks=[rows[i][order[j]] if max(i,j)<len(rows)else 0 for i in range(6)for j in range(6)]
    return f'⟨{idx},{hex(prepare.pack(labels,3))},{hex(prepare.pack(blocks,4,True))}⟩'
def puncture(idx,j,s):
    M=graph(s)
    rest=[i for i in range(29)if i!=j]
    g=[[(k,M[u][v])for k,v in enumerate(rest)if M[u][v]]for u in rest]
    v=prepare.pack([M[j][u]for u in rest],4,True)
    m=rankgen.mark(g)
    assert m is not None
    return f'⟨{idx},{j},⟨{g}⟩,{hex(v)},{m}⟩'

def dispatch(src,dest):
    lines={}
    for l in (src/'residual.txt').read_text().splitlines():
        i,s=l.split(' ',1)
        lines[int(i)]=s
    joined=set(lines)
    assert len(joined)==836
    old={int(u.split(',')[0])for u in (A/'selection.csv').read_text().splitlines()[1:]}|{856494,865387,864752,866461,808841,858226}
    cats={
      'old':old&joined, 'small':{866671,866757,866859},
      'ineq':set(map(int,json.loads((HERE/'dual.json').read_text()))),
      'mask':{21:7,37:9,38:9,39:9,50:17,209:11,10999:16,105785:18,844532:25,1010422:22,1012400:20}}
    cats['mod']=joined-set().union(*cats.values())
    assert joined==set().union(*cats.values()) and len(joined)==sum(map(len,cats.values()))
    print('dispatch',{k:len(v)for k,v in cats.items()},flush=True)
    (dest/'dispatch.csv').write_text('index,method\n'+''.join(f'{i},{k}\n'for k,v in cats.items()for i in sorted(v)))
    emit_packets(dest,cats,lines)
    prog=(A/'generate.cpp').read_text().replace('assert(count==1988);',f"assert(count=={len(cats['mod'])});")
    (src/'modular.cpp').write_text(prog)
    subprocess.run(['g++','-std=c++20','-O3','-fopenmp','-I',str(A),str(src/'modular.cpp'),'-lgmp','-o',str(src/'modular')],check=True)
    data=''.join(f'{i} {lines[i]}\n'for i in sorted(cats['mod']))
    stream=subprocess.run([str(src/'modular')],input=data,text=True,check=True,stdout=subprocess.PIPE)
    rows,stats=zip(*prepare.records(stream.stdout.splitlines()))
    assert [r[0]for r in rows]==sorted(cats['mod'])
    # Keep each file well below the per-process memory limit.
    chunks=[];cur=[];cost=0
    for r,stat in zip(rows,stats):
        if cost+stat[6]>1100000 or len(cur)>=48:
            if cur:chunks.append(cur)
            cur=[];cost=0
        cur.append(r);cost+=stat[6]
    if cur:chunks.append(cur)
    (dest/'Mod').mkdir(exist_ok=True)
    for i,part in enumerate(chunks):
        out=prepare.part(i,part)
        out=out.replace('namespace Archive29.Data','namespace Upper29.Cover.OddLift.Modular\nopen Archive29')
        out=out.replace('end Archive29.Data','end Upper29.Cover.OddLift.Modular')
        out=out.replace('Archive29/prepare.py','Cover/Odd/remaining.py')
        (dest/'Mod'/f'M{i:03}.lean').write_text(out)
    agg=[f'import Cover.Odd.Mod.M{i:03}'for i in range(len(chunks))]
    agg+=['','namespace Upper29.Cover.OddLift','open Archive29 Modular','',
          'def modular : List Checked := ['+', '.join(f'part{i:03}'for i in range(len(chunks)))+'].flatten',
          '','end Upper29.Cover.OddLift','']
    (dest/'Modular.lean').write_text('\n'.join(agg))
    print('modular',len(rows),'parts',len(chunks),'grid',sum(s[6]for s in stats),
          'max',max(s[6]for s in stats),'split',sum(r[-1]for r in rows),flush=True)
    (dest/'grid.csv').write_text('index,k,m,shift,kind,profiles,count,r,w,tiles\n'+''.join(','.join(map(str,a))+'\n'for a in stats))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('src',type=Path)
    p.add_argument('--dest',type=Path,default=HERE)
    a=p.parse_args();a.dest.mkdir(exist_ok=True,parents=True)
    dispatch(a.src,a.dest)
