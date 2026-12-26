"""Emit a concrete packet for every registered nontrivial core.

The Boolean verification in Lean sees only the parsed data. The compressed
words are checked against the defining formulas again before writing.
The raw diagnostic files are hints, never trusted search oracles.
"""
from trim import *
import trim
from ast import literal_eval

def inverse(z):
    p=[(z>>(5*j))&31 for j in range(29)]
    assert sorted(p)==list(range(29))
    return sum(p.index(j)<<(5*j)for j in range(29))

def dispatch(text,y,t):
    assert 0<=y<1<<108 and -7<=t<=6
    mode,body=text.split(maxsplit=1)
    if mode=='L':
        i,_,p=body.split()
        z=(int(i)+(inverse(int(p,16))<<16))<<1
    else:
        assert mode=='R'
        j,pick,k,v=literal_eval(body.strip()[1:-1])
        assert 0<=j<29 and 0<=pick<1<<29 and 0<=k<30
        z=1+((j+(pick<<5)+(k<<34)+(v<<39))<<1)
    return y+((t+7)<<108)+(z<<112)

def choices(db):
    slots=collections.defaultdict(dict)
    with gzip.open(db/'trimmed-mask.gz','rt')as f:
        for line in f:
            i,u,l=map(int,line.split())
            assert l not in slots[i,u]
            slots[i,u][l]=[]
    with gzip.open(db/'trimmed-end.gz','rt')as f,gzip.open(db/'trimmed-resolutions.gz','rt')as a:
        for line,note in zip(f,a,strict=True):
            i,u,l,t,y,k=map(int,line.split())
            slots[i,u][l].append(dispatch(note,y,t))
    return slots

def band(q,v,s,start,n,slots):
    assert 0<q<2**80 and 0<=v<2**1728 and -2**71<=s<2**71
    assert 0<=start<2**16 and 0<n<2**16
    assert all(start<=k<start+n for k in slots)
    z=q+(v<<80)+((s+2**71)<<1808)+(start<<1880)+(n<<1896)
    ys=','.join(f'({j},['+','.join(map(hex,arr))+'])'for j,arr in sorted(slots.items()))
    return f'({hex(z)},[{ys}])'

def packet(i,source,path,masks):
    old=unpack(path/'harvest',i)[2]
    obj=unpack(path/'trim',i)
    D,_,_,_,_,ids,stats=obj
    hints=trim.render(obj,old)
    profiles=[old[t]for t in ids]
    rows=[]
    if profiles:
        d,_,_,_,K=gen.algebra(matrix(source[i]))
        assert d==D
        sums=list(map(sum,K))
        threshold=D*gen.T
        start=0
        stop=len(profiles)
        total=0
        for u,(e,x)in enumerate(profiles):
            if e*e<=threshold:break
            while profiles[stop-1][0]*e<=threshold:stop-=1
            while profiles[start][0]>e:start+=1
            nz=[(j,t)for j in range(27)if(t:=(x>>(4*(26-j))&15)-7)]
            v=[s+4*sum(row[j]*t for j,t in nz)for row,s in zip(K,sums)]
            h=math.gcd(D,*v)
            q=D//h
            V=[z//h for z in v]
            rows.append(band(q,gen.pack(V),sum(V),start,stop-start,masks.get((i,u),{})))
            total+=stop-start
        assert stats[4]==total and stats[2]==len(rows)
    return f'⟨{hints},['+',\n   '.join(rows)+']⟩'

def emit_packet(dest,number,ids,idx,source,path,masks):
    name=f'J{number:03}'
    lines=['import Cover.Packet','','namespace Upper29.Cover.Ends.Fast',
           'set_option maxRecDepth 20000','set_option maxHeartbeats 40000000','']
    for i in ids:
        value=packet(i,source,path,masks)
        lines+=['noncomputable def p%04d : Packet :='%i,'  '+value,'']
    lines+=['end Upper29.Cover.Ends.Fast','']
    deck.save(dest/'Packets'/f'{name}.lean',lines)
    return name

def pilots(dest,group,idx,indices):
    for i in indices:
        lines=['import Cover.Packets.'+group[i],f'import Cover.Sheets.H{idx[i]:04}','','namespace Upper29.Cover.Ends.Fast',
              'set_option maxHeartbeats 160000000','set_option maxRecDepth 24000','',
              f'theorem pre{i:04} : p{i:04}.head s{i:04} = true := by decide +kernel','',
              f'theorem end{i:04} : p{i:04}.tail s{i:04} = true := by decide +kernel','',
              'end Upper29.Cover.Ends.Fast','']
        deck.save(dest/'Pilot'/f'Z{i:04}.lean',lines)

def run(a):
    idx,keys=deck.load(HERE.parent/'logs/round2/sheet-groups.log',HERE.parent/'logs/round2/harvest.log')
    source=data(a.path/'gen')
    masks=choices(HERE/'diagnostics')
    (a.dest/'Packets').mkdir(exist_ok=True)
    (a.dest/'Pilot').mkdir(exist_ok=True)
    active=[i for i,n in keys.items() if n and i not in deck.DRY and i not in deck.SCHUR]
    assert len(active)==5849
    groups=collections.defaultdict(list)
    for i in active:groups[i//a.chunk].append(i)
    start=time.monotonic()
    lookup={i:f'J{j:03}'for j,ids in groups.items()for i in ids}
    if a.pilots:pilots(a.dest,lookup,idx,a.pilots)
    for j,ids in sorted(groups.items()):
        if not a.first<=j<a.last:continue
        name=emit_packet(a.dest,j,ids,idx,source,a.path,masks)
        size=(a.dest/'Packets'/f'{name}.lean').stat().st_size
        print(name,len(ids),size,round(time.monotonic()-start,2),flush=True)
    print('total',len(groups),len(active),sum(map(len,masks.values())),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--pilots',nargs='+',type=int)
    p.add_argument('--chunk',type=int,default=48)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--last',type=int,default=100000)
    run(p.parse_args())
