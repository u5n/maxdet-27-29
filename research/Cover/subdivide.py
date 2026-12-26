"""Subdivide unusually expensive bands within terminal jobs.
Regenerate the indicated files *after* tailgen.py.
"""
from tailgen import *

def pieces(events,drop,limit):
    terms=Counter((k,l)for k,l,t in events if t)
    labels=defaultdict(list)
    for k,l,t in events:
        if not t and k not in drop: labels[k].append(l)
    parts={}
    for k,ls in sorted(labels.items()):
        costs=[1 if l in drop else 65+165*terms[k,l] for l in sorted(ls)]
        if sum(costs)<=limit:continue
        sn=0;bounds=[]
        for j,c in enumerate(costs):
            if sn and sn+c>limit:bounds.append(j);sn=0
            sn+=c
        if bounds:parts[k]=bounds
    return parts

def subdivide(lines,path,source,i,events,limit,unit):
    drop,stats=unpack(path/'prune',i)
    drop={int(k):v for k,v in drop.items()}
    D,cuts=cutpoints(i,path,drop,events,limit)
    parts=pieces(events,drop,unit)
    cuts=sorted((set(cuts)|set(parts)|{k+1 for k in parts})-{0})
    z=str(i).zfill(4)
    top=[]
    size,_=job(top,path,source,i,events,limit)
    if not parts and not cuts:
        lines.extend(top);return size,1,0
    lines.extend(top[:7])
    assert lines[-1]==''
    prm=f'p{z} (atSample p{z} core{z} vol{z}) omit{z}'
    for j,(a,b)in enumerate(zip([0]+cuts,cuts)):
        part=f'theorem part{z}_{j} : segment {prm} {a} {b-a} = true := '
        if a not in parts:
            lines+=[part+'by decide +kernel']
            continue
        assert b==a+1
        key=f'{z}_{j}'
        lines+=[f'theorem gate{key} : gate {prm} {a} = true := by decide +kernel']
        li=parts[a]
        for u,(m,n)in enumerate(zip([0]+li,li)):
            lines+=[f'theorem trial{key}_{u} : trial {prm} {a} {m} {n-m} = true := by decide +kernel']
        lines+=[f'theorem rest{key} : rest {prm} {a} {li[-1]} = true := by decide +kernel']
        pr=f'rest{key}'
        for u in reversed(range(len(li))):pr=f'(together trial{key}_{u} {pr})'
        lines+=[part+f'one_row gate{key} '+pr,'']
    lines+=[f'theorem last{z} : suffix {prm} {cuts[-1]} = true := by decide +kernel','']
    proof=f'last{z}'
    for j in reversed(range(len(cuts))): proof=f'(segments part{z}_{j} {proof})'
    lines+=[f'theorem pass{z} : p{z}.ticks (sample core{z} vol{z}) omit{z} = true := assembled '+proof,'']
    return size,len(cuts)+1,sum(len(ls)+1 for ls in parts.values())

def run(a):
    out=a.dest/'Tails';out.mkdir(exist_ok=True)
    source=data(a.path/'gen');events=masks()
    for line in (proofs.LOG/'tails.log').read_text().splitlines():
        name,score,_,*ids=line.split()
        if a.only and name not in a.only:continue
        if name in a.omit or int(score)<a.cut:continue
        group=int(ids[0])//48
        lines=['import Cover.Subdivide',f'import Cover.Packets.J{group:03}','','namespace Upper29.Cover.Ends.Fast',
            'set_option maxHeartbeats 160000000','set_option maxRecDepth 24000','']
        rows=[subdivide(lines,a.path,source,i,events[i],a.limit,a.unit)for i in map(int,ids)]
        lines+=['end Upper29.Cover.Ends.Fast','']
        deck.save(out/(name+'.lean'),lines)
        print(name,*map(sum,zip(*rows)),*ids,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--cut',type=int,default=20000)
    p.add_argument('--limit',type=int,default=5050)
    p.add_argument('--unit',type=int,default=3250)
    p.add_argument('--omit',nargs='*',default=['T0047'])
    p.add_argument('--only',nargs='+')
    run(p.parse_args())
