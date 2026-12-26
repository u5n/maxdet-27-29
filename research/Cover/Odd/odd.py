"""Serialize short odd vectors and their full matrix entries."""
import argparse,collections,math,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent

def build(row):
    idx,k,cost,scale,*parts=map(int,row.split())
    a=parts[:29];v=parts[29:58];edges=parts[58:]
    corr=[0]*29
    for j,(u,w) in enumerate(zip(a,v)):
        p=scale*u
        assert (w-p)%k==0
        diff=(w-p)//k+(p+k//2)//k
        assert -1<=diff<=2
        corr[j]=diff+1
    G=[[]for _ in range(29)]
    assert len(edges)%3==0
    for i,j,x in zip(edges[::3],edges[1::3],edges[2::3]):
        assert 0<=j<i<29 and -3<=x<=3 and x
        G[i].append((j,x));G[j].append((i,x))
    blanks=next((j for j,w in enumerate(G)if w),29)
    offsets=payload=size=0
    for j,col in enumerate(G[blanks:]):
        assert len(col)<32 and size<128
        offsets|=(size*32+len(col))<<(12*j)
        for i,v0 in col:
            payload|=(i+32*(v0+4))<<(8*size);size+=1
    w=max(abs(x).bit_length()for x in a)+1
    bits=sum((u+(1<<(w-1)))<<(w*i)for i,u in enumerate(a))
    corrections=sum(v0<<(2*i)for i,v0 in enumerate(corr))
    # Independently check the compressed witness before serialization.
    def cross(u,j):
        return 28*u[j]+sum(u)+4*sum(x*u[i]for i,x in G[j])
    assert all(cross(a,j)*scale%(4*k*k)==0 for j in range(29))
    assert sum((v[j]-scale*a[j])//k for j in range(29))%2
    assert sum(cross(v,j)*v[j] for j in range(29))==cost*k*k <29*k*k
    entry=(idx,k,blanks,hex(offsets),hex(payload),scale,w,hex(bits),hex(corrections))
    return idx,cost,'⟨'+','.join(map(str,entry))+'⟩'

def emit(path,records,group,step):
    lines=['import Cover.OddKernel','','namespace Upper29.Cover.OddLift',
           'set_option maxHeartbeats 100000000','set_option maxRecDepth 15000','']
    for i in range(0,len(records),step):
        name=f'w{group:04}_{i//step:02}'
        lines+=[f'noncomputable def {name} : List Trial := [',
               '  '+',\n  '.join(r[-1]for r in records[i:i+step])+']',
               f'theorem {name}_ok : {name}.all Trial.test = true := by decide +kernel','']
    lines+=['end Upper29.Cover.OddLift','']
    path.write_text('\n'.join(lines))
    return [f'w{group:04}_{i//step:02}'for i in range(0,len(records),step)]

def generate(data,dest,chunk,step,limit):
    allrows=[]
    for row in data.read_text().splitlines():
        allrows.append(build(row))
        if limit and len(allrows)>=limit:break
    print('rows',len(allrows),'energies',dict(collections.Counter(x[1]for x in allrows)),flush=True)
    groups=[]
    dest.mkdir(exist_ok=True,parents=True)
    for i in range(0,len(allrows),chunk):
        j=i//chunk
        groups.append(emit(dest/f'L{j:04}.lean',allrows[i:i+chunk],j,step))
    print('groups',len(groups),'steps',sum(map(len,groups)),flush=True)
    return groups

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('data',type=Path)
    p.add_argument('--dest',type=Path,default=HERE/'Data')
    p.add_argument('--limit',type=int)
    p.add_argument('--step',type=int,default=32)
    p.add_argument('--chunk',type=int,default=128)
    x=p.parse_args();generate(x.data,x.dest,x.chunk,x.step,x.limit)
