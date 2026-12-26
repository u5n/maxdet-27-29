"""Dual rows and inclusive spans for unordered and tied pairs."""
from terminal import *
import gzip
def precompute(src,db,i,keep):
    _,_,profiles,stats=json.loads(gzip.decompress((db/f'g{i:04}.gz').read_bytes()))
    if not profiles:return [],[0,0,0,0,0]
    g=src[i]
    M=tuple(tuple(dict(c).get(j,0)for j in range(27))for c in g)
    D,_,_,_,K=gen.algebra(M)
    threshold=D*gen.T
    sums=list(map(sum,K))
    rows=[];start=0;stop=len(profiles);peak=0;total=0
    for u,(e,x)in enumerate(profiles):
        if e*e<=threshold:break
        while profiles[stop-1][0]*e<=threshold:stop-=1
        while profiles[start][0]>e:start+=1
        code=[(x>>(4*(26-j))&15)-7 for j in range(27)]
        nz=[(j,t)for j,t in enumerate(code)if t]
        vec=[s+4*sum(row[j]*t for j,t in nz)for row,s in zip(K,sums)]
        h=math.gcd(D,*vec);q=D//h;V=[v//h for v in vec]
        peak=max(peak,max(abs(z).bit_length()for z in V))
        assert len(V)==27
        bits=gen.pack(V)
        mask=keep.get((i,u),0)
        rows.append((q,bits,sum(V),start,stop-start,mask))
        total+=stop-start
    return rows,[len(profiles),len(rows),total,peak,sum(row[-1].bit_count()for row in rows)]

def renderrows(rows):
    return '[\n  '+',\n  '.join(f'⟨{q},{hex(v)},{s},{k},{n},{hex(b)}⟩'for q,v,s,k,n,b in rows)+']'
def pilots(src,db,indices,dest):
    d=data(src)
    for i in indices:
        rows,stats=precompute(d,db,i,{})
        print(i,*stats,flush=True)
        lines=[f'import Cover.Sheets.H{i:04}','import Cover.Sieve','',
          'namespace Upper29.Cover.Ends','set_option maxRecDepth 20000','set_option maxHeartbeats 80000000','',
          f'noncomputable def a{i:04} : List Bar := '+renderrows(rows),
          emit.proof(f'a{i:04}_ok',f'dry s{i:04} a{i:04}'),'','end Upper29.Cover.Ends','']
        (dest/f'A{i:04}.lean').write_text('\n'.join(lines))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('src',type=Path);p.add_argument('db',type=Path)
    p.add_argument('dest',type=Path);p.add_argument('idx',type=int,nargs='+')
    a=p.parse_args();pilots(a.src,a.db,a.idx,a.dest)
