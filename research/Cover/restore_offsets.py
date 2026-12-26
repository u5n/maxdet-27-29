"""Add the positions exposed by splitting each progression at its ceiling.
Apply to the output of the other terminal generators. This transformation
changes only the hints to be checked. Every affected predicate is reproved.
"""
from pathlib import Path
import collections,re,hashlib,gzip,argparse,ast
from packets import dispatch
HERE=Path(__file__).resolve().parent
def restore(root,reverse=False):
    d=root/'diagnostics'
    route={6161:6158,6654:6654,6694:6694}
    found=collections.defaultdict(list)
    def lines(n):return (d/f'additional-{n}.txt').read_text().splitlines()
    for m,r in zip(lines('end'),lines('resolutions'),strict=True):
        i,a,b,t,y,k=map(int,m.split())
        found[i,a,b].append(dispatch(r,y,t))
    assert set(found)==set(tuple(map(int,x.split())) for x in lines('mask'))
    assert {i for i,a,b in found}==set(route)
    def write(f,text):
        print(f.relative_to(root),hashlib.sha256(text.encode()).hexdigest())
        f.write_text(text)
    def save(f):
        p=root/'optional'/'before-offsets'/(str(f.relative_to(root))+'.gz')
        if reverse:
            write(f,gzip.decompress(p.read_bytes()).decode())
            return
        src=f.read_text()
        assert 'recovered' not in src
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(gzip.compress(src.encode(),mtime=0))
        assert gzip.decompress(p.read_bytes()).decode()==src
        print('previous',f.relative_to(root),hashlib.sha256(src.encode()).hexdigest())
        return src
    reports={}
    for i,file in route.items():
        f=root/'Tails'/f'T{file:04}.lean'
        q=root/'Reports'/f'B{i//384:03}.lean'
        src=save(f)
        if q not in reports:reports[q]=save(q)
        if reverse:continue
        packet=(root/'Packets'/f'J{i//48:03}.lean').read_text().split(f'noncomputable def p{i} : Packet :=')[1].split('\n\n')[0].strip()
        body=packet.split('⟩,[',1)[1][:-2]
        rows=ast.literal_eval('['+body+']')
        for (c,a,b),tickets in found.items():
            if c!=i:continue
            choices=rows[a][1]
            assert b not in [v[0] for v in choices]
            choices.append((b,tickets))
            print('added',c,a,b,len(tickets))
        raw=',\n      '.join('('+hex(bar)+',['+','.join('('+str(b)+',['+','.join(map(hex,xs))+'])'for b,xs in choices)+'])'for bar,choices in rows)
        src='import Cover.Census\n'+re.sub(rf'\bp{i}\b',f'p{i}plus',src)
        piece=f"""noncomputable def p{i}plus : Packet :=
  ⟨p{i}.trim,[{raw}]⟩

theorem recovered{i} {{s : Sheet}} {{n h m : Nat}} (ok : p{i}.census s n h m = true) :
    p{i}plus.census s n h m = true := ok

"""
        src=src.replace(f'def core{i} :',piece+f'def core{i} :')
        assert f'recovered{i}'in src
        write(f,src)
        assert f'auth ready{i} 'in reports[q]
        reports[q]=reports[q].replace(f'auth ready{i} ',f'auth (recovered{i} ready{i}) ')
    if not reverse:
        for f,src in reports.items():write(f,src)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--restore',action='store_true')
    p.add_argument('--root',type=Path,default=HERE)
    a=p.parse_args()
    restore(a.root,a.restore)
