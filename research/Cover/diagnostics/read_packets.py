"""Export every registered trimmed 28-point data set from compiled source inputs."""
from pathlib import Path
import sys,json,re
root=Path(__file__).resolve().parents[1]
def data():
    for f in sorted(root.glob('Packets/*.lean')):
        for blob in f.read_text().split('noncomputable def p')[1:]:
            i=int(blob.split()[0]);head=blob.splitlines()[1].split('⟩,[',1)[0]
            n,tags,dets=[int(x,16)for x in head.split(',')[-3:]]
            profiles=[]
            for j in range(n):
                e=dets&((1<<144)-1);dets>>=144
                profiles.append((e,tags&((1<<108)-1)));tags>>=108
            yield i,profiles
def stream(src):
    y=list(map(int,(src/'passed27.txt').read_text().split()))
    a=json.loads((src/'s27.json').read_text())
    for i,profiles in data():
        if not profiles:continue
        cols=a[y[i]]['g']
        h=[(x,k,z)for x,c in enumerate(cols)for k,z in c if k<x]
        print(i,len(h),len(profiles))
        for x,k,z in h:print(x,k,z)
        for e,b in profiles:
            assert e%2**54==0
            print(e>>54,b)
if __name__=='__main__':stream(Path(sys.argv[1]))
