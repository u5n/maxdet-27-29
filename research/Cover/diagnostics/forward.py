"""Export fresh 27-point cores and their registered words in order."""
import argparse,gzip,json,sys
sys.set_int_max_str_digits(0)
from pathlib import Path

def stream(src,db,trim=None):
    y=list(map(int,(src/'passed27.txt').read_text().split()))
    a=json.loads((src/'s27.json').read_text())
    for i,j in enumerate(y):
        if i==44:continue
        peak,_,profiles,stats=json.loads(gzip.decompress((db/f'g{i:04}.gz').read_bytes()))
        if not profiles:continue
        if trim:
            if i in {8,11,41,43,48,51,92,93,246,306,307,331}:continue
            selected=json.loads(gzip.decompress((trim/f'g{i:04}.gz').read_bytes()))[5]
            profiles=[profiles[j] for j in selected]
            if not profiles:continue
        cols=a[j]['g']
        h=[(x,k,z)for x,c in enumerate(cols)for k,z in c if k<x]
        print(i,len(h),len(profiles))
        for x,k,z in h:print(x,k,z)
        for e,b in profiles:
            assert e%2**54==0
            print(e>>54,b)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('src',type=Path);p.add_argument('db',type=Path)
    p.add_argument('--trim',type=Path)
    a=p.parse_args();stream(a.src,a.db,a.trim)
