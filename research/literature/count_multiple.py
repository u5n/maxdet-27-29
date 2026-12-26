"""Diagnostic on the published list, not a coverage theorem."""
from collections import Counter
from gzip import open as gzopen
from math import isqrt
from pathlib import Path
import sys
def main(path):
    dct=Counter()
    total=0
    with gzopen(path,'rb') as src:
        for line in src:
            d=int(line.partition(b' ')[0])
            k=isqrt(d)
            if k*k!=d or not 320*7**12<k: raise ValueError('unexpected entry')
            if k % 7**13 == 0: dct[k//7**13]+=1
            total+=1
    print('order29 archive rows',total)
    print('roots divisible by 7^13: counts by quotient')
    for k,cnt in sorted(dct.items()): print(k,cnt)
    print('total eligible',sum(dct.values()))
    if total!=1062989: raise ValueError('not the full v2 census')
if __name__=='__main__': main(Path(sys.argv[1]))
