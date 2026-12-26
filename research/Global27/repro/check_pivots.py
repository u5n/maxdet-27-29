#!/usr/bin/env python3
"""Compare the two exact pivot representations on a systematic sample."""
from cross import ROOT,rows,audit

def check():
    count=0
    for i,(_,matrix,declared) in enumerate(rows(ROOT/'order27.txt.gz')):
        if i%97==0:
            assert not audit(matrix,declared,True)
            count+=1
    assert count==40
    print('All leading determinants positive and all 15 local marks verified.')
    print('Both exact eliminations agree on',count,'archive matrices and',27*count,'square classes.')
if __name__=='__main__':check()
