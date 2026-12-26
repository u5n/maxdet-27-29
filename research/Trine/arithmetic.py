#!/usr/bin/env python3
"""Independent integer diagnostic for the five-moment inequalities.

The Lean search includes two conservative prefix guards. This script
instead loops through all possibilities in the stated intervals directly.
"""
from collections import Counter
def run():
    for d in range(3):
        count=Counter()
        for a in range(4,8):
            for b in range(a,32):
                for s in range(a+2*d+1):
                    for t in range(-b-2*d,b+2*d+1):
                        count['inputs']+=1
                        E=2*a*b+s*t+29*d+6*d*d
                        if 2*E<29*d or E>62:continue
                        count['trace']+=1
                        if 3*(s+abs(t))>2*(a+b)+29+13*d:continue
                        count['rounding']+=1
                        mat=[[57+8*d,s,t],[4*t,28-4*d,4*b],[4*s,4*a,28-4*d]]
                        def cyc(i):
                            return mat[0][i]*(mat[1][(i+1)%3]*mat[2][(i+2)%3]-
                                             mat[1][(i+2)%3]*mat[2][(i+1)%3])
                        delta=sum(cyc(i)for i in range(3))
                        v=(57+8*d)*((7-d)**2-a*b)+s*s*b+t*t*a-(14-2*d)*s*t
                        if 16*v!=delta:raise ArithmeticError('cubic mismatch')
                        if delta in {16*h*h for h in (45,46,47,48)}:
                            raise ArithmeticError((d,a,b,s,t,E,delta))
        print('d',d,'inputs',count['inputs'],'trace',count['trace'],
              'rounding',count['rounding'],'square target hits',0)
if __name__=='__main__':run()
