"""Emit least common multiples for grouped trial division."""
import math
from pathlib import Path
def build():
    yield 'import Init\n'
    yield '/-! Every entry is checked for divisibility in ShortPrimes. -/'
    yield 'namespace Global29.Short.Table\n'
    a=1
    for n in range(1,65537):
        a=math.lcm(a,n)
        if n in [16,256,1024,4096,16384,65536]:yield f'def m{n} : Nat := {a:#x}'
    yield '\nend Global29.Short.Table'
    yield '\nnamespace Global29.Short'
    yield '\nstructure Fan where\n  cut : Nat\n  copies : Nat\n  offset : Nat\n  mask : Nat'
    for w,n,rev in [(40,5,False),(40,2,False),(4,27,False),(4,27,True),(8,27,False),(8,27,True)]:
        name=f'fan{w}_{n}'+('R' if rev else '')
        cut=2**(n*w)-1
        copies=sum(1<<((256+(1 if rev else -1)*w)*j)for j in range(n))
        off=w*(n-1)if rev else 0
        mask=sum((2**w-1)<<(256*i)for i in range(n))
        yield f'\ndef {name} : Fan := ⟨{cut:#x},{copies:#x},{off},{mask:#x}⟩'
    yield '\nend Global29.Short'
if __name__=='__main__':
    Path(__file__).with_name('ShortTables.lean').write_text('\n'.join(build())+'\n')
