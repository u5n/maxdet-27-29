#!/usr/bin/env python3
"""Run both rank-four sweeps and the cross-check of all terminal profiles."""
import argparse
import datetime
from fractions import Fraction
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import profiles
import witnesses
import emit
import minimum

ROOT = Path(__file__).resolve().parent
TERMINALS = 'bd243da5e50ddd793e1a6aa2fb0c6ce506c5d6a3d4bd5e3e49b2cee954546e0b'


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')


def run(*args, output=False):
    p = subprocess.run(args,cwd=ROOT,check=True,stdout=subprocess.PIPE if output else None)
    return p.stdout


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full',action='store_true',help='audit every 29-by-29 determinant in the strict sweep')
    ap.add_argument('--sanitize',action='store_true',help='build both C++ sweeps with UBSan')
    a = ap.parse_args()
    print(utc(),'Root',ROOT,flush=True)
    for path in sorted(list(ROOT.glob('*.cpp'))+list(ROOT.glob('*.py'))+[ROOT/'independent/rank4.py']):
        print(sha256(path.read_bytes()).hexdigest(),path.relative_to(ROOT))
    for k,t,cap in [(45,Fraction(237,5),65),(46,Fraction(907,20),56)]:
        value = (141+3*t)*(141-t)**3/256
        cutoff = (3*t*t-2523)/64
        assert value < 448*k*k and cap < cutoff < cap+1
        print('k',k,'comparison determinant',value,'price below',cutoff)
    assert 11*130**3 < 27*448*45**2 and 71*70**3 < 27*448*45**2
    assert 4*(4*(82*141-4*781)-141**2) < 3*141**2
    minimum.check()
    assert 141**4 < 4**4*448*59**2
    assert 57*49 not in {i*i for i in range(60)}
    print('C++ version',run(os.getenv('CXX','g++'),'--version',output=True).decode().splitlines()[0])
    with tempfile.TemporaryDirectory() as tmp:
        todo = [os.getenv('CXX','g++'),'-std=c++17','-O2','-Wall','-Wextra','-Werror']
        if a.sanitize:
            todo.extend(['-fsanitize=undefined','-fno-sanitize-recover=all'])
        print('Build flags',*todo,flush=True)
        for name in ['sweep','equality']:
            run(*todo,name+'.cpp','-o',Path(tmp)/name)
        sweep = Path(tmp)/'sweep'
        run(sweep)
        rows = run(sweep,'--rows',output=True)
        hist = run(sweep,'--histogram',output=True)
        print('C++ terminal SHA-256',sha256(rows).hexdigest())
        print('C++ histogram SHA-256',sha256(hist).hexdigest(),flush=True)
        assert sha256(rows).hexdigest()==TERMINALS
        transcript = Path(tmp)/'independent.txt'
        run(sys.executable,'-B','independent/rank4.py','--export',transcript,*(['--full'] if a.full else []))
        assert rows == transcript.read_bytes()
        print('Exact byte comparison passed',len(rows.splitlines()),'terminals',flush=True)
        hits = run(Path(tmp)/'equality',output=True).decode().splitlines()
        data = profiles.family(hits)
        assert emit.FINAL.read_bytes() == emit.render(data).encode('utf8')
        print('Finite.lean regenerated',sha256(emit.FINAL.read_bytes()).hexdigest())
        profiles.pairs(data)
        witnesses.verify(data)
    print(utc(),'External rank-four checks passed')


if __name__=='__main__':
    main()
