#!/usr/bin/env python3
"""Generate the five- and six-class searches and four-coordinate pivot pages.

Usage from the project root:
    python -B research/regenerate_compression.py

Needs Python 3.10+ and g++ with C++17. The generated data balance batches
and suggest terminals. None of the executables are called by Lean. The
proofs verify the profiles and certify exclusion of every omitted branch.
"""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from regenerate import note, compare

HERE=Path(__file__).resolve().parent
BASE=HERE/'generators'/'compression'


def generate(tmp):
    home=tmp/'maxdet-27-29'/'research'
    for name in ('Types29','Six29','Pivot'):
        (home/name/'Scan').mkdir(parents=True)
    for src in ('Basic','Represent','Compression','Panels','Fields','Fischer','Funnel'):
        shutil.copy(HERE/'Types29'/(src+'.lean'),home/'Types29')
    for src in ('types29','six','pivot'):
        (tmp/'work'/src).mkdir(parents=True)
    env=dict(os.environ,TMPDIR=str(tmp),PYTHONDONTWRITEBYTECODE='1')
    def run(*args,**opts):
        subprocess.run(list(map(str,args)),check=True,env=env,cwd=tmp,**opts)
    def script(group,*scripts):
        for name in scripts:
            run(sys.executable,'-B',BASE/group/(name+'.py'))
    def pilot(group,stdout,stderr):
        out=tmp/('pilot-'+group)
        run('g++','-O3','-std=c++17',BASE/group/'discover.cpp','-o',out)
        with (tmp/'work'/stdout).open('wb') as o,(tmp/'work'/stderr).open('wb') as e:
            run(out,stdout=o,stderr=e)
    with (tmp/'work/types29/cost.log').open('wb') as o:
        run(sys.executable,'-B',BASE/'types29/cost.py',stdout=o)
    script('types29','make_kernel','make_det','make_masks','make_prefix','batches')
    pilot('six','types29/list.txt','six/cost.log')
    assert len((tmp/'work/types29/list.txt').read_text().splitlines())==41
    script('six','basic','make_kernel','core','fischer','make_masks','prefix',
           'partials','distinct','order','funnel','batches')
    pilot('pivot','pivot/profiles.tsv','pivot/count.log')
    with (tmp/'work/pivot/cost.tsv').open('w') as w:
        for line in (tmp/'work/pivot/profiles.tsv').read_text().splitlines():
            w.write(line.split('|')[1].strip()+'\n')
    script('pivot','pages')
    for src in ('Basic','Represent','Compression','Panels','Fields','Fischer','Funnel'):
        (home/'Types29'/(src+'.lean')).unlink()
    for name,n in [('Types29',25),('Six29',50),('Pivot',54)]:
        files=compare(home/name,HERE/name)
        assert len([k for k in files if k.startswith('Scan/')])==n
        assert 'Checked.lean' in files
        note(name,'matched',sorted(k for k in files if not k.startswith('Scan/')))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--scratch',type=Path)
    args=ap.parse_args()
    note('Python',sys.version)
    with tempfile.TemporaryDirectory(dir=args.scratch) as d:
        generate(Path(d).resolve())
    note('All selected files reproduced.')
