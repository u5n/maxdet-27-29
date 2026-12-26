#!/usr/bin/env python3
"""Regenerate search modules and archive shards in a temporary directory.

Run python -B research/regenerate.py --upper --archive from the project.
Pass --scratch /path/to/directory to choose an alternate temporary parent.
The archive pass uses a C++20 compiler and NumPy. For the search pass the
Python standard library suffices. Neither pass is a logical premise.
"""
import argparse
import ast
import datetime
import gzip
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Use Python without -O")


def note(*s):
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'), *s, flush=True)


def compare(new, expected):
    module_set = set()
    size = 0
    combined = hashlib.sha256()
    for src in sorted(new.rglob('*')):
        if not src.is_file():
            continue
        key = src.relative_to(new)
        dest = expected/key
        a = src.read_bytes()
        b = dest.read_bytes()
        if src.name == 'alignment.bin.gz':
            # The zlib byte stream can change between zlib releases.
            a,b = gzip.decompress(a),gzip.decompress(b)
        if a != b:
            raise ValueError(f'File mismatch: {dest} ({len(a)} vs {len(b)} bytes)')
        module_set.add(str(key))
        size += len(a)
        combined.update(key.as_posix().encode('utf8')+b'\0'+hashlib.sha256(a).digest())
    note(expected.name,len(module_set),'matched files, bytes',size,'comparison digest',combined.hexdigest())
    return module_set


def upper(temp):
    sys.path.insert(0,str(HERE/'generators'/'upper'))
    import gen, emit, route
    data=temp/'input'
    new=temp/'Upper29'
    gen.run(data)
    emit.render(data,new)
    route.render_route(data,new)
    with (new/'Nodes.lean').open('w',encoding='utf8') as file:
        print('import Upper29.Core\n\nnamespace Upper29\n',file=file)
        for i,entry in enumerate(emit.load(data,29)):
            print(f'def g29_{i} : Raw := {emit.raw(entry["g"])}',file=file)
        print('\nend Upper29',file=file)
    assert len(emit.load(data,29)) == 37
    keys=compare(new,HERE/'Upper29')
    assert len(keys)==133 and sum(k.startswith('Steps/') for k in keys)==125
    note('All 125 step shards, both node tables, five joins and leaf routing matched.')


def archive(temp):
    import numpy as np
    from Archive29.verify_inputs import lean_rows
    from Catalogue29 import panels
    note('NumPy',np.__version__)
    if sys.byteorder != 'little':
        raise ValueError("The archival proposal generator expects little-endian uint32_t")
    cpp=HERE/'generators'/'bits'
    binary=temp/'make-proposals'
    subprocess.run(['g++','-std=c++20','-O3',str(cpp/'make.cpp'),'-o',str(binary)],check=True)
    stream=HERE.parent/'order29.txt.gz'
    assert hashlib.sha256(stream.read_bytes()).hexdigest()=='75729e7c87c2594e5459cdeec1a988f7703280b6bdf441ca69849b227fe2949f'
    (temp/'out').mkdir()
    with gzip.open(stream,'rb') as source, subprocess.Popen([str(binary),'out'],cwd=temp,stdin=subprocess.PIPE) as proc:
        while chunk:=source.read(1024*1024):
            proc.stdin.write(chunk)
        proc.stdin.close()
        if proc.wait(): raise RuntimeError('archive selection failed')
    more=(HERE/'Archive29/ExtraData.lean').read_text(encoding='utf8')
    extra=[ast.literal_eval("("+t.replace("false","False").replace("true","True")+")")
           for t in re.findall(r"⟨([^⟩]+)⟩",more)]
    separate={r[0] for r in [*lean_rows(),*extra]} | set(panels.IDS)
    assert len(separate)==1997
    (temp/'separate.txt').write_text(''.join(f'{n}\n'for n in sorted(separate)))
    for script,name,count in [('write.py','Slices',27),('write_direct.py','Direct',40)]:
        subprocess.run([sys.executable,'-B',str(cpp/script)],cwd=temp,check=True)
        assert len(compare(temp/name,HERE/name))==count
    note('Both archive proposal generators reproduced the supplied files.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scratch',type=Path,default=None)
    parser.add_argument('--upper',action='store_true')
    parser.add_argument('--archive',action='store_true')
    a=parser.parse_args()
    if not (a.upper or a.archive): parser.error('Select --upper and/or --archive')
    note('Python',sys.version)
    with tempfile.TemporaryDirectory(dir=a.scratch) as tmp:
        if a.upper: upper(Path(tmp))
        if a.archive: archive(Path(tmp))


if __name__=='__main__':
    main()
