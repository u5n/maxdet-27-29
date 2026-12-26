#!/usr/bin/env python3
"""Verify the research delivery, or create a deterministic source ZIP.

Default usage after extraction is python3 -B research/package.py.
Creation uses --make /path/outside/the/project/archive.zip. Creation
writes research/DELIVERY.sha256, the only file omitted from its own list.
No installed toolchain, Lake cache or compiled proof objects are needed.
"""
import argparse
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
from zipfile import ZipFile, ZipInfo, ZIP_STORED, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'research/DELIVERY.sha256'
SKIP_DIR = {'.git', '.lake', '.build', '__pycache__', '.pytest_cache', '.venv'}
SKIP_EXT = {'.olean', '.ilean', '.pyc', '.o', '.tmp'}
PREFIX = 'maxdet-27-29/'


def ensure(ok,msg):
    if not ok:
        raise ValueError(msg)


def sources():
    for d, dirs, names in os.walk(ROOT,followlinks=False):
        dirs[:] = [x for x in dirs if x not in SKIP_DIR]
        for x in dirs + names:
            p = Path(d)/x
            ensure(not p.is_symlink(),f'Unexpected symlink {p}')
        for x in names:
            p = Path(d)/x
            if p.suffix in SKIP_EXT or p.name.endswith(('.olean.private','.olean.server')):
                continue
            name = p.relative_to(ROOT).as_posix()
            ensure(p.is_file() and '..' not in p.relative_to(ROOT).parts
                   and not any(c in name for c in '\r\n\\\0'),f'Invalid source path {name!r}')
            if name != MANIFEST:
                yield name


def digest(stream):
    h = sha256()
    for block in iter(lambda:stream.read(1024*1024),b''):
        h.update(block)
    return h.hexdigest()


def hash_file(p):
    with p.open('rb') as src:
        return digest(src)


def inventory():
    names = sorted(sources())
    with ThreadPoolExecutor(max_workers=4) as pool:
        return dict(zip(names,pool.map(hash_file,(ROOT/name for name in names))))


def make(outfile):
    ensure(not outfile.is_relative_to(ROOT),'Put the ZIP outside this project')
    ensure(not outfile.exists(),'Keep the previous ZIP and use a new filename')
    ensure(outfile.suffix=='.zip' and re.fullmatch(r'[a-zA-Z0-9._-]+',outfile.name),
           'Use a simple .zip filename')
    info = inventory()
    manifest = ''.join(f'{value}  {k}\n' for k,value in info.items()).encode('utf8')
    (ROOT/MANIFEST).write_bytes(manifest)
    info[MANIFEST] = sha256(manifest).hexdigest()
    tmp = outfile.with_name(outfile.name+'.tmp')
    with ZipFile(tmp,'w',allowZip64=True) as z:
        for k in sorted(info):
            p = ROOT/k
            record = ZipInfo(PREFIX+k,(1980,1,1,0,0,0))
            record.create_system = 3
            record.external_attr = (0o100755 if p.stat().st_mode & 0o111 else 0o100644)<<16
            record.compress_type = ZIP_STORED if p.suffix in {'.zip','.gz','.pdf'} else ZIP_DEFLATED
            with p.open('rb') as src,z.open(record,'w') as dest:
                for block in iter(lambda:src.read(1024*1024),b''):
                    dest.write(block)
    with ZipFile(tmp,'r') as z:
        ensure(z.namelist()==[PREFIX+k for k in sorted(info)],'Unexpected ZIP path set')
        # Reading each member to EOF verifies its CRC as well as the SHA-256.
        for k,value in info.items():
            with z.open(PREFIX+k) as src:
                ensure(digest(src)==value,f'ZIP checksum mismatch on {k}')
        length = sum(e.file_size for e in z.infolist())
    ensure(inventory()=={k:v for k,v in info.items() if k!=MANIFEST},
           'Inputs changed while the ZIP was being created')
    ensure((ROOT/MANIFEST).read_bytes()==manifest,'Manifest changed during packaging')
    tmp.replace(outfile)
    print(f'ZIP verified {len(info)} files, {length} source bytes, {outfile.stat().st_size} ZIP bytes')
    print(hash_file(outfile),outfile.name)


def verify():
    expected = {}
    for line in (ROOT/MANIFEST).read_text(encoding='utf8').splitlines():
        value, name = line.split('  ',1)
        ensure(name not in expected and re.fullmatch('[0-9a-f]{64}',value),'Invalid manifest entry')
        expected[name] = value
    actual = inventory()
    bad = [name for name,value in expected.items() if actual.get(name)!=value]
    ensure(not bad,'Missing or changed files: '+', '.join(bad))
    print('Verified SHA-256 for',len(expected),'source and evidence files')
    extra = sorted(set(actual)-set(expected))
    if extra:
        print('Local additions outside the manifest:',*extra)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--make',type=Path)
    args=parser.parse_args()
    if args.make:
        make(args.make.resolve())
    else:
        verify()
