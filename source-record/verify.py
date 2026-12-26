"""Verify the local upstream snapshot and Git object identities, offline."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
COMMIT = 'a3f20f3894d70b7e2d891f12c4db428635447a51'
TREE = '3f5ca22c5a0a57d9c80564fecaa67a272d074d48'


def check(ok, description):
    if not ok:
        raise ValueError('inconsistent source: '+description)


def object_id(kind, data):
    return hashlib.sha1(f'{kind} {len(data)}\0'.encode('ascii')+data).hexdigest()


def main():
    branch = json.loads((HERE/'branch-main.json').read_text(encoding='utf8'))
    tree = json.loads((HERE/'git-tree.json').read_text(encoding='utf8'))
    check(branch['name']=='main' and branch['commit']['sha']==COMMIT, 'main')
    check(branch['commit']['commit']['tree']['sha']==tree['sha']==TREE, 'tree')
    check(not tree.get('truncated',False), 'truncated tree')
    children = {}
    ids = {'':TREE}
    seen = set()
    blobs = 0
    for e in tree['tree']:
        name = e['path']
        p = Path(name)
        check(not p.is_absolute() and '..' not in p.parts and p.as_posix()==name, name)
        check(name not in seen, name)
        seen.add(name)
        folder,_,base = name.rpartition('/')
        children.setdefault(folder,[]).append((base, e['mode'], e['sha']))
        if e['type']=='tree':
            check(e['mode']=='040000', name)
            ids[name] = e['sha']
            continue
        check(e['type']=='blob' and e['mode'] in ('100644','100755'), name)
        saved = HERE / 'v2' / name
        data = (saved if saved.is_file() else ROOT/name).read_bytes()
        check(len(data)==e['size'] and object_id('blob',data)==e['sha'], name)
        blobs += 1
        print('blob', e['sha'], hashlib.sha256(data).hexdigest(), len(data), name)
    check(set(children)==set(ids), 'missing directory')
    for name, entries in children.items():
        def key(row):
            return (row[0]+('/' if row[1]=='040000' else '')).encode('utf8')
        data = b''.join((mode.lstrip('0')+' '+base+'\0').encode('utf8')+bytes.fromhex(sha)
                        for base,mode,sha in sorted(entries,key=key))
        check(object_id('tree',data)==ids[name], name or 'root')
    check(blobs==84, 'number of blobs')
    print('commit in saved GitHub main response', COMMIT)
    print('reconstructed recursive tree', TREE, 'directories',len(children), 'blobs',blobs)
    print('Only upstream files listed in the saved tree are covered here.')


if __name__=='__main__':
    main()
