"""Reapply the recorded natural-number shortcuts after tables.py."""
from pathlib import Path
import re,sys,hashlib,argparse
from build import HERE
def transform(text):
    if 'import Cover.Rush' in text:return text
    assert 'import Cover.Sprint\n' in text
    text=text.replace('import Cover.Sprint\n','import Cover.Rush\n',1)
    pattern=r'(theorem ok_26_(\d+) : Sprint.valid book_\2 bank26 \2 n26_\2 page_26_\2 = true := )by decide \+kernel'
    text,hits=re.subn(pattern,r'\1Sprint.Rush.ready (a:=book_\2) (src:=bank26) (i:=\2) (g:=n26_\2) (p:=page_26_\2) (by decide +kernel)',text)
    assert hits and text.count('theorem ok_26_')==hits
    return text
def apply(path):
    src=path.read_text()
    out=transform(src)
    if src!=out:
        tmp=path.with_suffix('.new')
        tmp.write_text(out);tmp.replace(path)
    return hashlib.sha256(out.encode()).hexdigest()
def run(root):
    for line in (HERE/'rush.tsv').read_text().splitlines():
        name,digest=line.split()
        assert apply(root/'Tables'/(name+'.lean'))==digest
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dest',type=Path,default=HERE)
    run(ap.parse_args().dest)
