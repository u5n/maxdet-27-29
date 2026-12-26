"""Reapply the recorded selection of kernel shortcuts to the regenerated
sheet files. Every transformed file proves the original Sheet.ok theorem."""
from pathlib import Path
import re,sys,hashlib,argparse
from build import HERE
def transform(text):
    if 'import Cover.RapidCorrect' in text:return text
    assert text.startswith('import Cover.Front\n')
    text=text.replace('import Cover.Front\n','import Cover.RapidCorrect\n',1)
    pattern=r'(theorem (s\d+)_ok : \2\.ok fit27 (\d+) = true := )by decide \+kernel'
    text,hits=re.subn(pattern,r'\1Rapid.ready (s:=\2) (layer:=fit27) (i:=\3) (by decide +kernel)',text)
    assert hits and 'by decide +kernel' in text
    return text
def apply(path):
    src=path.read_text()
    out=transform(src)
    if src!=out:
        tmp=path.with_suffix('.new')
        tmp.write_text(out);tmp.replace(path)
    return hashlib.sha256(out.encode()).hexdigest()
def run(root):
    for line in (HERE/'rapid.tsv').read_text().splitlines():
        name,digest=line.split()
        assert apply(root/'Sheets'/(name+'.lean'))==digest
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dest',type=Path,default=HERE)
    run(ap.parse_args().dest)
