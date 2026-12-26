"""Offline release checks. No Lean commands or network requests."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
NAMES = ["01-maxdet.pdf", "02-maxdet-source.zip", "03-maxdet-27-29.zip",
         "MaxDetLean.zip", "Closure.zip"]
BASE = "dfc85e33036eb1b7f4cfe15272caa969e8e5ab183e0166b6b9c28bfb6ee3d92b"
SUPP = "40d8b497734d7bb16b177d127bfd9b68aabdf8fffb120304ef25ffc2f2a80123"
DOI = "10.5281/zenodo.25661548"

def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def verify_sums(path, base=None):
    checked = set()
    for line in path.read_text("utf8").splitlines():
        h, name = line.split("  ", 1)
        assert name not in checked and ".." not in Path(name).parts and not Path(name).is_absolute()
        assert digest((base or path.parent)/name) == h, name
        checked.add(name)
    return checked

def paper():
    tex = (ROOT/"paper/main.tex").read_bytes()
    assert tex == (ROOT/"maxdet.tex").read_bytes()
    assert digest(ROOT/"paper/main.pdf") == digest(ROOT/NAMES[0])
    src = tex.decode("ascii")
    assert not re.search(r"\\(?:input|include|includegraphics|bibliography)\b|fontspec|unicode-math",src)
    assert "\\begin{thebibliography}" in src and "\\usepackage[T1]{fontenc}" in src
    assert not re.search(r"\b(?:TODO|FIXME|Sprint|Round|Patch|Pillar|v[1-9])\b",re.sub(r"https?://[^}]+","",src),re.I)
    labels = re.findall(r"\\label\{([^}]+)\}",src)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}",src)
    assert len(set(labels)) == len(labels) and set(refs) <= set(labels)
    bibliography = re.findall(r"\\bibitem\{([^}]+)\}",src)
    cited = {k for group in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}",src) for k in group.split(",")}
    assert len(bibliography)==len(set(bibliography)) and cited == set(bibliography)
    assert set(re.findall(r"https://arxiv.org/abs/([^}]+)",src)) == {"math/0304410","1112.4160"}
    assert "4f1c7b55b558a1091c2480616ab59ceb5ced465c" in src
    rows = (ROOT/"witness.txt").read_text("ascii").splitlines()
    fig = re.findall(r"\\hbox\{((?:\\(?:white|black)cell)+)\}",src)
    signs = [s.replace("\\whitecell","+").replace("\\blackcell","-") for s in fig]
    assert signs == rows[25:52]+rows[53:] and len(signs)==56
    for file in ["paper/main.tex","CITATION.cff","README.md","SUBMISSION_PACK.md"]:
        text=(ROOT/file).read_text("utf8")
        assert DOI in text and "Huang" in text
        if file.endswith(".md"):
            assert "did not personally verify the technical mathematical derivations" in text
            for link in re.findall(r"\]\(([^)]+)\)",text):
                if "://" not in link: assert (ROOT/link).is_file(),link
    assert "did not personally verify the technical mathematical derivations" in src
    print("Inline matrices, citations, cross-references and disclosure passed")

def archives(folder):
    assert verify_sums(folder/"SHA256SUMS")==set(NAMES)
    assert digest(folder/NAMES[0])==digest(ROOT/"paper/main.pdf")
    assert digest(folder/NAMES[3])==BASE and digest(folder/NAMES[4])==SUPP
    for i in (1,2):
        with zipfile.ZipFile(folder/NAMES[i]) as z:
            names=z.namelist()
            assert len(names)==len(set(names))
            assert names[0].endswith(".pdf") if i==1 else names==sorted(names)
            assert z.testzip() is None
            for f in names:
                assert not f.lower().endswith(".zip") and not Path(f).is_absolute()
                assert not {"..",".git"}.intersection(Path(f).parts)
                if i==2:
                    assert f.startswith("maxdet-27-29/")
                    assert z.read(f)==(ROOT/f.split("/",1)[1]).read_bytes(),f
            if i==1:
                assert z.read("main.pdf")==(ROOT/"paper/main.pdf").read_bytes()
                assert z.read("main.tex")==(ROOT/"paper/main.tex").read_bytes()
                for f in ["CITATION.cff","README.md","SUBMISSION_PACK.md","LICENSE"]:
                    assert z.read(f)==(ROOT/f).read_bytes()
                for line in z.read("SHA256SUMS").decode().splitlines():
                    h,f=line.split("  ",1)
                    assert hashlib.sha256(z.read(f)).hexdigest()==h
            else:
                assert {f.split("/",1)[1] for f in names}==verify_sums(ROOT/"MANIFEST.sha256")|{"MANIFEST.sha256","research/DELIVERY.sha256"}
    print("Paper, complete source archive, checksums and both frozen supplements passed")

def main():
    if not __debug__:raise RuntimeError("run with assertions enabled")
    p=argparse.ArgumentParser()
    p.add_argument("--artifacts",type=Path,default=ROOT.parent)
    p.add_argument("--require-zip",action="store_true")
    args=p.parse_args()
    subprocess.run([sys.executable,"-B",str(ROOT/"verify.py")],check=True,cwd=ROOT)
    assert verify_sums(ROOT/"SHA256SUMS")|{"SHA256SUMS"} == verify_sums(ROOT/"MANIFEST.sha256")
    entries = verify_sums(ROOT/"research/DELIVERY.sha256", ROOT)
    assert entries == verify_sums(ROOT/"MANIFEST.sha256") | {"MANIFEST.sha256"}
    for script in ("source-record/verify.py", "research/adapted/verify.py", "research/audit/check_zip.py"):
        subprocess.run([sys.executable, "-B", str(ROOT/script)], check=True, cwd=ROOT)
    paper()
    if args.require_zip:archives(args.artifacts.resolve())
    print("PASS release verification")

if __name__=="__main__":main()
