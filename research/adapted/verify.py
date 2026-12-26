"""Compare the low-memory split against the unedited archived proof."""
from pathlib import Path
from hashlib import sha256
import re

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "supplements/Closure/Wide27.lean"
EDIT = HERE / "Closure/Wide27.lean"


def verify():
    def read(p, expected):
        raw = p.read_bytes()
        if sha256(raw).hexdigest() != expected:
            raise ValueError("unexpected SHA-256 " + str(p))
        print("SHA-256", expected, p.name)
        return raw.decode("utf-8")

    base = read(BASE, "c02581e7907f07c75689f3f30e3c1871dbff341412c330270a9768326ebbe888")
    edit = read(EDIT, "7702d406c6e2dc4b8af68435cbeaae0436ab661bfff35b9e7b8d84849beb2cd6")
    for idx, k, parts in ((1557, 201715163136, 8), (1576, 201674852352, 32)):
        decl = f"def w27i{idx} : Duo where"
        theorem = f"theorem wide27i{idx} : w27i{idx}.ok 27 {k} = true := by"
        def duo(source):
            head, suffix = source.split(decl)
            data = suffix.split(f"theorem wide27i{idx}", 1)[0]
            return decl + data.removesuffix("private ")
        if duo(base) != duo(edit):
            raise ValueError(f"different input at {idx}")
        print("Identical Duo", idx, "SHA-256", sha256(duo(base).encode()).hexdigest())
        for source in (base, edit):
            if source.count(theorem) != 1:
                raise ValueError("missing or altered theorem " + theorem)
        if len(re.findall(f"^private theorem wide27i{idx}part", edit, re.M)) != parts:
            raise ValueError(f"wrong number of parts for {idx}")
        print("Identical declaration", theorem, "parts", parts)

if __name__ == "__main__":
    verify()
