"""Pack 408 symmetric witnesses in simultaneous-permutation order."""
from pack import A, S, HERE
from hashlib import sha256
from argparse import ArgumentParser
from pathlib import Path
import polarities

PARAMETERS=(105650,74749,257670,121606)


def invariant(matrix):
    labels=[(m>>18)&1023 for m in matrix[:18]]
    incidence=[m&262143 for m in matrix[18:28]]
    colors=[[((x&y)&15).bit_count()*3+((x&y)>>4).bit_count()+9*((matrix[i]>>j)&1)
             for j,y in enumerate(labels)] for i,x in enumerate(labels)]

    def board(t):
        return [sum(((t>>colors[i][j])&1)<<j for j in A) for i in A]

    def apply(a,x):
        return sum(((z&x).bit_count()%2)<<i for i,z in enumerate(a))

    a,b,c,d=map(board,PARAMETERS)

    def score(k):
        u=incidence[k]
        y=apply(a,u)
        z=apply(b,u)
        return (y.bit_count() + 32*z.bit_count() + 1024*apply(c,z^u).bit_count() +
                32768*apply(d,y^u).bit_count())

    return tuple(sorted((score(k) for k in S),reverse=True))


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    p=ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    p.add_argument("--out",type=Path,default=HERE)
    args=p.parse_args()
    data={}
    polarities.main(data)
    reps=sorted((invariant(X),n,m,X) for n,vs in data.items() for m,X in enumerate(vs))
    assert len({t[0] for t in reps})==len(reps)==408
    lines=["import Archive29.Packed.Kernel","", "namespace Solomon4918.Symmetric", "",
           "def inputs : Table :=", "  ["]
    cols=[]
    for i in range(29):
        def pack(j):
            return sum(((a[i]>>j)&1)<<k for k,(_,_,_,a) in enumerate(reps))
        cols.append("   ["+",\n    ".join(hex(pack(j)) for j in range(29))+"]")
    lines.extend([",\n".join(cols),"  ]", "", "end Solomon4918.Symmetric", ""])
    def save(name,raw):
        path=args.out/name
        binary=raw.encode('ascii')
        if args.write:
            path.write_bytes(binary)
        elif path.read_bytes()!=binary:
            raise ValueError(str(path))
        print(name,len(binary),sha256(binary).hexdigest())
    save("SymmetryData.lean","\n".join(lines))
    save("symmetric.txt","".join(f"{i} {n} {m}\n" for i,(_,n,m,_) in enumerate(reps)))


if __name__=="__main__":
    main()
