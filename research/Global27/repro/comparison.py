"""Exercise both terminal C++ implementations on deterministic sample cores.

Every 47th row, every row with an exceptional entry, and the known
winner are used. For each input choose a maximum order-25 principal
minor by the complementary 2-by-2 minor of its exact adjugate. This
comparison is purely diagnostic and makes no coverage claim.
"""
from pathlib import Path
import sys,runpy,gzip,hashlib,itertools
from frame import frame
from local_words import parse

ROOT=Path(__file__).resolve().parents[3]

def take(i,g):
    return i%47==0 or i==2761 or any(x in (-5,7)for row in g for x in row)

def maximal(g):
    r,h,b,u,d,_=frame(g)
    w=h+12
    def k(i,j):
        return ((b>>(w*((r+i)*r+r-1-j)))%(1<<w))-(1<<h)
    _,i,j=max((k(i,i)*k(j,j)-k(i,j)**2,i,j)for i,j in itertools.combinations(range(r),2))
    return [[z for a,z in enumerate(row) if a not in (i,j)]for l,row in enumerate(g) if l not in (i,j)]

def sample():
    with gzip.open(ROOT/'order27.txt.gz','rt') as file:
        for i,line in enumerate(file):
            g,d=parse(line)
            if take(i,g):
                h=maximal(g)
                yield i, h

def main():
    out=Path(sys.argv[1])
    out.mkdir(exist_ok=False)
    rows=list(sample())
    with (out/'sample.txt').open('x') as f:
        for i,h in rows:
            print(i,*(h[a][b]for a in range(25) for b in range(a)),file=f)
    print('sample',len(rows),hashlib.sha256((out/'sample.txt').read_bytes()).hexdigest())
    for name in ['faithful','lattice']:
        s=runpy.run_path(str(Path(__file__).with_name(name+'.py')))['s']
        s=s[:s.index('int main(')]+r"""
int main(){
   n=27;base=-1;excLimit=1;I cut=198087192575LL;goal=cut*cut;
   int index;L count=0;
   while(cin>>index){
      Graph g;
      for(int i=0;i<25;i++){
         W x=0,y=0;
         for(int j=0;j<i;j++){
            int z;cin>>z;assert(cin);
            if(z==3||z==7)x|=bit(j);
            if(z==-5||z==7)y|=bit(j);
         }
         g.add(i,x,y);
      }
      g.arrange(25);Node node;node.build(g,25);node.st={};
      L emitted=0;
      auto output=[&](const Graph& h){
          cout<<index;for(int k=0;k<27;k++)cout<<" "<<h.a[k]<<","<<h.b[k];cout<<"\n";
          emitted++;
      };
      node.join(output);count+=emitted;
      cerr<<"job "<<index<<" calls "<<node.st.calls<<" square "<<emitted<<endl;
      assert(emitted);
   }
   cerr<<"emissions "<<count<<endl;
"""
        if name=='lattice':
            s+='    cerr<<"tried "<<tried<<" sieved "<<sieved<<" capped "<<capped<<endl;\n'
        s+='}\n'
        with (out/(name+'.cpp')).open('x') as file:file.write(s)
        print('sample',name,hashlib.sha256(s.encode()).hexdigest())

if __name__=='__main__':main()
