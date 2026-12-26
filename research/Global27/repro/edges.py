"""Produce auxiliary parent and permutation hints only for the small prefix."""
from pathlib import Path
import sys,runpy,hashlib
if __name__=='__main__':
    dest=Path(sys.argv[1])
    assert not dest.exists()
    src=runpy.run_path(str(Path(__file__).with_name('faithful.py')))
    s=src['s'].split('#include <chrono>')[0]
    s=s.replace('struct Graph{','int oldindex[M];\nstruct Graph{')
    s=s.replace('  *this=g;','  copy_n(p,r,oldindex);*this=g;')
    s+=r"""
int main(int argc,char**argv){
  assert(argc==2);
  int depth=stoi(argv[1]);assert(depth>=1&&depth<=25);
  n=27;base=-1;excLimit=1;I cut=198087192575LL;goal=cut*cut;
  vector<Graph> curr(1);curr[0].add(0,0,0);
  for(int r=1;r<depth;++r){
    vector<Graph> next;
    for(auto& g:curr){
      Node nd;nd.build(g,r);nd.st={};
      cout<<r;
      for(int i=0;i<r;++i)cout<<" "<<g.a[i]<<","<<g.b[i];
      auto emit=[&](W a,W b,I){
        Graph q=g;q.add(r,a,b);q.arrange(r+1);next.push_back(q);
        cout<<" "<<a<<","<<b<<",";
        for(int j=0;j<=r;++j)cout<<char('a'+oldindex[j]);
      };
      nd.extend(0,n,0,0,1-nd.exc,emit);
      cout<<"\n";
    }
    sort(next.begin(),next.end());next.erase(unique(next.begin(),next.end()),next.end());
    cerr<<"order "<<r+1<<" parents "<<curr.size()<<" next "<<next.size()<<endl;
    curr.swap(next);
  }
}
"""
    with open(dest,'x') as f:f.write(s)
    print('Prefix C++ SHA256',hashlib.sha256(s.encode()).hexdigest())

def word(r,v):
    a,b=map(int,v[:2])
    return [-1+4*(2 if a>>j&1 and b>>j&1 else 1 if a>>j&1 else -1 if b>>j&1 else 0)
        for j in range(r)]

def parsed(s):
    r,*items=s.split()
    r=int(r); g=[]
    for i,v in enumerate(items[:r]):
        row=word(r,v.split(','));assert row[i]==3;row[i]=27;g.append(row)
    e=[]
    for q in items[r:]:
        a,b,pi=q.split(',')
        x=word(r,[a,b])
        h=[row+[z]for row,z in zip(g,x)]+[x+[27]]
        perm=[ord(c)-97 for c in pi]
        assert sorted(perm)==list(range(r+1))
        e.append((x,perm,[[h[i][j]for j in perm] for i in perm]))
    return g,e
