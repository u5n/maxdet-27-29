"""Build a diagnostic variant of the order-27 reference computation.

Keep every high square, even when an optional local symbol disqualifies it.
This program is for obtaining inputs. The C++ execution is not a Lean proof.
"""
from pathlib import Path
import hashlib
import sys

src = Path(__file__).resolve().parents[3]/'tree.cpp'
base = src.read_bytes()
print('upstream tree.cpp SHA256',hashlib.sha256(base).hexdigest())
text = base.decode()
head = text[:text.index('int main(')]
assert head.count('e<=ceiling && local(e)')==1
head = head.replace('e<=ceiling && local(e)','e<=ceiling')
driver = r"""
#include <chrono>
#include <set>
struct Compact{
 W a[27]{},ex=0;
 Compact()=default;
 Compact(const Graph&g,int r){
   for(int i=0;i<r;i++){
     a[i]=g.a[i];
     if(g.b[i])ex|=bit(i);
   }
   assert(ex==0||popcount(ex)==2);
 }
 Graph restore(int r)const{
   Graph g;
   copy_n(a,r,g.a);
   for(W x=ex;x;x&=x-1)g.b[countr_zero(x)]=ex^bit(countr_zero(x));
   return g;
 }
 auto operator<=>(const Compact&)const=default;
};
using Pool=vector<Compact>;
struct Sum{L calls=0,hit=0,pass=0,full=0,starts=0,targets=0;};
Sum sums[28];set<Compact> terminal;
chrono::steady_clock::time_point start;
double seconds(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void walk(const Pool& A,size_t off,size_t end,int r){
   assert(1<=r&&r<=25&&off<end);
   vector<Compact> out;
   Sum &z=sums[r];
   z.starts+=end-off;
   Node node;
   for(size_t k=off;k<end;k++){
      Graph g=A[k].restore(r);node.build(g,r);node.st={};
      if(r==25){
         auto emit=[&](const Graph&u){terminal.insert(Compact(u,27));};
         node.join(emit);
      }else{
         auto emit=[&](W a,W b,I){Graph h=g;h.add(r,a,b);h.arrange(r+1);out.emplace_back(h,r+1);};
         node.extend(0,n,0,0,1-node.exc,emit);
      }
      z.calls+=node.st.calls;z.hit+=node.st.hit;z.pass+=node.st.passed;z.full+=node.st.full;
   }
   if(r==25)return;
   sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
   z.targets+=out.size();
   if(r<=21)cout<<"prefix "<<r+1<<" "<<z.starts<<" "<<z.calls<<" "<<z.hit<<" "<<z.pass<<" "<<z.targets<<" "<<seconds()<<endl;
   // A cap on the size of individual batches, not on the search.
   size_t batch=r+1<=22?2000000:(r+1==23?75000:(r+1==24?75000:125000));
   for(size_t i=0;i<out.size();i+=batch){
       walk(out,i,min(i+batch,out.size()),r+1);
       if(r==22)cout<<"batch "<<i<<" of "<<out.size()<<" squares "<<terminal.size()<<" "<<seconds()<<endl;
   }
}
int main(int argc,char**argv){
  assert(argc==2);start=chrono::steady_clock::now();
  n=27;base=-1;excLimit=1;I cut=198087192575LL;goal=cut*cut;
  Graph init;init.add(0,0,0);
  cout<<"order 27, inclusive witness threshold, at most one exceptional edge, NO local filtering"<<endl;
  walk(Pool{Compact(init,1)},0,1,1);
  cout<<"level input calls high greedy square batch_unique"<<endl;
  for(int r=1;r<=25;r++){
    auto o=sums[r];
    cout<<(r==25?27:r+1)<<" "<<o.starts<<" "<<o.calls<<" "<<o.hit<<" "<<o.pass<<" "<<o.full<<" "<<(r==25?terminal.size():o.targets)<<endl;
  }
  ofstream f(argv[1]);assert(f);
  for(auto &u:terminal){
    Graph g=u.restore(27);Node node;node.build(g,27);
    f<<decimal(node.d[27]);
    for(int i=1;i<27;i++)for(int j=0;j<i;j++)f<<' '<<-1+4*g.t(i,j);
    f<<'\n';
  }
  f.close();assert(f);cout<<"DONE "<<terminal.size()<<" "<<seconds()<<endl;
}
"""
source=head+driver
if __name__=='__main__':
    with open(sys.argv[1],'x') as f:f.write(source)
