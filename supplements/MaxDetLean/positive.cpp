// Controlled membership test at the record itself. Compile separately.
// Uses the independent generator and exact isomorphism comparator.
#define LIBRARY_ONLY
#include "census.cpp"
#include "compare.cpp"
int main(int argc,char**argv) {
 if(argc!=2)return 2;
 ifstream src(argv[1]);assert(src);init();
 for(int testNo=0;testNo<4;testNo++){
  string name;
  src>>n>>name;assert(n==27||n==29);delta=n==27?-1:1;c=n/4;cap=n==27?2:100;
  Z cut=n==27?198087192575LL:4429211904319LL;
  cutoff=cut*cut;
  string key;Engine worker{};
  for(int k=1;k<=n-2;k++){
   Tally table;
   worker.solve(key,k,table);
   int size=k==n-2?n:k+1;
   string target;src>>target;
   assert(src&&int(target.size())==offset(size));
   for(auto&a:target)a-=65;
   iso::n=size;iso::bytes=offset(size);
   iso::G g;g.fill(target);
   bool seen=false;
   for(auto &v:table.output){
    iso::G h;h.fill(v);
    if(h.key!=g.key)continue;
    if(iso::Match{g,h}.find()){seen=true;key=v;break;}
   }
   if(!seen){cerr<<"lost at "<<size<<" on "<<name<<endl;return 1;}
  }
  cout<<"record path passed "<<n<<" "<<name<<endl;
 }
}
