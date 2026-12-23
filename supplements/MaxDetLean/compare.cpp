// Compare two sets of triangles modulo simultaneous permutation.
// Hashes are only for indexing. A result requires every edge to match.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <cassert>
#include <string>
#include <vector>
#include <set>
#include <zlib.h>
using namespace std;
namespace iso {
constexpr int M=29;
int n,bytes,base;
using L=uint64_t;
using Codes=array<L,M>;
using Small=array<uint8_t,M>;
struct G{
 Small a[M]{};
 Codes colors{};
 L key;
 void fill(const string&s){
  assert(int(s.size())==bytes);
  for(int i=0,k=0;i<n;i++)for(int j=0;j<i;j++){
   assert(3<=s[k]&&s[k]<=16);a[i][j]=a[j][i]=s[k++];
  }
  colors.fill(0);
  for(int k=0;k<5;k++){
   Codes f{};
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    L h=colors[j]+a[i][j]*0x9e3779b97f4a7c15ULL;
    h=(h^(h>>28))*0xbf58476d1ce4e5b9ULL;
    f[i]+=h^(h>>33);
   }
   colors=f;
  }
  key=0;for(int i=0;i<n;i++)key+=colors[i]*colors[i];
 }
 bool twins(int i,int j)const{
  for(int k=0;k<n;k++)if(k!=i&&k!=j&&a[i][k]!=a[j][k])return false;
  return true;
 }
};
struct Entry{L key;int side,id;bool operator<(const Entry&o)const{
 if(key!=o.key)return key<o.key;
 if(side!=o.side)return side<o.side;
 return id<o.id;
}};
struct Match{
 const G &x,&y;
 Small perm{};
 bool extend(int m,const array<unsigned,M>&allowed){
  if(m==0)return true;
  int j=-1,k=31;
  for(int i=0;i<n;i++)if(allowed[i]&&popcount(allowed[i])<k){j=i;k=popcount(allowed[i]);}
  assert(j>=0);
  unsigned S=allowed[j];
  while(S){
   unsigned t=countr_zero(S);
   perm[j]=t;
   bool ok=true;auto next=allowed;next[j]=0;
   for(int i=0;i<n&&ok;i++)if(next[i]){
    for(unsigned r=next[i];r;r&=r-1){
     int q=countr_zero(r);
     if(y.a[t][q]!=x.a[j][i])next[i]&=~(1u<<q);
    }
    ok=next[i]!=0;
   }
   if(ok&&extend(m-1,next))return true;
   S&=S-1;
   for(unsigned r=S;r;r&=r-1)if(y.twins(t,countr_zero(r)))S&=~(r&-r);
  }
  return false;
 }
 bool find(){
  array<unsigned,M> b{};
  for(int i=0;i<n;i++){
   for(int j=0;j<n;j++)if(x.colors[i]==y.colors[j])b[i]|=1u<<j;
   if(!b[i])return false;
  }
  if(!extend(n,b))return false;
  unsigned t=0;
  for(int i=0;i<n;i++){
   t|=1u<<perm[i];
   for(int j=0;j<n;j++)assert(x.a[i][j]==y.a[perm[i]][perm[j]]);
  }
  assert(popcount(t)==n);return true;
 }
};
vector<string> inputs[2];
vector<Entry> buckets;
struct Map{int ref=-1;Small p{};};
vector<Map> images[2];
int compare_files(int argc,char**argv){
 if(argc!=5){cerr<<"usage: compare n published.txt.gz fresh.bin mapping\n";return 2;}
 n=stoi(argv[1]);assert(n==27||n==29);
 base=n==27?-1:1;bytes=n*(n-1)/2;
 string s(bytes,' ');
 gzFile f=gzopen(argv[2],"rb");assert(f);
 char buf[4096];set<string> values;
 while(gzgets(f,buf,sizeof buf)){
  char *p=buf;
  while(*p>='0'&&*p<='9')p++;
  values.insert(string(buf,p));
  for(int i=0;i<bytes;i++){
   assert(*p==' ');p++;
   bool neg=*p=='-';p+=neg;int z=0;
   assert('0'<=*p&&*p<='9');
   while(*p>='0'&&*p<='9')z=z*10+*p++-'0';
   if(neg)z=-z;
   assert((z-base)%4==0&&abs(z)<n);
   s[i]=10+(z-base)/4;
  }
  assert(*p=='\n'||*p=='\r');inputs[0].push_back(s);
 }
 assert(gzeof(f));int result=gzclose(f);assert(result==Z_OK);
 ifstream fresh(argv[3],ios::binary);assert(fresh);
 while(fresh.read(s.data(),bytes))inputs[1].push_back(s);
 assert(fresh.eof()&&fresh.gcount()==0);
 for(int k=0;k<2;k++){
  int size=inputs[k].size();assert(size);
  images[k].resize(size);
  int pos=buckets.size();buckets.resize(pos+size);
  #pragma omp parallel for
  for(int i=0;i<size;i++){G g;g.fill(inputs[k][i]);buckets[pos+i]={g.key,k,i};}
 }
 sort(buckets.begin(),buckets.end());
 cout<<"order "<<n<<" reference "<<inputs[0].size()<<" new "<<inputs[1].size()<<" determinant values "<<values.size()<<endl;
 vector<int> edges{0};
 for(int j=1;j<int(buckets.size());j++)if(buckets[j].key!=buckets[j-1].key)edges.push_back(j);
 edges.push_back(buckets.size());
 int classes=0,miss0=0,miss1=0;
 #pragma omp parallel for schedule(dynamic,64) reduction(+:classes,miss0,miss1)
 for(int i=0;i<int(edges.size())-1;i++){
  struct Rep{G graph;int at[2]={-1,-1};};
  vector<Rep> reps;
  for(int k=edges[i];k<edges[i+1];k++){
   auto [key,t,id]=buckets[k];G g;g.fill(inputs[t][id]);
   bool found=false;
   for(auto&r:reps){
    Match m{g,r.graph};
    if(m.find()){
     if(r.at[t]<0)r.at[t]=id;
     found=true;break;
    }
   }
   if(!found){reps.push_back(Rep{g});reps.back().at[t]=id;}
  }
  for(auto&r:reps){
   classes++;miss0+=r.at[0]<0;miss1+=r.at[1]<0;
  }
  for(int k=edges[i];k<edges[i+1];k++){
   auto [key,t,id]=buckets[k];G g;g.fill(inputs[t][id]);
   for(auto&r:reps)if(r.at[1-t]>=0){
    int z=r.at[1-t];G h;h.fill(inputs[1-t][z]);Match m{g,h};
    if(m.find()){images[t][id]={z,m.perm};break;}
   }
  }
 }
 cout<<"isomorphism classes in union "<<classes<<" missing from reference "<<miss0<<" missing from new "<<miss1<<endl;
 if(miss0||miss1){
  for(int k=0;k<2;k++)for(int i=0;i<int(images[k].size());i++)if(images[k][i].ref<0){cerr<<"unmatched side "<<k<<" index "<<i<<endl;break;}
  return 1;
 }
 ofstream out(argv[4],ios::binary);
 for(int k=0;k<2;k++)for(const auto&m:images[k]){
  assert(m.ref>=0);
  for(int j=0;j<4;j++)out.put(char(m.ref>>(8*j)));
  out.write((const char*)m.p.data(),n);
 }
 out.close();assert(out);
 cout<<"PASS bidirectional permutation maps"<<endl;
 return 0;
}
}
#ifndef LIBRARY_ONLY
int main(int argc,char**argv){return iso::compare_files(argc,argv);}
#endif
