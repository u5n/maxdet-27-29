// Heuristic lower-bound experiment. Never used for pruning.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using I=__int128_t;
using L=int64_t;
using Row=array<L,29>;
struct Trial{
 int n;Row a[29]{},w[29]{}; L d;
 L quot(I u,L v){assert(v&&u%v==0&&u/v>-(I(1)<<55)&&u/v<(I(1)<<55));return L(u/v);}
 bool init(){
  Row v[29]{};
  for(int i=0;i<n;i++){v[i]=a[i];w[i].fill(0);w[i][i]=2;}
  d=2;
  for(int i=0;i<n;i++){
   int k=i;while(k<n&&!v[k][i])k++;
   if(k==n)return false;
   swap(v[i],v[k]);swap(w[i],w[k]);L p=v[i][i];
   for(int j=0;j<n;j++)if(i!=j){
    L b=v[j][i];
    for(int l=0;l<n;l++){
     v[j][l]=quot(I(p)*v[j][l]-I(b)*v[i][l],d);
     w[j][l]=quot(I(p)*w[j][l]-I(b)*w[i][l],d);
    }
   }
   d=p;
  }
  return true;
 }
 bool flip(int i,int j){
  L x=a[i][j],e=d-x*w[j][i]; if(!e)return false;
  Row r=w[j],c{};for(int k=0;k<n;k++)c[k]=w[k][i];
  for(int k=0;k<n;k++)for(int l=0;l<n;l++)
   w[k][l]=quot(I(e)*w[k][l]+I(x)*c[k]*r[l],d);
  d=e;a[i][j]=-x;return true;
 }
 void improve(mt19937_64 &rng){
  for(int step=0;step<600;step++){
   L best=abs(d);int bi=-1,bj=-1,count=0;
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    L z=abs(d-a[i][j]*w[j][i]);
    if(z>best){best=z;bi=i;bj=j;count=1;}
    else if(z==best&&bi>=0&&rng()%++count==0){bi=i;bj=j;}
   }
   if(bi<0)break;
   bool ok=flip(bi,bj);assert(ok&&abs(d)==best);
  }
 }
 void dump(ostream& o)const{
  o<<n<<" "<<abs(d)<<"\n";
  for(int i=0;i<n;i++){for(int j=0;j<n;j++)o<<(a[i][j]>0?'+':'-');o<<"\n";}
 }
};
int main(int argc,char**argv){
 assert(argc==5);ifstream f(argv[1]);ofstream o(argv[2]);int rounds=stoi(argv[3]);omp_set_num_threads(stoi(argv[4]));
 assert(f&&o);int n;string kind;
 while(f>>kind>>n){
  Trial seed;seed.n=n;
  for(int i=0;i<n;i++){
   string row;f>>row;assert(int(row.size())==n);
   for(int j=0;j<n;j++)seed.a[i][j]=row[j]=='+'?1:-1;
  }
  assert(seed.init());
  vector<Trial> results(rounds);
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<rounds;t++){
   mt19937_64 rng(59127+t);
   Trial a=seed;
   if(kind=="random"){
    do{for(int i=0;i<n;i++)for(int j=0;j<n;j++)a.a[i][j]=rng()%2?1:-1;}while(!a.init());
   }
   for(int s=0;s<1+t%24;s++){int i=rng()%n,j=rng()%n;a.flip(i,j);}
   a.improve(rng);
   for(int k=0;k<9;k++){
    Trial b=a;
    for(int s=0;s<2+k%6;s++){int i=rng()%n,j=rng()%n;b.flip(i,j);}
    b.improve(rng);if(abs(b.d)>=abs(a.d))a=b;
   }
   results[t]=a;
  }
  auto best=*max_element(results.begin(),results.end(),[](auto& a,auto& b){return abs(a.d)<abs(b.d);});
  L before=abs(best.d);assert(best.init()&&abs(best.d)==before);
  cout<<n<<" "<<kind<<" "<<rounds<<" "<<abs(seed.d)<<" "<<before<<endl;best.dump(o);
 }
}
