// Independent sign-column obstruction for a square Gram determinant.
// No leaf is discarded on failure of a sufficient test for realization.
#include "minor.hpp"
#include <sstream>
using V=array<int,M>;
struct Col{ V s; array<I,M> w; };
#include <map>
#include <set>
#include <utility>
// For a full generated list, both Gram matrices must occur, up to permutation.
// Column x in position j satisfies x^t G^h x = (H^(h+1))[j,j].
using Flag=array<int64_t,3>;
using Key=array<int64_t,4>;
struct Peer{ vector<Flag> flags; };
map<Key,vector<Peer>> indexByTrace;
bool dual=false;
struct Summary{
 int64_t square[M][M]{};
 Key key{};Peer peer;
 void compute(const int (&A)[M][M],L root){
  key[0]=root;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int h=0;h<n;h++)
    square[i][j]+=A[i][h]*A[h][j];
  for(int i=0;i<n;i++){
   Flag f{square[i][i],0,0};
   for(int j=0;j<n;j++){f[1]+=square[i][j]*A[i][j];f[2]+=square[i][j]*square[i][j];}
   for(int j=0;j<3;j++)key[j+1]+=f[j];
   peer.flags.push_back(f);
  }
  sort(peer.flags.begin(),peer.flags.end());
 }
};
struct Audit{
 int m,head[M],size[M],idx[M],G[M][M],T[M][M];
 I K[M][M],B[M][M],c[M],d; L k;
 vector<Col> good;
 void prepare(){
  // Independently reconstruct 4d G^(-1), then multiply it out.
  I u=4;Div div;
  for(int i=0;i<n;i++){
   div.init(u);
   I v=u*n;
   for(int j=0;j<i;j++){
    I b=0;
    for(int h=0;h<i;h++)b+=K[j][h]*G[i][h];
    assert(b%4==0);K[i][j]=K[j][i]=-b/4;v+=K[i][j]*G[i][j];
   }
   assert(v>0 && v%4==0);v/=4;
   for(int j=0;j<i;j++)for(int h=0;h<=j;h++)
    K[h][j]=K[j][h]=div.det(v,K[j][h],-K[i][j],K[i][h]);
   K[i][i]=u;u=v;
  }
  assert(u==d);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   I t=0;for(int h=0;h<n;h++)t+=G[i][h]*K[h][j];
   assert(t==(i==j?4*d:0));
  }
  m=0;int b=n-(n%4==3?3:1);
  for(int i=0;i<n;i++){
   int p=0;
   for(;p<m;p++){
    int j=head[p];bool eq=true;
    for(int l=0;l<n;l++)if(n==29 ? (l!=i&&l!=j&&G[i][l]!=G[j][l]) : G[i][l]-b*(i==l)!=G[j][l]-b*(j==l))eq=false;
    if(eq)break;
   }
   if(p==m){head[m++]=i;size[p]=0;c[p]=0;}
   else c[p]=K[i][i]-K[i][head[p]];
   size[p]++;idx[i]=p;
  }
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){
   T[i][j]=0;B[i][j]=K[head[i]][head[j]]-(i==j?c[i]:0);
  }
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   T[idx[i]][idx[j]]+=G[i][j];
   assert(K[i][j]==B[idx[i]][idx[j]]+(i==j?c[idx[i]]:0));
  }
 }
 L mod(I a)const{I t=a%I(2*k);return L(t<0?t+2*k:t);}
 void collect(const V& s){
  Col col{};col.s=s;I q=0;
  for(int i=0;i<m;i++){
   I v=0;for(int j=0;j<m;j++)v+=B[i][j]*s[j];
   if((s[i]>-size[i]&&mod(v+c[i]))||(s[i]<size[i]&&mod(v-c[i])))return;
   q+=s[i]*v+c[i]*size[i];col.w[i]=v;
  }
  if(q!=4*d)return;
  for(int i=0;i<m;i++)if(s[i]){
   if(s[i]<0)for(int j=0;j<m;j++){col.s[j]=-col.s[j];col.w[j]=-col.w[j];}
   break;
  }
  good.push_back(col);
 }
 void columns(){
  int h=0;L least=k+1;
  for(int i=0;i<m;i++){
   L g=k;for(int j=0;j<m;j++)g=gcd(g,mod(B[i][j]));
   if(g<least){least=g;h=i;}
  }
  // Choose a positive coordinate in class h by overall sign and permutation.
  vector<int> a,b;L na=1,nb=1;
  vector<int> p(m);iota(p.begin(),p.end(),0);
  sort(p.begin(),p.end(),[&](int i,int j){return size[i]>size[j];});
  for(int i:p){int f=size[i]+1-(i==h);if(na<nb)a.push_back(i),na*=f;else b.push_back(i),nb*=f;}
  struct Half{L key;V s;int link;};vector<Half> list;list.reserve(na);
  vector<int> heads(bit_ceil(2*na),-1);
  V s{};
  auto hash=[&](L x){return (x*11400714819323198485ULL)>>(64-countr_zero(heads.size()));};
  auto generate=[&](auto&& self,const vector<int>& part,int u,I val,bool left)->void{
   if(u<int(part.size())){
    int i=part[u];
    for(int j=-size[i]+2*(i==h);j<=size[i];j+=2){s[i]=j;self(self,part,u+1,val+B[h][i]*j,left);}
    return;
   }
   if(left){
    L x=mod(val);int &v=heads[hash(x)];
    list.push_back({x,s,v});v=int(list.size())-1;
   }else{
    L x=mod(-c[h]-val);
    for(int j=heads[hash(x)];j>=0;j=list[j].link)if(list[j].key==x){
     for(int i:a)s[i]=list[j].s[i];
     collect(s);
    }
   }
  };
  generate(generate,a,0,0,true);generate(generate,b,0,0,false);
  sort(good.begin(),good.end(),[](auto& u,auto& v){return u.s<v.s;});
  good.erase(unique(good.begin(),good.end(),[](auto& u,auto& v){return u.s==v.s;}),good.end());
 }
 bool compatible(const Col& a,const Col& b){
  I lo=0,hi=0,step=0;
  for(int i=0;i<m;i++){
   lo+=a.w[i]*b.s[i];hi+=a.w[i]*b.s[i];
   if(c[i]){
    assert(c[i]>0); I h=4*c[i];while(h){I t=step%h;step=h;h=t;}
    lo+=c[i]*(abs(a.s[i]+b.s[i])-size[i]);
    hi+=c[i]*(size[i]-abs(a.s[i]-b.s[i]));
   }
  }
  return lo<=0&&hi>=0&&(!step || lo%step==0);
 }
 // Necessary projected moment identities over a prime field.
 bool span(const vector<int>& ids,int p,int selected=-1){
  int dim=1+m*(m+1)/2;
  vector<vector<int>> basis(dim);vector<int> v(dim);
  auto reduce=[&](){
   for(int &x:v)x=(x%p+p)%p;
   for(int i=0;i<dim;i++)if(int s=v[i]){
    auto &b=basis[i];
    if(b.empty()){
     int t=1;while(t*s%p!=1)++t;
     for(int &x:v)x=x*t%p;
     b=v;return false;
    }
    for(int j=i;j<dim;j++)v[j]=(v[j]+(p-s)*b[j])%p;
   }
   return true;
  };
  for(int h:ids){
   auto& s=good[h].s;v[0]=1;int l=1;
   for(int i=0;i<m;i++)for(int j=0;j<=i;j++)v[l++]=s[i]*s[j];
   reduce();
  }
  v[0]=n-(selected>=0);int l=1;
  for(int i=0;i<m;i++)for(int j=0;j<=i;j++)
   v[l++]=T[i][j]-(selected>=0?good[selected].s[i]*good[selected].s[j]:0);
  return reduce();
 }
 bool moments(){
  Summary a;a.compute(G,k);
  auto &options=as_const(indexByTrace).at(a.key);
  vector<Flag> flags;
  for(auto &col:good){
   int x[M],j=0;
   for(int i=0;i<m;i++){
    int v=(size[i]+col.s[i])/2;
    for(int h=0;h<n;h++)if(idx[h]==i)x[h]=(v-->0?1:-1);
   }
   Flag f{};
   int y[M]{};
   for(int i=0;i<n;i++){
    for(int j=0;j<n;j++)y[i]+=G[i][j]*x[j];
    f[0]+=x[i]*y[i]; f[1]+=y[i]*y[i];
   }
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)f[2]+=int64_t(y[i])*G[i][j]*y[j];
   flags.push_back(f);
  }
  set<Flag> valid,found(flags.begin(),flags.end());
  for(const auto &o:options){
   bool ok=true;
   for(const auto &f:o.flags)if(!found.count(f)){ok=false;break;}
   if(ok)valid.insert(o.flags.begin(),o.flags.end());
  }
  size_t z=0;
  for(size_t j=0;j<flags.size();j++)if(valid.count(flags[j]))good[z++]=good[j];
  good.resize(z);return z>0;
 }
 string decide(){
  prepare();columns(); if(good.empty())return "norm";
  if(dual&&!moments())return "moment";
  if(good.size()>2000)return "live";
  vector<int> ids(good.size());iota(ids.begin(),ids.end(),0);
  if(!span(ids,31)||!span(ids,101))return "span";
  while(true){
   vector<int> kept;
   for(int i:ids){
    vector<int> e;for(int j:ids)if(compatible(good[i],good[j]))e.push_back(j);
    if(!e.empty()&&span(e,31,i)&&span(e,101,i))kept.push_back(i);
   }
   if(kept.empty())return "orth";
   if(kept.size()==ids.size())return "live";
   ids.swap(kept);
   if(!span(ids,31))return "orth";
  }
 }
 string read(const string& line,bool registerOnly=false){
  istringstream in(line);string D;in>>D;d=0;
  for(char ch:D){assert(ch>='0'&&ch<='9');d=d*10+(ch-'0');}
  assert(d>0 && d<(I(1)<<90));
  I a=0,b=I(1)<<45;
  while(b-a>1){I q=(a+b)/2;if(q*q<=d)a=q;else b=q;}
  assert(a*a==d); k=L(a);
  for(int i=0;i<n;i++){
   G[i][i]=n;
   for(int j=0;j<i;j++){in>>G[i][j];assert(in&&abs(G[i][j])<n);G[j][i]=G[i][j];}
  }
  string tail;assert(!(in>>tail));
  if(registerOnly){Summary a;a.compute(G,k);indexByTrace[a.key].push_back(move(a.peer));return "";}
  string ans=decide();return ans+" "+to_string(good.size());
 }
};
int main(int argc,char**argv){
 assert(argc==4||argc==5);dual=argc==5;n=stoi(argv[1]);assert(n>2&&n<=29);omp_set_num_threads(stoi(argv[2]));
 ifstream f(argv[3]);assert(f);
 vector<string> lines;string s;
 while(getline(f,s))lines.push_back(s);
 if(dual)for(auto& s:lines){Audit a;a.read(s,true);}
 vector<string> out(lines.size());
 #pragma omp parallel for schedule(dynamic,4)
 for(long long i=0;i<(long long)lines.size();i++){Audit a;out[i]=a.read(lines[i]);}
 for(size_t i=0;i<out.size();i++)cout<<i<<' '<<out[i]<<'\n';
}
