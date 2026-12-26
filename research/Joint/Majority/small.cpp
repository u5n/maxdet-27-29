#include<tuple>
// Integer pivot enumeration for a fixed set of 15 equal shifted columns.
// Read README.md for completeness, arithmetic bounds and output format.
#include<algorithm>
#include<array>
#include<cassert>
#include<cstdint>
#include<iostream>
#include<map>
#include<vector>
using namespace std;
using ll=long long;
using I=__int128;
using V=array<ll,5>;
using M=array<V,5>;
using Word=vector<ll>;
static constexpr int T=15;
static int r;
static_assert(T==15);
static constexpr int alpha[7]={-11,-7,-3,1,5,9,13};
static V chosen[30];
static M C,dual;
static ll den,all,canonical,pivots,trials,rows,nodes[30],hits,maxpool,wordcount;
static vector<V> pool,partners;
static map<Word,ll> instances;
static I deno[20],num[20];


static inline ll det3(ll p,ll q,ll u,ll v,ll x,ll y,ll z,ll b,ll c) {
 return p*(x*c-y*b)-q*(v*c-y*z)+u*(v*b-x*z);
}

static inline ll det4(M const&A,int i,int j) {
 ll b[16];int z=0;
 for(int k=0;k<5;k++)if(k!=i)for(int l=0;l<5;l++)if(l!=j)b[z++]=A[k][l];
 return b[0]*det3(b[5],b[6],b[7],b[9],b[10],b[11],b[13],b[14],b[15])
       -b[1]*det3(b[4],b[6],b[7],b[8],b[10],b[11],b[12],b[14],b[15])
       +b[2]*det3(b[4],b[5],b[7],b[8],b[9],b[11],b[12],b[13],b[15])
       -b[3]*det3(b[4],b[5],b[6],b[8],b[9],b[10],b[12],b[13],b[14]);
}
static inline I det(M const&A) {
 I result=0;
 for(int j=0;j<5;j++)result+=(j%2?-1:1)*(I)A[0][j]*det4(A,0,j);
 return result;
}
static M adj(M const&A) {
 M B{};
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)B[i][j]=((i+j)%2?-1:1)*det4(A,j,i);
 return B;
}
static inline V mul(M const&A,V const&v){V b{};for(int i=0;i<5;i++)for(int j=0;j<5;j++)b[i]+=A[i][j]*v[j];return b;}
static inline ll dot(V const&x,V const&y){ll z=0;for(int i=0;i<5;i++)z+=x[i]*y[i];return z;}
static inline M add(M A,V const&v,int t=1){for(int i=0;i<5;i++)for(int j=0;j<5;j++)A[i][j]+=t*v[i]*v[j];return A;}
static inline bool high(I u,int remaining) {
 return (den<0?-u:u)>=((I)26214400*llabs(den)*num[remaining]+deno[remaining]-1)/deno[remaining];
}
static int square(I u) {
 if(u%(256*den))return 0;
 for(int k=320;k<343;k++)if(u==(I)256*den*k*k)return k;
 return 0;
}
static ll inner(V a,V b) {
 ll w=dot(mul(dual,a),b);
 assert(w%den==0); return w/den;
}
static void output(int q) {
 vector<pair<ll,V>> groups;
 map<V,ll> scores;
 scores[C[0]]=T;
 for(int i=1;i<r;i++)scores[C[i]]++;
 for(int i=r-1;i<29-T;i++)scores[chosen[i]]++;
 for(auto e:scores)groups.push_back({-e.second,e.first});
 auto signature=[&](V a) {
    vector<pair<ll,ll>> w;
    for(const auto& g:groups)w.emplace_back(g.first,inner(g.second,a));
    sort(w.begin(),w.end());return w;
 };
 map<V,vector<pair<ll,ll>>> sig;
 for(auto g:groups)sig[g.second]=signature(g.second);
 sort(groups.begin(),groups.end(),[&](auto a,auto b){
   return tie(a.first,sig[a.second],a.second)<tie(b.first,sig[b.second],b.second);
 });
 int n=groups.size();
 Word pc;for(int i=0;i<n;i++)pc.push_back(i);
 vector<pair<int,int>> blocks;
 for(int a=0,b;a<n;a=b){
   for(b=a+1;b<n && groups[a].first==groups[b].first && sig[groups[a].second]==sig[groups[b].second];b++);
   if(b>a+1)blocks.push_back({a,b});
 }
 Word best;
 auto permutations=[&](auto self,int b)->void{
   if(b<(int)blocks.size()) {
     auto [u,v]=blocks[b];
     do{self(self,b+1);}while(next_permutation(pc.begin()+u,pc.begin()+v));
     return;
   }
   wordcount++;
   Word word={q,r,n};
   for(auto e:pc)word.push_back(-groups[e].first);
   for(int i=1;i<n;i++)for(int j=0;j<i;j++)word.push_back(inner(groups[pc[i]].second,groups[pc[j]].second));
   if(best.empty() || word<best)best=word;
 };
 permutations(permutations,0);
 instances[best]++;
}

static void dfs(M const&A,int n,int start) {
 for(int i=start;i<(int)pool.size();i++) {
   nodes[n]++;
   bool compatible=true;
   for(int j=r-1;j<n;j++) {
     ll w=dot(partners[i],chosen[j]);
     if((w-den)%(4*den) || w/den<-11 || w/den>13){compatible=false;break;}
   }
   if(!compatible)continue;
   V v=pool[i];
   M B=add(A,v);
   I u=det(B);
   if(!high(u,29-T-n-1))continue;
   chosen[n]=v;
   if(n+1==29-T) {
     int q=square(u);
     if(!q)continue;
     hits++;
     output(q);
     continue;
   }
   dfs(B,n+1,i);
 }
}

static bool least() {
 int p[5]={0,1,2,3,4};
 while(next_permutation(p+1,p+r)){
   bool stop=false;
   for(int i=0;i<r && !stop;i++)for(int j=i+1;j<r;j++){
     ll a=C[p[i]][p[j]],b=C[i][j];
     if(a<b)return false;
     if(a>b){stop=true;break;}
   }
 }
 return true;
}
static void pivot() {
 all++;
 if(!least())return;
 canonical++;
 den=(ll)det(C);
 if(!den)return;
 M A=C;
 for(auto& R:A)for(auto&e:R)e*=28;
 A=add(A,C[0],T);
 for(int j=1;j<r;j++)A=add(A,C[j]);
 if(!high(det(A),29-T-r+1))return;
 pivots++;
 dual=adj(C);
 pool.clear();partners.clear();
 for(ll v:{-3,1})for(ll x:alpha)for(ll y:alpha)for(ll z:alpha)for(int l=0;l<(r==5?7:1);l++){
   V a{v,x,y,z,(r==5?alpha[l]:0)};
   trials++;
   V b=mul(dual,a);
   if(dot(a,b)!=den)continue;
   bool ok=true;
   for(int j=1;j<r;j++)if(llabs(b[j])>llabs(den)){ok=false;break;}
   if(!ok)continue;
   if(!high(det(add(A,a)),29-T-r))continue;
   pool.push_back(a); partners.push_back(b);
 }
 rows+=pool.size();maxpool=max(maxpool,(ll)pool.size());
 dfs(A,r-1,0);
}
static void gen(int row=0,int col=1) {
 if(row==r-1){pivot();return;}
 auto plug=[&](int k){
   C[row][col]=C[col][row]=k;
   if(col+1<r)gen(row,col+1); else gen(row+1,row+2);
 };
 if(row)for(int k:alpha)plug(k);
 else for(int k:{-3,1})plug(k);
}
static void run(){
 all=canonical=pivots=trials=rows=maxpool=hits=wordcount=0;
 instances.clear();fill(nodes,nodes+30,0);
 C=M{};for(int i=0;i<5;i++)C[i][i]=1;
 gen();
 cerr<<"f "<<T<<" rank "<<r<<" raw "<<all<<" canonical "<<canonical<<" pivots "<<pivots<<" trials "<<trials<<" profiles "<<rows<<" maxpool "<<maxpool<<" leaves "<<hits<<" permutations "<<wordcount<<" unique "<<instances.size()<<"\n";
 cerr<<"node tests";for(int i=r-1;i<29-T;i++)cerr<<" "<<nodes[i];cerr<<"\n";
 for(auto& [key,count]:instances){for(auto x:key)cout<<x<<" ";cout<<count<<"\n";}
 cout<<flush;
}
int main() {
 deno[0]=num[0]=1;
 for(int i=1;i<=29-T-3;i++) {
   deno[i]=deno[i-1]*(29+T);
   num[i]=num[i-1]*(28+T);
 }
 for(r=4;r<=5;r++)run();
}
