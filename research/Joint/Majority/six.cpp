// Integer pivot enumeration for a fixed set of 15 equal shifted columns.
// Read README.md for completeness, arithmetic bounds and output format.
#include<tuple>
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
using V=array<ll,6>;
using M=array<V,6>;
using Word=vector<ll>;
static constexpr int T=15, r=6;
static_assert(T==15);
#ifdef ALTERNATE
static constexpr bool reverse_order=true;
#else
static constexpr bool reverse_order=false;
#endif
// The lower triangular word is read in row order, starting below the first diagonal.
static bool smaller(ll a,ll b){return reverse_order ? a>b : a<b;}

static constexpr int alpha[7]={-11,-7,-3,1,5,9,13};
static V chosen[30];
static M C,dual;
static ll den,all,canonical,pivots,trials,rows,nodes[30],hits,maxpool,wordcount;
static vector<V> pool,partners;
static map<Word,ll> instances;
static I deno[20],num[20];


template<int N> inline I subdet(M const&A,int rows,int columns) {
 if constexpr (N==1) return A[__builtin_ctz(rows)][__builtin_ctz(columns)];
 else {
  int i=__builtin_ctz(rows);
  int rr=rows & (rows-1);
  I result=0;
  int sign=1;
  for(int cols=columns;cols;cols&=(cols-1)) {
   int j=__builtin_ctz(cols);
   if(A[i][j])result+=sign*A[i][j]*subdet<N-1>(A,rr,columns^(1<<j));
   sign=-sign;
  }
  return result;
 }
}
// Two exact determinant evaluations. The second accumulates all column
// choices for successive rows instead of expanding recursively by minors.
static inline I det(M const&A) {
 if(!reverse_order)return subdet<6>(A,63,63);
 I values[64]={1};
 for(int used=0;used<63;used++){
   if(!values[used])continue;
   int i=__builtin_popcount(used);
   for(int j=0;j<6;j++){
     int bit=1<<j;
     if(used&bit)continue;
     I term=values[used]*A[i][j];
     values[used+bit]+=__builtin_parity(used>>(j+1)) ? -term : term;
   }
 }
 return values[63];
}
static M adj(M const&A) {
 M B{};
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)B[i][j]=((i+j)%2?-1:1)*(ll)subdet<5>(A,63^(1<<j),63^(1<<i));
 return B;
}
static inline V mul(M const&A,V const&v){V b{};for(int i=0;i<6;i++)for(int j=0;j<6;j++)b[i]+=A[i][j]*v[j];return b;}
static inline ll dot(V const&x,V const&y){ll z=0;for(int i=0;i<6;i++)z+=x[i]*y[i];return z;}
static inline M add(M A,V const&v,int t=1){for(int i=0;i<6;i++)for(int j=0;j<6;j++)A[i][j]+=t*v[i]*v[j];return A;}
static inline bool high(I u,int remaining) {
 return (den<0?-u:u)>=((I)734003200*llabs(den)*num[remaining]+deno[remaining]-1)/deno[remaining];
}
static int square(I u) {
 if(u%(7168*den))return 0;
 for(int k=320;k<343;k++)if(u==(I)7168*den*k*k)return k;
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

static bool least(M const&B) {
 int p[6]={0,1,2,3,4,5};
 do{
   bool stop=false;
   for(int j=1;j<r && !stop;j++)for(int i=0;i<j;i++){
     ll a=B[p[i]][p[j]],b=C[i][j];
     if(smaller(a,b))return false;
     if(smaller(b,a)){stop=true;break;}
   }
 }while(next_permutation(p+1,p+r));
 return true;
}
static void pivot() {
 all++;
 if(!least(C))return;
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
 for(ll v:{-3,1})for(ll x:alpha)for(ll y:alpha)for(ll z:alpha)for(ll l:alpha){
   V t{v,x,y,z,l,0};
   V w=mul(dual,t);ll first=dot(w,t)-den;
   for(ll m:alpha){
   if(first+2*m*w[5]+m*m*dual[5][5])continue;
   V a{v,x,y,z,l,m};
   trials++;
   V b=mul(dual,a);
   assert(dot(a,b)==den);
   bool ok=true;
   for(int j=1;j<r;j++)if(llabs(b[j])>llabs(den)){ok=false;break;}
   if(!ok)continue;
   if(!high(det(add(A,a)),29-T-r))continue;
   for(int j=1;j<r;j++)if(llabs(b[j])==llabs(den)) {
     M B=C;
     for(int k=0;k<r;k++)if(k!=j)B[j][k]=B[k][j]=a[k];
     if(!least(B)){ ok=false;break; }
   }
   if(!ok)continue;
   pool.push_back(a); partners.push_back(b);
   }
 }
 rows+=pool.size();maxpool=max(maxpool,(ll)pool.size());
 dfs(A,r-1,0);
}
static ll generated[8]={};
static inline ll price(ll x) {return (x*x-1)/8;}
static bool possible(int c) {
 M D{};
 for(int i=0;i<=c;i++)for(int j=0;j<=c;j++)D[i][j]=C[i][j]*(j==0?T:1)+(i==j?28:0);
 for(int i=c+1;i<6;i++)D[i][i]=28;
 return det(D)*deno[29-T-c]>=(I)734003200*num[29-T-c];
}
static void gen(int col=1,int row=0,int cost=0){
 if(col==6){pivot();return;}
 auto plug=[&](int k){
   ll energy=cost+(row?1:T)*price(k);
   if(!reverse_order && energy>64)return;
   C[row][col]=C[col][row]=k;
   if(row+1<col){gen(col,row+1,(int)energy);return;}
   for(int j=1;j<col;j++) {
     for(int i=0;i<j;i++) {
       if(smaller(C[i][col],C[i][j]))return;
       if(smaller(C[i][j],C[i][col]))break;
     }
   }
   if(!possible(col))return;
   generated[col]++;
   gen(col+1,0,(int)energy);
 };
 if(row)for(int k:alpha)plug(k);
 else for(int k:{-3,1})plug(k);
}
static void run(){
 all=canonical=pivots=trials=rows=maxpool=hits=wordcount=0;
 instances.clear();fill(nodes,nodes+30,0);
 C=M{};for(int i=0;i<6;i++)C[i][i]=1;
 gen();
 cerr<<"f "<<T<<" rank "<<r<<" raw "<<all<<" canonical "<<canonical<<" pivots "<<pivots<<" trials "<<trials<<" profiles "<<rows<<" maxpool "<<maxpool<<" leaves "<<hits<<" permutations "<<wordcount<<" unique "<<instances.size()<<"\n";
 cerr<<"node tests";for(int i=r-1;i<29-T;i++)cerr<<" "<<nodes[i];cerr<<"\n";
 for(auto& [key,count]:instances){for(auto x:key)cout<<x<<" ";cout<<count<<"\n";}
 cout<<flush;
}
int main() {
 deno[0]=num[0]=1;
 for(int i=1;i<=29-T-1;i++) {
   deno[i]=deno[i-1]*(29+T);
   num[i]=num[i-1]*(28+T);
 }
 run();
 cerr<<"prefixes";
 for(auto n:generated)cerr<<" "<<n;
 cerr<<"\n";
}
