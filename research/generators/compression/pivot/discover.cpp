#include<array>
#include<vector>
#include<algorithm>
#include<cstdint>
#include<iostream>
#include<cassert>
using namespace std;
#define MAXIMAL 0
#define SORT 0
#define CANON 0
#define INTEGRAL 0
using ll=long long; using I=__int128;
using V=array<ll,4>; using M=array<V,4>;
ll det3(M const&A,int i,int j){
 ll b[9];int z=0;
 for(int k=0;k<4;k++)if(k!=i)for(int l=0;l<4;l++)if(l!=j)b[z++]=A[k][l];
 return b[0]*(b[4]*b[8]-b[5]*b[7])-b[1]*(b[3]*b[8]-b[5]*b[6])+b[2]*(b[3]*b[7]-b[4]*b[6]);
}
ll det(M const&A){return A[0][0]*det3(A,0,0)-A[0][1]*det3(A,0,1)+A[0][2]*det3(A,0,2)-A[0][3]*det3(A,0,3);}
M adj(M const&A){M B;for(int i=0;i<4;i++)for(int j=0;j<4;j++)B[i][j]=((i+j)%2?-1:1)*det3(A,i,j);return B;}
V mul(M const&A,V const&v){V b{};for(int i=0;i<4;i++)for(int j=0;j<4;j++)b[i]+=A[i][j]*v[j];return b;}
ll dot(V const&x,V const&y){ll z=0;for(int i=0;i<4;i++)z+=x[i]*y[i];return z;}
M add(M A,V const&v,int t=1){for(int i=0;i<4;i++)for(int j=0;j<4;j++)A[i][j]+=t*v[i]*v[j];return A;}
constexpr int T=21;
ll ct[10][5],pivs,trials,ok,zcount,zmax,steps[10],sq,good;
ll den;int r;
M C,invC;
vector<V> zlist;
V taken[10];
int overlap[10];
bool hi(ll u,int n){
 I a=u*(den<0?-1:1),b=llabs(den)*26214400LL;a*=28;for(int i=n;i<8;i++){a*=200;b*=196;}
 return a>=b;
}
bool square(ll u){
 for(ll h=46;h<=48;h++)if(u==den*448*h*h)return true;
 return false;
}
void dfs(M const&A,int n,int start){
 for(int i=start;i<(int)zlist.size();i++){
  ct[n][0]++;
  V v=zlist[i];
  M B=add(A,v);
  ll u=det(B);
  if(!hi(u,n+1))continue;
  ct[n][1]++;
  if(n+1==8&&!square(u))continue;
  ct[n][2]++;
  bool possible=true;
  if(INTEGRAL){
   V w=mul(invC,v);
   for(int j=r-1;j<n;j++){
    ll a=dot(w,taken[j]);
    if((a-den)%(4*den)!=0){possible=false;break;}
   }
  }
  if(!possible)continue;
  ct[n][3]++;
  taken[n]=v;
  if(n+1==8){
   V uniq[12];int cnt=0;
   auto push=[&](V v){if(find(uniq,uniq+cnt,v)==uniq+cnt)uniq[cnt++]=v;};
   for(int j=0;j<r;j++)push(C[j]);for(int j=r-1;j<8;j++)push(taken[j]);
   if(cnt<=6)continue;
   sq++;
   if(sq<=3){cerr<<"hit ";for(auto R:C){for(auto e:R)cerr<<e<<" ";}cerr<<"\n";}
   continue;
  }
  dfs(B,n+1,i);
 }
}
int alpha[8]={-11,-7,-3,1,5,9,13,0};
void pivot(){
 den=det(C);if(!den)return;
 M A=C;
 for(auto& R:A)for(auto&e:R)e*=28;
 A=add(A,C[0],T);
 for(int j=1;j<r;j++)A=add(A,C[j]);
 if(!hi(det(A),r-1))return;
 pivs++;
 invC=adj(C);
 zlist.clear();
 for(ll v:{-3,1})for(ll x:alpha)if((x==0)==(r<=1))for(ll y:alpha)if((y==0)==(r<=2))for(ll z:alpha)if((z==0)==(r<=3)){
  V a{v,x,y,z};
  trials++;
  V b=mul(invC,a);if(dot(a,b)!=den)continue;
  if(MAXIMAL&&(llabs(b[1])>llabs(den)||llabs(b[2])>llabs(den)||llabs(b[3])>llabs(den)))continue;
  ok++;
  if(!hi(det(add(A,a)),r))continue;
  zlist.push_back(a);
 }
 zcount+=zlist.size();zmax=max(zmax,(ll)zlist.size());
 ll before=0;for(int j=r-1;j<8;j++)before+=ct[j][0];
 dfs(A,r-1,0);
 ll after=0;for(int j=r-1;j<8;j++)after+=ct[j][0];
 cout<<den<<" ";for(auto R:A)for(auto e:R)cout<<e<<" ";for(auto R:zlist)for(auto e:R)cout<<e<<" ";cout<<"| ";
 cout<<r<<" "<<C[0][1]<<" "<<C[0][2]<<" "<<C[1][2]<<" "<<C[0][3]<<" "<<C[1][3]<<" "<<C[2][3]<<" "<<zlist.size()<<" "<<after-before<<"\n";
}
void gen(int j=1,int i=0){
 if(j==r){pivot();return;}
 for(int x:alpha){
  if(!x)continue;
  if(i==0){
   if(x!=1&&x!=-3)continue;
   if(SORT&&j>1&&x<C[i][j-1])continue;
  }
  if(CANON&&j>=2&&i>0&&i+1<j&&C[0][j]==C[0][j-1]&&C[i][j-1]>x)continue;
  C[i][j]=C[j][i]=x;
  if(i+1<j)gen(j,i+1);else gen(j+1);
 }
}
int main(){
 for(r=1;r<=4;r++){
  C={};for(int i=0;i<4;i++)C[i][i]=1;
  gen();
  cerr<<"rank "<<r<<" pivots "<<pivs<<" trials "<<trials<<" shell "<<ok<<" z "<<zcount<<" peak "<<zmax<<" hit "<<sq<<"\n";
  for(int j=0;j<8;j++){cerr<<j;for(auto a:ct[j])cerr<<" "<<a;cerr<<"\n";}
 }
}
