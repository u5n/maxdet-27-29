#include <bits/stdc++.h>
using namespace std;
using ll=long long;
using I=__int128;
constexpr int k=6;
constexpr ll P=26214400LL*28;
ll cnt[k+1],call[k+1],trial[k+1],s[k],q[k][k],hi[k],sqhits,hits;
vector<ll> allowv[k][k];
int n=0;
bool large(int t){
 for(int m=1<<t;m<2<<t;m++){
  int x=0;bool ok=true;
  for(int i=0;i<=t&&ok;i++)if(m>>i&1){
   x+=s[i];
   for(int j=0;j<i;j++)if(m>>j&1&&q[i][j]!=1)ok=false;
  }
  if(ok&&x>=26)return true;
 }
 return false;
}
ll levels[k][k];
struct State{
 ll d=1,A[k][k]{};
 ll price(int t,int j){
   if(t<0||t>=k||j<0||j>t)abort();
   ll e=d*(28+s[t]);
   for(int i=0;i<k;i++)if(i<j){
    ll b=0;
    for(int r=0;r<k;r++)if(r<j)b+=A[i][r]*q[t][r];
    e-=s[t]*s[i]*q[t][i]*b;
   }
   return e;
 }
 void extend(int t,int j=0){ 
   if(t<0||t>=k||j<0||j>t)abort();
   static State mem[k];
   mem[t]=*this;
  call[t]++;
  if(j<t){
   for(auto x:allowv[t][j]){
    q[t][j]=q[j][t]=x;
    if(t>0&&s[t]==s[t-1]&&j+1<t){
      int r=0;while(r<j&&q[t-1][r]==q[t][r])r++;
      if(q[t][r]<q[t-1][r])continue;
    }
    levels[t][j]++;
    if(j+1<t && I(mem[j+1].price(t,j+1))*d<I(hi[t])*mem[j+1].d)continue;
    extend(t,j+1);
   }
   return;
  }
  trial[t]++;
  ll b[k]{},e=d*(28+s[t]);
  for(int i=0;i<t;i++){
   for(int j=0;j<t;j++)b[i]+=A[i][j]*q[t][j];
   e-=s[t]*s[i]*q[t][i]*b[i];
  }
  if(e<hi[t]||large(t))return;
  cnt[t]++;
  if(t==k-1){
   ll y=llround(sqrt(28*e));if(y*y!=28*e)return;
   sqhits++;
   for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(equal(q[i],q[i]+k,q[j]))return;
   hits++;cout<<y<<" ";for(auto b:s)cout<<b<<" ";for(int a=1;a<k;a++)for(int b=0;b<a;b++)cout<<q[a][b]<<" ";cout<<"\n";return;
  }
  State B;B.d=e;
  for(int i=0;i<t;i++)for(int j=0;j<t;j++){
   B.A[i][j]=(I(e)*A[i][j]+I(s[t])*b[i]*s[j]*b[j])/d;
  }
  for(int i=0;i<t;i++){
   B.A[i][t]=-s[t]*b[i];B.A[t][i]=-s[i]*b[i];
  }
  B.A[t][t]=d;B.extend(t+1);
 }
};
void generate(int n,int r,int upper){
 if(n==0){
  if(r)return;
  ll H=1;for(int i=k-1;i>=0;i--){hi[i]=(P+H-1)/H;H*=28+s[i];}
  for(int i=0;i<k;i++)for(int j=0;j<i;j++){
   auto& V=allowv[i][j];V.clear();
   for(int x=-27;x<29;x+=4)if(x*x*s[i]*s[j]*H<=(H-P)*(28+s[i])*(28+s[j]))V.push_back(x);
  }
  ll oldt=trial[k-1],oldc=call[k-1],oldp=call[k-2],olde=cnt[k-1];
  State M;M.extend(0);
  for(auto x:s)cerr<<x<<" ";
  cerr<<"cost "<<trial[k-1]-oldt<<" "<<call[k-1]-oldc<<" "<<call[k-2]-oldp<<" "<<cnt[k-1]-olde<<"\n";
  return;
 }
 for(int x=1;x<=upper&&n*x<=r;x++){
  s[n-1]=x;
  if(n==1&&x!=r)continue;
  generate(n-1,r-x,29);
 }
}
void gen(int t,int r,int upper){
 if(t==k){if(!r)generate(0,0,0);return;}
 for(int x=min(upper,r);x>=1&&x*(k-t)>=r;--x){s[t]=x;gen(t+1,r-x,x);}
}
int main(){
 for(int i=0;i<k;i++)q[i][i]=1;
 gen(0,29,29);
 for(int i=0;i<k;i++)cerr<<i<<" "<<call[i]<<" "<<trial[i]<<" "<<cnt[i]<<"\n";
 for(auto L:levels){for(int i=0;i<k;i++)cerr<<L[i]<<" ";cerr<<"\n";}
 cerr<<"square "<<sqhits<<" hit "<<hits<<"\n";
}
