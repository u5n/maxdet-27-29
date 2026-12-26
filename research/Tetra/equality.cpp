// Rank-four sweep at the 315 threshold (except the vanishing ordinary block). All exclusion tests use integer arithmetic.
// A profile is written r, x, y, z. The zero profile means 1,0,0,0.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cassert>
#include <map>
using I=long long;
using B=__int128;
struct V{
 int r,x,y,z;
 bool operator==(const V& u)const{return r==u.r&&x==u.x&&y==u.y&&z==u.z;}
};
V P,Q; const V O{1,0,0,0};
struct Option{int id,rate;};
struct Census{
 I start=0,node=0,ordinary=0,extend=0,candidates=0,checked=0,hit=0;
} stat;
int c,m,np,nq;
constexpr int N=256;
V profiles[N];
int count,limit;
int w[N][N];
constexpr int MAX=65;
std::map<std::pair<int,int>,I> by_sign_and_price;
int E(int a){return (a*a-1)/8;}
int A(V a,V b){
 int n=a.x*b.y+a.y*b.x+2*m*a.z*b.z;
 if(n%c) return 25; // incompatible pair, price exceeds the entire allowance
 int value=a.r*b.r+4*(n/c);
 if(std::abs(value)>21)return 25;
 return value;
}

int nor;
int ids[30],len[30];
Option options[N],pool[N];
void report(int g,int h,int d,int z0,int E,int q){
 ++stat.hit;
 printf("HIT q=%d d=%d g=%d h=%d E=%d c=%d m=%d %d:[1,0,0,0]",q,d,g,h,E,c,m,z0);
 for(int i=0;i<nor;++i){
   V a=profiles[ids[i]];
   printf(" %d:[%d,%d,%d,%d]",len[i],a.r,a.x,a.y,a.z);
 }
 printf("\n");fflush(stdout);
}
B det4(B a[4][4]){
 B s=0;
 for(int i=0;i<4;i++){
  int x=(i+1)%4,y=(i+2)%4,z=(i+3)%4;
  B k=a[1][x]*(a[2][y]*a[3][z]-a[2][z]*a[3][y])+
      a[1][y]*(a[2][z]*a[3][x]-a[2][x]*a[3][z])+
      a[1][z]*(a[2][x]*a[3][y]-a[2][y]*a[3][x]);
  s+=(i%2?-1:1)*a[0][i]*k;
 }
 return s;
}
void check(int g,int h,int d,int E){
 ++stat.candidates;
 if(2*E<29*d) return;
 if(m && std::none_of(ids,ids+nor,[](int i){return profiles[i].z;}))return;

 for(int i=0;i<nor;++i){
   int s=(g-h)*::E(profiles[ids[i]].r);
   for(int j=0;j<nor;++j)s+=len[j]*w[ids[i]][ids[j]];
   if(s<d)return;
 }

 ++stat.checked;
 ++by_sign_and_price[{c,d}];
 B K[4][4]{};
 for(int i=0;i<4;i++)K[i][i]=28*c;
 K[0][0]+=c*(g-h);
 for(int i=0;i<nor;++i){
   V v=profiles[ids[i]];
   int a[]={v.r,v.x,v.y,v.z},b[]={c*v.r,4*v.y,4*v.x,8*m*v.z};
   for(int j=0;j<4;j++)for(int k=0;k<4;k++)K[j][k]+=len[i]*b[j]*a[k];
 }
 B L=det4(K);
 for(int k=45;k<=59;k++)if(L==B(448)*k*k*c*c*c*c)report(g,h,d,g-h,E,7*k);
}
void extend(int g,int h,int d,int cost,int start,int end,int left,int ordinary){
 ++stat.extend;
 for(int i=start;i<end;++i){
  int id=pool[i].id;
  if(cost+left*pool[i].rate>MAX)break;
  int C=cost+pool[i].rate;
  for(int j=ordinary;j<nor;++j)C+=w[id][ids[j]];
  if(C>MAX)continue;
  len[nor]=1;ids[nor++]=id;
  if(left==1)check(g,h,d,C);
  else extend(g,h,d,C,i,end,left-1,ordinary);
  --nor;
 }
}
void finish(int g,int h,int d,int cost,int peak){
 int z0=g-h,t=29-g;
 if(z0<1||z0>27||peak+z0>28||cost+z0*d>MAX)return;
 cost+=z0*d;
 ++stat.ordinary;
 if(!t){check(g,h,d,cost);return;}
 int need=0;
 for(int i=0;i<nor;++i){
   int s=0;
   for(int j=0;j<nor;++j)s+=len[j]*w[ids[i]][ids[j]];
   need+=len[i]*std::max(d-s,0);
 }
 if(cost+need>MAX)return;
 int amt=0;
 for(int i=limit;i<count;++i){
  assert(d==t && profiles[i].r==-3);
  int s=0;
  for(int j=0;j<nor;++j)s+=len[j]*w[i][ids[j]];
  if(cost+s<=MAX)pool[amt++]={i,s};
 }
 std::sort(pool,pool+amt,[](Option a,Option b){return a.rate<b.rate;});
 extend(g,h,d,cost,0,amt,t,nor);
}
// Lower bound on unavoidable cost of additional ordinary rows and
// zero-to-exception pairs. Only r = -3 is needed among exceptional points.
int floorCost(int h,int peak,int rate){
 int best=MAX+1;
 for(int g=27;g<=29;g++){
   int cap=std::min({27,g-h,28-peak});
   if(cap<1)continue;
   int d=29-g;
   int z=rate>=d?cap:1;
   best=std::min(best,z*d+(g-h-z)*rate);
 }
 return best;
}
int optionCount;
// Select distinct profiles in nondecreasing basis cost and choose each count once.
void ordinary(int h,int cost,int start,int peak){
 ++stat.node;
 for(int g=27;g<=29;++g)finish(g,h,29-g,cost,peak);

 if(h==28||cost>=MAX)return;
 for(int i=start;i<optionCount;++i){
   int a=options[i].id,rate=options[i].rate;
   if(cost+rate>MAX)break;
   if(cost+floorCost(h+1,peak,rate)+rate>MAX)break;
   // Every zero neighborhood of an active ordinary point, together with
   // the inactive rows, is a panel.
   int line=0,bound=std::min(27,28-h),s=0;
   for(int j=0;j<nor;++j){
     int k=ids[j];
     s+=len[j]*w[a][k];
     if(w[a][k]==0)line+=len[j];
   }
   ids[nor]=a;
   for(int t=1;t<=bound&&cost+s*t<=MAX;++t){
    int u=std::max(peak,line+t);
    if(cost+s*t+floorCost(h+t,u,rate)>MAX)continue;
    len[nor++]=t;
    ordinary(h+t,cost+s*t,i+1,u);
    --nor;
   }
 }
}
bool validM(int a){
 for(int q=2;q*q<=std::abs(a);q++)if(a%(q*q)==0)return false;
 return true;
}
void run(){
 P={1,c,0,0};Q={1,0,c,0};
 profiles[0]=P;profiles[1]=Q;count=2;
 bool exists=false;
 for(int r:{1,-3}){
  for(int x=-6;x<=6;x++)for(int y=-6;y<=6;y++)for(int z=-7;z<=7;z++){
   if((!m&&z)||x*y+m*z*z!=-c*E(r))continue;
   V a{r,x,y,z};
   if(a==O||a==P||a==Q)continue;
   if(E(r)+E(A(a,P))+E(A(a,Q))+E(A(P,Q))>MAX)continue;
   assert(count<N);
   profiles[count++]=a;
   if(z)exists=true;
  }
  if(r==1)limit=count;
 }
 if(m&&!exists)return;
 for(int i=0;i<count;i++)for(int j=0;j<count;j++)w[i][j]=E(A(profiles[i],profiles[j]));
 for(np=1;np<=27;++np)for(nq=1;nq<=27 && np+nq<=28;++nq){
   int initial=w[0][1]*np*nq;
   if(initial>MAX)continue;
   ++stat.start;
   optionCount=0;
   for(int i=2;i<limit;++i){
    int rate=w[i][0]*np+w[i][1]*nq;
    if(rate+initial<=MAX)options[optionCount++]={i,rate};
   }
   std::sort(options,options+optionCount,[](Option a,Option b){return a.rate<b.rate;});
   ids[0]=0;len[0]=np;ids[1]=1;len[1]=nq;nor=2;
   ordinary(np+nq,initial,0,std::max(np,nq));
 }
}
int main(){
 for(c=-5;c<=5;c++)if(c)for(m=-41;m<=41;m++)if(validM(m))run();
 fprintf(stderr,"starts=%lld nodes=%lld ordinary=%lld extensions=%lld candidates=%lld checked=%lld hits=%lld\n",stat.start,stat.node,stat.ordinary,stat.extend,stat.candidates,stat.checked,stat.hit);
 for(auto t:by_sign_and_price)fprintf(stderr,"c=%d d=%d checked=%lld\n",t.first.first,t.first.second,t.second);
}
