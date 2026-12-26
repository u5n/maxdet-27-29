// Rank-four sweep at the 322 threshold. All exclusion tests use integer arithmetic.
// A profile is written r, x, y, z. The zero profile means 1,0,0,0.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cassert>
#include <map>
#include <string>
#include <tuple>
#include <vector>
using I=long long;
using B=__int128;
struct V{
 int r,x,y,z;
 bool operator==(const V& u)const{return r==u.r&&x==u.x&&y==u.y&&z==u.z;}
};
const V P{1,1,0,0},Q{1,0,1,0},O{1,0,0,0};
struct Option{int id,rate;};
struct Census{
 I start=0,node=0,ordinary=0,extend=0,candidates=0,checked=0,hit=0;
} stat;
int c,m,np,nq;
constexpr int N=256;
V profiles[N];
int count,limit;
int w[N][N];
constexpr int MAX=56;
std::map<I,I> histogram;
std::map<std::pair<int,int>,I> by_sign_and_price;
std::vector<std::string> rows;
int E(int a){return (a*a-1)/8;}
int A(V a,V b){
 return a.r*b.r + 4*c*(a.x*b.y+a.y*b.x)+8*m*a.z*b.z;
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
 for(int i=0;i<4;i++)K[i][i]=28;
 K[0][0]+=g-h;
 for(int i=0;i<nor;++i){
   V v=profiles[ids[i]];
   int a[]={v.r,v.x,v.y,v.z},b[]={v.r,4*c*v.y,4*c*v.x,8*m*v.z};
   for(int j=0;j<4;j++)for(int k=0;k<4;k++)K[j][k]+=len[i]*b[j]*a[k];
 }
 B L=det4(K);
 assert(-B(1LL<<60)<=L && L<=B(1LL<<60));
 ++histogram[I(L)];
 std::vector<V> list(g-h,O);
 for(int i=0;i<nor;i++)list.insert(list.end(),len[i],profiles[ids[i]]);
 assert(list.size()==29);
 std::sort(list.begin(),list.end(),[](V a,V b){
  return std::tie(a.r,a.x,a.y,a.z)<std::tie(b.r,b.x,b.y,b.z);
 });
 std::string line=std::to_string(c)+" "+std::to_string(m)+" "+std::to_string(I(L));
 for(V v:list)for(int a:{v.r,v.x,v.y,v.z})line+=" "+std::to_string(a);
 rows.push_back(line);
 for(int q:{46,47,48})if(L==448*q*q)report(g,h,d,g-h,E,q*7);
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
 if(z0<1||z0>24||peak+z0>25||cost+z0*d>MAX)return;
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
  if(profiles[i].r!=(d==t?-3:5))continue;
  int s=0;
  for(int j=0;j<nor;++j)s+=len[j]*w[i][ids[j]];
  if(cost+s<=MAX)pool[amt++]={i,s};
 }
 std::sort(pool,pool+amt,[](Option a,Option b){return a.rate<b.rate;});
 extend(g,h,d,cost,0,amt,t,nor);
}
// Lower bound on unavoidable cost of additional ordinary rows and
// zero-to-exception pairs. Use d=1 as a lower bound for the r=5 case.
int floorCost(int h,int peak,int rate){
 int best=MAX+1;
 for(int g=26;g<=29;g++){
   int cap=std::min({24,g-h,25-peak});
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
 for(int g=26;g<=29;++g)finish(g,h,29-g,cost,peak);
 finish(28,h,3,cost,peak);
 if(h==28||cost>=MAX)return;
 for(int i=start;i<optionCount;++i){
   int a=options[i].id,rate=options[i].rate;
   if(cost+rate>MAX)break;
   if(cost+floorCost(h+1,peak,rate)+rate>MAX)break;
   // Every zero neighborhood of an active ordinary point, together with
   // the inactive rows, is a panel.
   int line=0,bound=std::min(24,28-h),s=0;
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
 profiles[0]=P;profiles[1]=Q;count=2;
 bool exists=false;
 for(int r:{1,-3,5}){
  for(int x=-6;x<=6;x++)for(int y=-6;y<=6;y++)for(int z=-6;z<=6;z++){
   if((!m&&z)||c*x*y+m*z*z!=-E(r))continue;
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
 for(np=1;np<=24;++np)for(nq=1;nq<=24 && np+nq<=28;++nq){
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
int main(int argc,char**argv){
 for(c=-1;c<=1;c+=2)for(m=-39;m<=39;m++)if(validM(m))run();
 std::sort(rows.begin(),rows.end());
 assert(std::adjacent_find(rows.begin(),rows.end())==rows.end());
 if(argc==2&&std::string(argv[1])=="--rows"){
  for(const auto& s:rows)puts(s.c_str());
 }else if(argc==2&&std::string(argv[1])=="--histogram"){
  for(auto t:histogram)printf("%lld %lld\n",t.first,t.second);
 }else if(argc>1){
  fprintf(stderr,"Usage: sweep [--rows|--histogram]\n");
  return 2;
 }else{
  printf("starts=%lld nodes=%lld ordinary=%lld extensions=%lld candidates=%lld checked=%lld hits=%lld\n",stat.start,stat.node,stat.ordinary,stat.extend,stat.candidates,stat.checked,stat.hit);
  for(auto t:by_sign_and_price)printf("c=%d d=%d checked=%lld\n",t.first.first,t.first.second,t.second);
  printf("distinct reduced determinants=%zu\n",histogram.size());
  for(int k:{46,47,48})printf("q=%d reduced determinant=%d matches=%lld\n",k*7,448*k*k,histogram[448*k*k]);
 }
 return stat.hit ? 1:0;
}
