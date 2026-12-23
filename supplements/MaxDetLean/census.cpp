// Independent exact search. Input: the order and the integer cutoff only.
// We store profile digits, not the corresponding Gram entries.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <gmp.h>
#include <omp.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Z=__int128;
using U=unsigned __int128;
using L=uint64_t;
using Digit=int8_t;
constexpr int N=29;
using Row=array<Digit,N>;
int n,delta,c,cap,jobs;
Z cutoff;
double epoch;
string outbase;
string str(Z x){if(x<0)return "-"+str(-x);return x<10?string(1,'0'+x):str(x/10)+str(x%10);}
Z parse(const string&s){Z x=0;for(char a:s){assert(a>='0'&&a<='9');x=10*x+a-'0';}return x;}
void loadZ(mpz_t m,Z z){assert(z>0);mpz_import(m,1,1,16,0,0,&z);}
Z readZ(const mpz_t m){assert(mpz_sgn(m)>=0&&mpz_sizeinbase(m,2)<123);Z z=0;mpz_export(&z,nullptr,1,16,0,0,m);return z;}
// Exact floor of (cutoff*d^(r-1))^(1/r), and threshold for a partner.
struct Big{
 mpz_t t,dest,tmp,den;
 Big(){mpz_inits(t,dest,tmp,den,nullptr);}
 ~Big(){mpz_clears(t,dest,tmp,den,nullptr);}
 Z bound(Z d,int r){
  loadZ(t,cutoff);loadZ(tmp,d);
  mpz_pow_ui(dest,tmp,r-1);mpz_mul(t,t,dest);mpz_root(dest,t,r);
  return readZ(dest);
 }
 Z partner(Z e){loadZ(den,e);mpz_fdiv_q(dest,t,den);return readZ(dest);}
};
int trailing(U a){assert(a);return L(a)?__builtin_ctzll(L(a)):64+__builtin_ctzll(L(a>>64));}
// Signed high half via a decomposition into base 2^64. No overflowing
// signed arithmetic. Inverting an odd integer via geometric factors.
U top(Z x,Z y){
 U a=L(x),b=L(y); Z s=x>>64,t=y>>64;
 Z mid=Z(a)*t+Z(b)*s+Z((a*b)>>64);
 return U(s*t+(mid>>64));
}
struct Quotient{
 int s;U r;
 void start(Z q){
  s=trailing(q);
  U err=1-U(q>>s);
  r=1;
  for(int k=1;k<128;k*=2){r*=1+err;err*=err;}
  assert(U(q>>s)*r==1);
 }
 template<bool sum=false> inline Z value(Z a,Z b,Z e,Z f)const{
  if constexpr(sum)e=-e;
  U i=U(a)*U(b),j=U(e)*U(f),v=i-j;
  assert((v&((U(1)<<s)-1))==0);
  U z=v>>s;
  if(s>32)z+=((top(a,b)-top(e,f)-(i<j))<<(128-s));
  // The exact signed result is in (-2^94,2^94) here.
  return Z((z*r)<<32)>>32;
 }
};
constexpr int mods[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
int chi[48][48];
bool squares[65536],oddSq[45045];
void init(){
 for(int p:mods)for(int j=1;j<p;j++)chi[p][j]=1;
 for(int p:mods)for(int j=1;j<p;j++)chi[p][j*j%p]=0;
 for(L t=0;t<65536;t++){squares[t*t%65536]=true;oddSq[t*t%45045]=true;}
}
bool sq(Z z){
 if(!squares[uint16_t(z)]||!oddSq[z%45045])return false;
 // Integer Newton iteration from a power of two above the root.
 int bits=(z>>64)?128-__builtin_clzll(z>>64):64-__builtin_clzll(z);
 Z b=Z(1)<<((bits+1)/2);
 while(true){Z h=(b+z/b)>>1;if(h>=b)return b*b==z;b=h;}
}
// Hilbert symbols written as bilinear forms on square-class bits.
// For each p the last two pivots contribute (d,-e)(e,-1).
int symbol(int p,int x,int y){
 if(p==2)return ((x>>1&y>>1)^((x>>2)&y)^(x&(y>>2)))&1;
 return ((x&y&(p>>1))^((x>>1)&y)^(x&(y>>1)))&1;
}
int bits(Z a,int p){
 if(p==2){
  int i=trailing(a),u=int(a>>i)&7;
  return (i&1)+(u&2)+((u==3||u==5)*4);
 }
 int v=0;
 while(true){
  int h=a%p;
  if(h)return v+2*chi[p][h];
  v^=1;a/=p;
 }
}
struct Local{
 struct Test{int p,mask;};
 Test checks[15]; int len;
 bool setup(Z *D,int m){
  len=0;
  for(int p:mods){
   int a=0,sg=0,neg=p==2?2:p&2;
   for(int j=1;j<=m;j++){
    int b=bits(D[j],p);
    sg^=symbol(p,a,b^neg);a=b;
   }
   int mask=0;
   for(int k=0;k<8;k++)if(sg== (symbol(p,a,neg^k)^symbol(p,k,neg)))mask|=1<<k;
   if(!mask)return false;
   if(mask!=255)checks[len++]={p,mask};
  }
  return true;
 }
 bool ok(Z e)const{
  for(int j=0;j<len;j++)if(!(checks[j].mask>>bits(e,checks[j].p)&1))return false;
  return true;
 }
};
constexpr int offset(int k){return k*(k-1)/2;}
struct Graph{
 Row A[N];
 int m,charge;
 void decode(const string& key,int k){
  m=k;charge=0;
  for(int i=0;i<m;i++){
   A[i][i]=1;
   for(int j=0;j<i;j++){
    int u=int(key[offset(i)+j])-10;
    A[i][j]=A[j][i]=u;charge+=(u<0||u>1);
   }
  }
 }
 string pack(int *idx)const{
  string s(offset(m),0);
  for(int i=1;i<m;i++)for(int j=0;j<i;j++)s[offset(i)+j]=10+A[idx[i]][idx[j]];
  return s;
 }
 // Three rounds of edge-colour hashing give a convenient permutation.
 // Only identical packed triangles are actually merged.
 string arrange()const{
  L key[N]={},b[N];
  int order[N];iota(order,order+m,0);
  for(int round=0;round<3;round++){
   for(int i=0;i<m;i++){
    L v=key[i];
    for(int j=0;j<m;j++)if(A[i][j]){
     L t=(key[j]+L(A[i][j])*0x7b4a7c159e3779b9ULL);
     v+=(t^(t>>27))*0x94d049bb133111ebULL;
    }
    b[i]=(v^(v>>31))*0xd6e8feb86659fd93ULL;
   }
   copy_n(b,m,key);
  }
  // At order 27 many classes consist of isomorphic components.
  // Individualize one tied vertex per round to group its neighbours.
  if(n==27){
   for(int pass=0;pass<m;pass++){
    sort(order,order+m,[&](int i,int j){return key[i]==key[j]?i<j:key[i]<key[j];});
    int pivot=-1;
    for(int q=1;q<m&&pivot<0;q++){
     int i=order[q-1],j=order[q];
     if(key[i]!=key[j])continue;
     for(int k=0;k<m;k++)if(k!=i&&k!=j&&A[i][k]!=A[j][k]){pivot=i;break;}
    }
    if(pivot<0)break;
    key[pivot]^=0x86b6148205cb1da3ULL;
    for(int l=0;l<2;l++){
     for(int i=0;i<m;i++){
      L t=key[i]*21561;
      for(int j=0;j<m;j++)if(A[i][j])t+=(key[j]^(L(A[i][j])*0x7b4a7c159e3779b9ULL));
      b[i]=(t^(t>>32))*0xd6e8feb86659fd93ULL;
     }
     copy_n(b,m,key);
    }
   }
  }else sort(order,order+m,[&](int i,int j){return key[i]<key[j];});
  return pack(order);
 }
 void add(const Row&v){
  for(int i=0;i<m;i++)A[i][m]=A[m][i]=v[i];A[m][m]=1;m++;
 }
};
struct Profile{
 Z e;
 Row v;
 int cost;
 Z u[N];
 Z start;
};
struct Tally{
 L nodes=0,selected=0,pairs=0,hits=0;
 vector<string> output;
};

struct Engine{
 Graph g;
 int m,limit,prev[N],end[N],low,high;
 Z D[N+1],K[N][N],B[N][N],center[N],need[N+1];
 Quotient Q[N+1];
 Local local;
 Big big;
 Profile cur;
 vector<Profile> good;
 Tally *stats;
 bool last,second;
 Z bound,split,best;
 // Reorder by grouping equal rows after subtracting 4*c on the diagonal.
 void regroup(const string&s,int k){
  Graph a;a.decode(s,k);
  int order[N],w=0;
  bool seen[N]={};
  for(int i=0;i<k;i++)if(!seen[i]){
   int begin=w;
   for(int j=i;j<k;j++)if(!seen[j]&&(i==j||a.A[i][j]==(n==27))){
    bool ok=true;
    for(int h=0;h<k;h++)if(h!=i&&h!=j&&a.A[i][h]!=a.A[j][h])ok=false;
    if(ok){seen[j]=true;prev[w]=w==begin?-1:w-1;order[w++]=j;}
   }
   for(int j=begin;j<w;j++)end[j]=w;
  }
  assert(w==k);
  g.decode(a.pack(order),k);
 }
 // Border each prefix, retaining the last row of its scaled inverse.
 void factor(){
  D[0]=4;Q[0].start(4);
  for(int j=0;j<m;j++){
   Z r=n*D[j],sum=D[j];
   for(int i=0;i<j;i++){
    Z h=0;
    for(int k=0;k<j;k++)h+=K[i][k]*(delta+4*g.A[j][k]);
    assert(h%4==0);
    B[j][i]=-(h>>2);sum+=B[j][i];
    r+=B[j][i]*(delta+4*g.A[j][i]);
   }
   assert(r>0&&r%4==0&&sum%4==0);
   D[j+1]=r>>2;Q[j+1].start(D[j+1]);center[j]=delta*(sum>>2);
   for(int i=0;i<j;i++){
    for(int k=0;k<=i;k++)
     K[i][k]=K[k][i]=Q[j].value<true>(K[i][k],D[j+1],B[j][i],B[j][k]);
    K[j][i]=K[i][j]=B[j][i];
   }
   K[j][j]=D[j];
  }
 }
 void accept(Z e,int cost){
  if(second&&e>split)return;
  if(last&&!local.ok(e))return;
  Z d=D[m];
  for(int i=0;i<m;i++){
   Z u=0;
   for(int j=0;j<m;j++)u+=K[i][j]*(4*cur.v[j]+delta);
   assert(u%4==0);u>>=2;
   if(Q[m].value<true>(K[i][i],e,u,u)>d)return;
   cur.u[i]=u;
  }
  stats->selected++;
  if(last){
   cur.cost=cost;cur.e=e;
   Z a=d;
   for(int i=0;i<m;i++)a-=cur.u[i];
   cur.start=delta*a/4;
   assert(a%4==0);
   good.push_back(cur);best=max(best,e);
  }else{
   g.add(cur.v);
   stats->output.push_back(g.arrange());g.m--;
  }
 }
 // Walk outwards along each half of the concave digit parabola.
 // On each side stop only once the derivative also points down.
 template<bool is27> void walk(int j,Z a,int cost){
  stats->nodes++;
  Z linear=center[j];
  for(int i=0;i<j;i++)linear+=B[j][i]*cur.v[i];
  Z h=Q[j].value(a,D[j+1],linear,linear);
  int lo=prev[j]<0?low:cur.v[j-1],hi=high;
  if constexpr(is27)if(cost==limit){lo=max(lo,0);hi=1;}
  Z b=need[j+1];
  for(int t=max(0,lo);t<=hi;t++){
   Z v=h-t*(2*linear+t*D[j]);
   if(v>b){
    cur.v[j]=t;int p=cost+(is27&&t>1);
    if(j+1==m)accept(v,p);else walk<is27>(j+1,v,p);
   }else if(linear+t*D[j]>=0)break;
  }
  for(int t=-1;t>=lo;t--){
   Z v=h-t*(2*linear+t*D[j]);
   if(v>b){
    cur.v[j]=t;int p=cost+is27;
    if(j+1==m)accept(v,p);else walk<is27>(j+1,v,p);
   }else if(linear+t*D[j]<=0)break;
  }
 }
 void collect(Z floor){
  Z d=D[m];
  if(4*floor>=n*d)return;
  Z scale=(floor<<34)/d;
  for(int i=1;i<m;i++)need[i]=(scale*D[i])>>34;
  need[m]=floor;
  if(n==27)walk<true>(0,n,0);else walk<false>(0,n,0);
 }
 // Generate relative placements through multiplicity counts, fixing
 // the residual symmetry of equal entries of the first profile.
 int bins[N][16],var[N],countVar;
 Row w;
 const Profile *x,*y;
 int spare;
 Z testD;
 void place(int z,int loss,int t){
  if(z==countVar){
   int f=c*t+loss;
   Z a=x->start;
   for(int j=0;j<m;j++)a-=x->u[j]*y->v[j];
   Z b=(a*c+D[m]*f);
   assert(b%c==0);
   b/=c;
   Z d=Q[m].value(x->e,y->e,b,b);
   if(d<=cutoff||!sq(d))return;
   // Independently evaluate mixed minor with actual placement.
   Z check=x->start+t*D[m];
   for(int j=0;j<m;j++)check-=x->u[j]*w[j];
   assert(b==check);
   g.add(x->v);w[m]=t;g.add(w);stats->hits++;
   stats->output.push_back(g.arrange());g.m-=2;
   return;
  }
  int j=var[z],l=low;
  if(prev[j]>=0&&x->v[j]==x->v[j-1])l=w[j-1];
  for(int k=l;k<=high;k++){
   int &b=bins[end[j]][k+7];
   if(b){
    b--;w[j]=k;
    place(z+1,loss+x->v[j]*(y->v[j]-k),t);b++;
   }
  }
 }
 void expand(){
  countVar=0;w=y->v;
  for(int i=0;i<m;i=end[i]){
   int r=end[i];
   if(x->v[i]==x->v[r-1]||y->v[i]==y->v[r-1])continue;
   fill_n(bins[r],16,0);
   for(int j=i;j<r;j++){bins[r][y->v[j]+7]++;var[countVar++]=j;}
  }
  for(int t=low;t<=high;t++)if(n==29||spare>0||t==0||t==1)place(0,0,t);
 }
 // Sweep ONE lattice of all possible mixed minors, centered at its
 // nearest point to zero. Includes unattainable relative arrangements.
 void meet(const Profile& a,const Profile& b){
  spare=limit-a.cost-b.cost;
  if(n==27&&spare<0)return;
  stats->pairs++;
  Z d=D[m],z=a.start;
  for(int j=0;j<m;j++)z-=a.u[j]*b.v[j];
  int h=0;
  for(int i=0;i<m;i=end[i]){
   int r=end[i]-1;
   if(a.v[i]==a.v[r]||b.v[i]==b.v[r])continue;
   for(int l=i;l<r;l++,r--)h+=(a.v[r]-a.v[l])*(b.v[r]-b.v[l]);
  }
  int mult=h?c:1;
  int l=low*mult,r=high*mult+h;
  // For a fixed order, c is either 6 or 7. Work in scaled determinant units.
  Z base=Q[m].value(a.e,b.e,z,z);
  Z q=mult*mult,th=q*cutoff;
  auto hit=[&](int k){
   Z v=q*base-Z(k)*(2*mult*z+d*k);
   return v;
  };
  // Obtain the nearest integer index by a small binary search.
  int i=l,j=r;
  while(i<j){
   int k=i+(j-i)/2;
   if(2*mult*z+(2*k+1)*d>=0)j=k;else i=k+1;
  }
  for(int k=i;k<=r;k++){
   Z v=hit(k);
   if(v<=th)break;
   if(sq(v)){x=&a;y=&b;expand();return;}
  }
  for(int k=i-1;k>=l;k--){
   Z v=hit(k);
   if(v<=th)break;
   if(sq(v)){x=&a;y=&b;expand();return;}
  }
 }
 void solve(const string&s,int k,Tally&out){
  m=k;stats=&out;last=m==n-2;second=false;
  regroup(s,m);
  limit=cap-g.charge;
  low=n==27?-1:-7;high=n==27?2:6;
  factor();
  if(last&&!local.setup(D,m))return;
  split=big.bound(D[m],n-m);
  good.clear();best=0;
  collect(split);
  if(!last||!best)return;
  second=true;collect(big.partner(best));
  sort(good.begin(),good.end(),[](const Profile&l,const Profile&r){return l.e>r.e;});
  for(int i=0;i<int(good.size())&&good[i].e>split;i++){
   Z minE=big.partner(good[i].e);
   for(int j=i;j<int(good.size())&&good[j].e>minE;j++)meet(good[i],good[j]);
  }
 }
};

void unique_rows(vector<string>&v){
 sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
}
vector<string> step(const vector<string>&src,int beg,int fin,int k){
 vector<Tally> tally(jobs);
 #pragma omp parallel num_threads(jobs)
 {
  Engine worker{};
  int id=omp_get_thread_num();
  #pragma omp for schedule(dynamic,8)
  for(int j=beg;j<fin;j++)worker.solve(src[j],k,tally[id]);
 }
 L visits=0,uses=0,pairs=0,hits=0,sz=0;
 for(auto &a:tally){visits+=a.nodes;uses+=a.selected;pairs+=a.pairs;hits+=a.hits;sz+=a.output.size();}
 vector<string> dest;dest.reserve(sz);
 for(auto&a:tally)for(auto&s:a.output)dest.push_back(move(s));
 unique_rows(dest);
 cout<<"level "<<k<<" parents "<<fin-beg<<" nodes "<<visits<<" selected "<<uses<<" pairs "<<pairs<<" square "<<hits<<" kept "<<dest.size()<<" time "<<int(omp_get_wtime()-epoch)<<endl;
 return dest;
}
#ifndef LIBRARY_ONLY
int main(int argc,char**argv){
 if(argc!=6){cerr<<"usage: census order cutoff workers output batch-size\n";return 1;}
 epoch=omp_get_wtime();
 n=stoi(argv[1]);assert(n==27||n==29);delta=n==27?-1:1;c=n/4;cap=n==27?2:100;
 Z w=parse(argv[2]);assert(w>0&&w<Z(1)<<44);cutoff=w*w;
 jobs=stoi(argv[3]);outbase=argv[4];int count=stoi(argv[5]);
 assert(jobs>0&&count>0);
 cout<<"n "<<n<<" k > "<<str(w)<<" workers "<<jobs<<" batch "<<count<<endl;init();
 int slice=n==29?26:23;
 vector<string> a(1),all;
 for(int m=1;m<slice&&!a.empty();m++)a=step(a,0,a.size(),m);
 for(int beg=0;beg<int(a.size());beg+=count){
  cout<<"batch "<<beg<<" / "<<a.size()<<endl;
  auto v=step(a,beg,min(beg+count,int(a.size())),slice);
  for(int k=slice+1;k<=n-2&&!v.empty();k++)v=step(v,0,v.size(),k);
  for(auto &s:v)all.push_back(move(s));
 }
 unique_rows(all);
 ofstream o(outbase,ios::binary);assert(o);
 for(auto&s:all){assert(int(s.size())==offset(n));o.write(s.data(),s.size());}
 o.close();assert(o);
 cout<<"DONE "<<all.size()<<" time "<<int(omp_get_wtime()-epoch)<<endl;
}
#endif
