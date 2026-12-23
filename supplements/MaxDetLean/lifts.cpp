// Experimental search for short odd lifts. Uses only candidate matrices.
// A success is checked again by integer divisibilities and the energy inequality.
#define LIBRARY_ONLY
#include "census.cpp"
#include <zlib.h>
using J=int64_t;
struct Hit{int row=-1;J p=0,t=0;};
J inv(J a,J b){
 J m=b;Z x=1,y=0;
 while(b){J q=a/b;J r=a-q*b;a=b;b=r;Z z=x-q*y;x=y;y=z;}
 if(a!=1)return 0;
 return (x%m+m)%m;
}
J mod(Z x,J p){J r=x%p;return r<0?r+p:r;}
bool test(const Engine& e,const J*b,J p,J t){
 J a[N];J total=0;
 for(int i=0;i<n;i++){
  J r=mod(Z(b[i])*t,p);
  a[i]=r>p/2?r-p:r;total+=a[i];
 }
 if(!(total&1))return false;
 Z score=0;
 for(int i=0;i<n;i++){
  J y=n*a[i];
  for(int j=0;j<i;j++)y+=2*(4*e.g.A[i][j]+delta)*a[j];
  score+=Z(y)*a[i];
 }
 assert(score>0&&score%(Z(p)*p)==0);
 return score<n*Z(p)*p;
}
// Find small multipliers for individual columns of K, using all the odd
// part of k as a modulus. No conclusion is drawn when none is found.
Hit findit(Engine&e,J k){
 J p=k>>trailing(k);
 if(p==1)return {};
 for(int j=0;j<n;j++){
  J b[N],g=p;
  for(int i=0;i<n;i++){b[i]=mod(e.K[i][j],p);g=gcd(g,b[i]);}
  if(g==p)continue;
  if(test(e,b,p,1))return {j,p,1};
  J a[N];int len=0;
  for(int i=0;i<n;i++){
   J v=min(b[i],p-b[i]);
   if(!v||find(a,a+len,v)!=a+len)continue;
   a[len++]=v;
   J t=inv(v/g,p/g);
   if(t>1&&test(e,b,p,t))return {j,p,t};
  }
 }
 return {};
}
void validate(const Engine&e,J k,const Hit&h){
 assert(h.row>=0&&h.row<n&&h.p>0&&k%h.p==0&&h.p%2);
 Z d=Z(k)<<(n-1), modulus=d*h.p;
 // u is a multiple of a column of K, reduced modulo d*p.
 // Multiply in two stages to avoid intermediate overflow.
 J t=Z(h.t)*inv(1LL<<(n-3),h.p)%h.p;
 Z u[N];J w[N],par=0;
 for(int i=0;i<n;i++){
  // K_i * t modulo 4*k*p by repeated doubling, then shift n-3.
  Z x=e.K[i][h.row]%(Z(4)*k*h.p),y=0,m=Z(4)*k*h.p;
  if(x<0)x+=m;
  for(J r=t;r;r>>=1){
   if(r&1){y+=x;if(y>=m)y-=m;}
   x+=x;if(x>=m)x-=m;
  }
  u[i]=y<<(n-3);J z=u[i]%h.p;
  w[i]=z>h.p/2?z-h.p:z;par+=w[i];
 }
 assert(par&1);
 Z score=0;
 for(int i=0;i<n;i++){
  Z gu=0,gw=0;
  for(int j=0;j<n;j++){
   int gij=i==j?n:delta+4*e.g.A[i][j];
   gu+=gij*u[j];gw+=gij*w[j];
  }
  assert(gu%modulus==0);
  score+=gw*w[i];
 }
 assert(0<score&&score<n*Z(h.p)*h.p);
}
int main(int argc,char**argv){
 if(argc!=4){cerr<<"usage: lifts n reference.txt.gz hits.txt\n";return 1;}
 n=stoi(argv[1]);assert(n==27||n==29);delta=n==27?-1:1;
 gzFile f=gzopen(argv[2],"rb");assert(f);ofstream out(argv[3]);assert(out);
 int start=0,wins=0,strict=0,above=0;
 char buf[4096];
 while(true){
  vector<pair<Z,string>> chunk;vector<Hit> hits;
  while(chunk.size()<16384&&!gzeof(f)&&gzgets(f,buf,sizeof buf)){
   string s;Z k2=0;char *b=buf;
   while(*b>='0'&&*b<='9')k2=10*k2+*b++-'0';
   for(int i=0;i<offset(n);i++){
    assert(*b==' ');b++;int m=*b=='-'?-1:1;if(m<0)b++;
    int a=0;while(*b>='0'&&*b<='9')a=a*10+*b++-'0';
    assert((a*m-delta)%4==0);s+=char(10+(a*m-delta)/4);
   }
   chunk.emplace_back(k2,move(s));
  }
  if(chunk.empty())break;
  hits.resize(chunk.size());
  #pragma omp parallel
  {
   Engine e{};e.m=n;
   #pragma omp for schedule(dynamic,64)
   for(int i=0;i<int(chunk.size());i++){
    auto &[k2,s]=chunk[i];
    e.g.decode(s,n);e.factor();
    assert(e.D[n]==k2);
    J k=0;
    for(int b=43;b>=0;b--){J a=k|(1LL<<b);if(Z(a)*a<=k2)k=a;}
    assert(Z(k)*k==k2);
    hits[i]=findit(e,k);
    if(hits[i].row>=0)validate(e,k,hits[i]);
   }
  }
  J cut=n==27?198087192576LL:4429211904320LL;
  for(int i=0;i<int(chunk.size());i++){
   auto &h=hits[i];bool higher=chunk[i].first>Z(cut)*cut;
   above+=higher;
   if(h.row>=0){wins++;strict+=higher;out<<start+i<<' '<<h.row<<' '<<h.p<<' '<<h.t<<'\n';}
  }
  start+=chunk.size();if(start%131072==0)cout<<start<<" inspected "<<wins<<" hits"<<endl;
 }
 assert(gzeof(f));int error=0;
 const char *message=gzerror(f,&error);
 if(error!=Z_OK)cerr<<error<<" "<<message<<endl;
 int z=gzclose(f);out.close();assert(out);cerr<<"gzclose "<<z<<" records "<<start<<endl;assert(z==Z_OK);
 cout<<n<<" checked "<<start<<" hits "<<wins<<" strictly above "<<strict<<" of "<<above<<endl;
}
