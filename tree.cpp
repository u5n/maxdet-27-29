// Exact greedy principal-minor search. g++ -std=c++20 -O3 -fopenmp tree.cpp -lgmp
// Uyar, Zenodo 25122096 section 4 for the minor inequalities.
// Use a globally maximal (n-2)-minor, then greedy deletions down to one.
#include "minor.hpp"
struct Graph{
 W a[M]{},b[M]{}; // digit = 0 or 1. second plane replaces 0 by -1, 1 by 2.
 int t(int i,int j)const{return a[i]&bit(j)?(b[i]&bit(j)?2:1):(b[i]&bit(j)?-1:0);}
 bool equal(int i,int j)const{return a[i]==a[j] && b[i]==b[j];}
 void add(int r,W x,W y){
  a[r]=x|(base<0?bit(r):0);b[r]=y;
  for(int i=0;i<r;i++){
   if(x&bit(i))a[i]|=bit(r);
   if(y&bit(i))b[i]|=bit(r);
  }
 }
 // Reorder only. Even a collision in the colors cannot identify two
 // different matrices because we compare all entries after permutation.
 void arrange(int r){
  L color[M]{},next[M];int p[M],tw[M];
  for(int i=0;i<r;i++){
   p[i]=i;tw[i]=0;
   for(int j=0;j<r;j++)tw[i]+=equal(i,j);
   color[i]=popcount(a[i])*97+popcount(b[i])*307+tw[i];
  }
  for(int k=0;k<4;k++){
   for(int i=0;i<r;i++){
    L v=color[i]*0x9e3779b97f4a7c15ULL;
    for(W x=a[i];x;x&=x-1)v+=color[countr_zero(x)];
    for(W x=b[i];x;x&=x-1)v+=15397*color[countr_zero(x)];
    next[i]=(v^(v>>29))*0x517cc1b727220a95ULL;
   }
   copy_n(next,r,color);
  }
  sort(p,p+r,[&](int i,int j){
   if(tw[i]!=tw[j])return tw[i]>tw[j];
   if(color[i]!=color[j])return color[i]<color[j];
   return a[i]!=a[j]?a[i]<a[j]:b[i]<b[j];});
  Graph g;
  for(int i=0;i<r;i++)for(int j=0;j<r;j++){
   if(a[p[i]]&bit(p[j]))g.a[i]|=bit(j);
   if(b[p[i]]&bit(p[j]))g.b[i]|=bit(j);
  }
  *this=g;
 }
 auto operator<=>(const Graph&)const=default;
};
struct Stats{L calls=0,hit=0,passed=0,full=0;};
struct Node{
 int r,exc,prev[M],order[M];
 Graph g;
 I d[M],K[M][M],row[M][M],offset[M],cost[M],low[M],limit;
 Div divs[M];
 Stats st;
 void build(const Graph& input,int count){
  r=count;g=input;exc=0;
  d[0]=4;divs[0].init(4);
  for(int i=0;i<r;i++){
   order[i]=i;prev[i]=-1;exc+=popcount(g.b[i]);
   for(int j=0;j<i;j++){
    if(g.equal(i,j))prev[i]=j;
    I z=0;for(int k=0;k<i;k++)z+=K[j][k]*(base+4*g.t(i,k));
    assert(z%4==0);row[i][j]=-z/4;
   }
   I e=d[i]*n;
   for(int j=0;j<i;j++)e+=row[i][j]*(base+4*g.t(i,j));
   assert(e>0 && e%4==0); e/=4;d[i+1]=e;divs[i+1].init(e);
   for(int j=0;j<i;j++){
    for(int k=0;k<=j;k++)K[k][j]=K[j][k]=divs[i].det(e,K[j][k],-row[i][j],row[i][k]);
    K[j][i]=K[i][j]=row[i][j];
   }
   K[i][i]=row[i][i]=d[i];
   I v=accumulate(row[i],row[i]+i+1,I(0))*base;
   assert(v%4==0);offset[i]=v/4;
  }
  if(r==n)return;
  exc/=2;
  for(int i=0;i<r;i++){
   I v=accumulate(K[i],K[i]+r,I(0))*base;
   assert(v%4==0);cost[i]=v/4;
  }
  sort(order,order+r,[&](int i,int j){return K[i][i]>K[j][j];});
  limit=floorRoot(d[r],n-r);
  I rounded=(limit<<38)/d[r];
  for(int i=0;i<r;i++)low[i]=(rounded*d[i+1])>>38;
  low[r-1]=limit;
 }
 static I dot(W a,W b,const I* v){
  I s=0;
  for(W x=a;x;x&=x-1)s+=v[countr_zero(x)];
  for(W x=b;x;x&=x-1)s+=(a&bit(countr_zero(x)))?v[countr_zero(x)]:-v[countr_zero(x)];
  return s;
 }
 bool maximal(W a,W b,I e){
  for(int j=0;j<r;j++){
   int i=order[j]; I z=cost[i]+dot(a,b,K[i]);
   if(divs[r].det(e,K[i][i],-z,z)>d[r])return false;
  }return true;
 }
 template<class F> void extend(int i,I e,W a,W b,int left,F& output){
  st.calls++;
  I z=offset[i]+dot(a,b,row[i]);
  I e0=divs[i].det(d[i+1],e,z,z);
  int tmax=2;
  if(prev[i]>=0){
   W u=bit(prev[i]);tmax=(a&u)?((b&u)?2:1):((b&u)?-1:0);
  }
  auto step=[&](I next,W x,W y,int l){
   if(next<=low[i])return;
   if(i+1<r){extend(i+1,next,x,y,l,output);return;}
   st.hit++;
   if(!maximal(x,y,next))return;
   st.passed++;
   output(x,y,next);
  };
  if(tmax>=0)step(e0,a,b,left);
  if(tmax>=1)step(e0-2*z-d[i],a|bit(i),b,left);
  if(left){
   step(e0+2*z-d[i],a,b|bit(i),left-1);
   if(tmax==2)step(e0-4*z-4*d[i],a|bit(i),b|bit(i),left-1);
  }
 }
 // Test Hasse product along the leading minors. Classes encoded as
 // parity of valuation, then nonsquareness (at two: odd residue mod 8).
 static int cls(I x,int p){
  int a=0;while(x%p==0){x/=p;a^=1;}
  if(p==2)return a*4+(int(x%8)>>1);
  int v=int(x%p),s=1;for(int t=(p-1)/2;t;t>>=1,v=v*v%p)if(t&1)s=s*v%p;
  return 2*a+(s==1?0:1);
 }
 static int sym(int a,int b,int p){
  if(p==2){
   int u=a%4,v=b%4;
   return (u*v+(a/4)*(v*(v+1)/2)+(b/4)*(u*(u+1)/2))&1;
  }
  return ((a/2)*(b/2)*((p-1)/2)+(a/2)*(b%2)+(b/2)*(a%2))&1;
 }
 static constexpr int primes[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
 int masks[15];
 bool local(I e){
  for(int k=0;k<15;k++){
   int p=primes[k];
   if(masks[k]<0){
    int a=0,h=0;
    for(int i=1;i<=r;i++){
     int b=cls(d[i],p);h^=sym(a,a^b,p);a=b;
    }
    masks[k]=0;
    for(int b=0;b<(p==2?8:4);b++)if((h^sym(a,a^b,p)^sym(b,b,p))==0)masks[k]|=1<<b;
   }
   if(masks[k]==(p==2?255:15))continue;
   if(!(masks[k]&(1<<cls(e,p))))return false;
  }
  return true;
 }
 struct P{I e; W a,b;};
 template<class F> void join(F& output){
  vector<P> v;
  fill_n(masks,15,-1);
  I best=0,ceiling=I(1)<<95;
  auto collect=[&](W a,W b,I e){
    if(e<=ceiling && local(e)){v.push_back({e,a,b});best=max(best,e);}
  };
  extend(0,n,0,0,excLimit-exc,collect);
  if(!best)return;
  ceiling=limit;
  mpz_t x,y;mpz_inits(x,y,nullptr);
  put(x,goal);put(y,d[r]);mpz_mul(x,x,y); put(y,best);mpz_fdiv_q(x,x,y);
  limit=get(x);mpz_clears(x,y,nullptr);
  I rounded=(limit<<38)/d[r];
  for(int i=0;i<r;i++)low[i]=(rounded*d[i+1])>>38;
  low[r-1]=limit;
  extend(0,n,0,0,excLimit-exc,collect);
  sort(v.begin(),v.end(),[](auto& a,auto& b){return a.e>b.e;});
  static const auto res=[](){array<bool,65520> t{};for(L j=0;j<t.size();j++)t[j*j%t.size()]=true;return t;}();
  for(size_t u=0;u<v.size() && v[u].e>ceiling;u++){
   auto [e,a,b]=v[u];
   I vec[M],sum=0;
   for(int i=0;i<r;i++){vec[i]=cost[i]+dot(a,b,K[i]);sum+=vec[i];}
   assert((d[r]-sum)%4==0);
   W split[M];int cnt=0;
   for(int i=0;i<r;i++)if(prev[i]<0){
    W q=0;for(int j=i;j<r;j++)if(g.equal(i,j))q|=bit(j);
    if(((q&a)&&(q&~a))||((q&b)&&(q&~b)))split[cnt++]=q;
   }
   for(size_t l=u;l<v.size();l++){
    auto [f,c,h]=v[l];
    int left=excLimit-exc-popcount(b)-popcount(h); if(left<0)continue;
    auto restore=[&](auto&& self,int s,W C,W H)->void{
     if(s<cnt){
      W q=split[s];
      if(!(((q&C)&&(q&~C))||((q&H)&&(q&~H)))){self(self,s+1,C,H);return;}
      int vals[M],k=0;
      for(W z=q;z;z&=z-1){W y=z&-z;vals[k++]=(y&C)?((y&H)?2:1):((y&H)?-1:0);}
      sort(vals,vals+k);
      do{
       W cc=C&~q,hh=H&~q; int j=0;
       for(W z=q;z;z&=z-1){W y=z&-z;int t=vals[j++];if(t>0)cc|=y;if(t==2||t==-1)hh|=y;}
       self(self,s+1,cc,hh);
      }while(next_permutation(vals,vals+k));
      return;
     }
     I z0=base*((d[r]-sum)/4)-dot(C,H,vec);
     for(int t=left?-1:0;t<=(left?2:1);t++){
      I z=z0+d[r]*t;I D=divs[r].det(e,f,z,z);
      if(D<=goal || !res[D%res.size()])continue;
      I lo=0,hi=I(1)<<46;
      while(hi-lo>1){I m=(lo+hi)>>1;if(m*m<=D)lo=m;else hi=m;}
      if(lo*lo!=D)continue;
      st.full++;
      Graph G=g;G.add(r,a,b);G.add(r+1,C|(t>0?bit(r):0),H|((t==2||t==-1)?bit(r):0));
      G.arrange(n);output(G);
     }
    };
    restore(restore,0,c,h);
   }
  }
 }
};
int main(int argc,char**argv){
 assert(argc==6);n=stoi(argv[1]);I cut=stoll(argv[2]);goal=cut*cut;
 base=n%4==3?-1:1;excLimit=stoi(argv[3]);
 assert(n>=3 && n<=29 && n%2==1 && excLimit>=0 && cut>0 && cut<(I(1)<<44));
 omp_set_num_threads(stoi(argv[4]));
 vector<Graph> q(1);q[0].add(0,0,0);
 cout<<"n "<<n<<" strict "<<decimal(cut)<<" excLimit "<<excLimit<<endl;
 cout<<"size calls above maximal square unique"<<endl;
 auto grow=[&](const vector<Graph>& q,int r){
  vector<Graph> out; L calls=0,hits=0,pass=0,squares=0;
  #pragma omp parallel reduction(+:calls,hits,pass,squares)
  {
   Node node;
   vector<Graph> tmp;
   auto send=[&](const Graph& g){tmp.push_back(g);};
   #pragma omp for schedule(dynamic,64)
   for(long long j=0;j<(long long)q.size();j++){
    node.build(q[j],r);
    if(r==n-2)node.join(send);
    else {
     auto append=[&](W a,W b,I){Graph h=q[j];h.add(r,a,b);h.arrange(r+1);send(h);};
     node.extend(0,n,0,0,excLimit-node.exc,append);
    }
   }
   calls+=node.st.calls;hits+=node.st.hit; pass+=node.st.passed;squares+=node.st.full;
   #pragma omp critical
   out.insert(out.end(),tmp.begin(),tmp.end());
  }
  sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
  cout<<(r==n-2?n:r+1)<<' '<<calls<<' '<<hits<<' '<<pass<<' '<<squares<<' '<<out.size()<<endl;
  return out;
 };
 int split=min(n-2,23);
 for(int r=1;r<split;r++)q=grow(q,r);
 vector<Graph> all;
 for(size_t j=0;j<q.size();j+=100000){
  cout<<"batch "<<j<<" / "<<q.size()<<endl;
  vector<Graph> b(q.begin()+j,q.begin()+min(q.size(),j+100000));
  for(int r=split;r<=n-2;r++)b=grow(b,r);
  all.insert(all.end(),b.begin(),b.end());
 }
 sort(all.begin(),all.end());all.erase(unique(all.begin(),all.end()),all.end());q.swap(all);
 ofstream f(argv[5]);assert(f);
 for(auto &g:q){
  Node node;node.build(g,n);
  f<<decimal(node.d[n]);
  for(int i=1;i<n;i++)for(int j=0;j<i;j++)f<<' '<<base+4*g.t(i,j);
  f<<'\n';
 }
 f.close();assert(f);cout<<"DONE "<<q.size()<<endl;
}
