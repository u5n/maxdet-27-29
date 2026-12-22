// Order 29. Full alphabet. No symmetry assumptions on the design.
#include "minor.hpp"
struct Graph{
 using Vec=array<int8_t,M>;
 array<int8_t,406> z{};
 int t(int i,int j)const{
  if(i==j)return 0;
  if(j>i)swap(i,j);
  return z[i*(i-1)/2+j];
 }
 void add(int r,const Vec& w){copy_n(w.begin(),r,z.begin()+r*(r-1)/2);}
 auto operator<=>(const Graph&)const=default;
 // Sort components of the graph of non-1 entries. Refinement only
 // reorders the data; keys are always the full lower triangle.
 void arrange(int r){
  L col[M]{},nc[M],sig[M]{},key[M]{};
  int parent[M],p[M],tw[M];W adj[M]{};
  for(int i=0;i<r;i++){
   parent[i]=p[i]=i;tw[i]=1;
   for(int j=0;j<i;j++)if(int x=t(i,j)){
    col[i]+=L(1)<<(4*(x+7)); col[j]+=L(1)<<(4*(x+7));
    adj[i]|=bit(j);adj[j]|=bit(i);
   }
  }
  W rest=bit(r)-1;
  while(rest){
   int root=countr_zero(rest);
   W todo=bit(root);
   while(todo){
    int i=countr_zero(todo);parent[i]=root;
    rest&=~bit(i); todo=(todo|adj[i])&rest;
   }
  }
  for(int k=0;k<5;k++){
   for(int i=0;i<r;i++){
    L v=col[i]*0x9e3779b97f4a7c15ULL;
    for(W x=adj[i];x;x&=x-1){int j=countr_zero(x);v+=col[j]*(t(i,j)+9);}
    nc[i]=(v^(v>>26))*0x517cc1b727220a95ULL;
   }
   copy_n(nc,r,col);
  }
  for(int i=0;i<r;i++){
   sig[parent[i]]+=col[i];
   for(int j=0;j<i;j++)if(col[i]==col[j] && adj[i]==adj[j]){
    bool match=true;
    for(W x=adj[i];x;x&=x-1)if(t(i,countr_zero(x))!=t(j,countr_zero(x)))match=false;
    if(match)tw[i]++,tw[j]++;
   }
  }
  for(int i=0;i<r;i++)key[i]=col[i];
  sort(p,p+r,[&](int i,int j){
   if(tw[i]!=tw[j])return tw[i]>tw[j];
   int a=parent[i],b=parent[j];
   if(sig[a]!=sig[b])return sig[a]<sig[b];
   if(a!=b)return a<b;
   return key[i]!=key[j]?key[i]<key[j]:i<j;
  });
  Graph h;
  for(int i=1;i<r;i++)for(int j=0;j<i;j++)h.z[i*(i-1)/2+j]=t(p[i],p[j]);
  *this=h;
 }
};
struct Stats{L calls=0,hit=0,passed=0,full=0,pairs=0;};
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
   order[i]=i;prev[i]=-1;
   for(int j=0;j<i;j++){
    bool eq=true;
    for(int k=0;k<r;k++)if(g.t(i,k)!=g.t(j,k)){eq=false;break;}
    if(eq)prev[i]=j;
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
 using V=Graph::Vec;
 V w{};
 static I dot(const V& x,const I* a,int m){
  I z=0;
  for(int i=0;i<m;i++)if(x[i])z+=a[i]*x[i];
  return z;
 }
 template<class F>void extend(int i,I e,F& emit){
  ++st.calls;
  I z=offset[i]+dot(w,row[i],i);
  I e0=divs[i].det(d[i+1],e,z,z);
  int hi=prev[i]<0?6:w[prev[i]];
  for(int t=-7;t<=hi;t++){
   I next=e0-2*z*t-d[i]*t*t;
   if(next<=low[i])continue;
   w[i]=t;
   if(i+1<r){extend(i+1,next,emit);continue;}
   st.hit++;
   bool ok=true;
   for(int j=0;j<r;j++){
    int v=order[j];I b=cost[v]+dot(w,K[v],r);
    if(divs[r].det(next,K[v][v],-b,b)>d[r]){ok=false;break;}
   }
   if(ok){st.passed++;emit(w,next);}
  }
 }
 struct P{I e;V x;};
 template<class F>void join(F& output){
  vector<P> v;
  fill_n(masks,15,-1);
  I best=0,ceiling=I(1)<<95;
  auto collect=[&](const V& x,I e){
    if(e<=ceiling && local(e)){v.push_back({e,x});best=max(best,e);}
  };
  extend(0,n,collect); if(!best)return;
  ceiling=limit;
  mpz_t x,y;mpz_inits(x,y,nullptr);
  put(x,goal);put(y,d[r]);mpz_mul(x,x,y);put(y,best);mpz_fdiv_q(x,x,y);
  limit=get(x);mpz_clears(x,y,nullptr);
  I rounded=(limit<<38)/d[r];
  for(int i=0;i<r;i++)low[i]=(rounded*d[i+1])>>38;
  low[r-1]=limit;
  extend(0,n,collect);
  sort(v.begin(),v.end(),[](auto& a,auto& b){return a.e>b.e;});
  static const auto res=[](){array<bool,65520> t{};for(L j=0;j<t.size();j++)t[j*j%t.size()]=true;return t;}();
  int group[M],first[M];
  for(int i=0;i<r;i++)group[i]=prev[i]<0?i:group[prev[i]];
  struct Bits{W mix=0,neg=0,pos=0;int8_t loss[M]{};bool simple=true;};
  vector<Bits> bits(v.size());
  W cells[M]{};
  for(int i=0;i<r;i++)cells[group[i]]|=bit(i);
  for(size_t j=0;j<v.size();j++){
   auto& p=bits[j];auto& a=v[j].x;
   for(int i=0;i<r;i++){
    if(a[i]!=a[group[i]])p.mix|=bit(group[i]);
    if(a[i]==-1)p.neg|=bit(i);else if(a[i]==1)p.pos|=bit(i);else if(a[i])p.simple=false;
   }
   for(W x=p.mix;x;x&=x-1){
    W q=cells[countr_zero(x)],b=q;
    for(;q;q&=q-1){int i=countr_zero(q),k=31-countl_zero(b);b^=bit(k);p.loss[i]=a[i]-a[k];}
   }
  }
  auto square=[&](I x)->bool{
   if(x<=goal*49 || !res[x%res.size()])return false;
   I lo=0,hi=I(1)<<49;
   while(hi-lo>1){I m=(lo+hi)>>1;if(m*m<=x)lo=m;else hi=m;}
   return lo*lo==x && lo%7==0;
  };
  for(size_t u=0;u<v.size() && v[u].e>ceiling;u++){
   auto [e,a]=v[u];
   I vec[M],sum=0;
   for(int i=0;i<r;i++){vec[i]=cost[i]+dot(a,K[i],r);sum+=vec[i];}
   assert((d[r]-sum)%4==0);
   bool cut[M]{};
   for(int i=0;i<r;i++){
    first[i]=prev[i]<0||a[i]!=a[prev[i]];
    if(a[group[i]]!=a[i])cut[group[i]]=true;
   }
   mpz_inits(x,y,nullptr);put(x,goal);put(y,d[r]);mpz_mul(x,x,y);put(y,e);
   mpz_fdiv_q(x,x,y);I minf=get(x);mpz_clears(x,y,nullptr);
   for(size_t l=u;l<v.size()&&v[l].e>minf;l++){
    auto [f,b]=v[l];st.pairs++;
    // Fast necessary test. Sorted profiles maximize their dot product.
    // Reversing the second in each cell minimizes it. Every intermediate
    // integer loss is allowed here; exact arrangements are restored below.
    auto& A=bits[u];auto& B=bits[l];
    int loss=0; I zbase=(d[r]-sum)/4;
    if(B.simple){
     for(W x=B.neg;x;x&=x-1)zbase+=vec[countr_zero(x)];
     for(W x=B.pos;x;x&=x-1)zbase-=vec[countr_zero(x)];
    }else zbase-=dot(b,vec,r);
    for(W x=A.mix&B.mix;x;x&=x-1){
     for(W q=cells[countr_zero(x)];q;q&=q-1){int i=countr_zero(q);loss+=A.loss[i]*b[i];}
    }
    assert(loss>=0);
    I Dbase=49*divs[r].det(e,f,zbase,zbase);
    bool possible=false;
    for(int h=0;h<=loss&&!possible;h++){
     I val=Dbase-(14*zbase+d[r]*h)*h;
     I c=98*zbase+14*d[r]*h,dec=49*d[r];
     if(square(val)){possible=true;break;}
     for(int dir : {-1,1}){
      I step=-dir*c-dec,q=val;
      for(int m=1;m<=(dir<0?7:6);m++){
       q+=step;
       if(q<=goal*49&&step<=0)break;
       if(square(q)){possible=true;break;}
       step-=2*dec;
      }
      if(possible)break;
     }
    }
    if(!possible)continue;
    int pos[M],len=0; int count[M][14]{};
    bool mix[M]{};
    for(int i=0;i<r;i++)if(cut[group[i]]&&b[i]!=b[group[i]])mix[group[i]]=true;
    for(int i=0;i<r;i++)if(mix[group[i]]){pos[len++]=i;count[group[i]][b[i]+7]++;}
    // Sort the second profile only where both the old columns
    // and the first profile agree. Restore every other placement.
    auto restore=[&](auto&& self,int s)->void{
     if(s<len){
      int i=pos[s],*q=count[group[i]],hi=first[i]?6:b[prev[i]];
      for(int t=-7;t<=hi;t++)if(q[t+7]){
       b[i]=t;q[t+7]--;self(self,s+1);q[t+7]++;
      }
      return;
     }
     I z0=(d[r]-sum)/4-dot(b,vec,r);
     I D0=divs[r].det(e,f,z0,z0);
     for(int t=-7;t<=6;t++){
      I D=D0-2*z0*t-d[r]*t*t;
      if(D<=goal||!res[D%res.size()])continue;
      I lo=0,hi=I(1)<<46;
      while(hi-lo>1){I m=(lo+hi)>>1;if(m*m<=D)lo=m;else hi=m;}
      if(lo*lo!=D)continue;
      st.full++; Graph h=g;h.add(r,a);b[r]=t;h.add(r+1,b);h.arrange(n);output(h);
     }
    };
    restore(restore,0);
   }
  }
 }
};
int main(int argc,char**argv){
 assert(argc==4);n=29;I cut=stoll(argv[1]);goal=cut*cut;
 base=n%4==3?-1:1;excLimit=0;
 assert(n>=3 && n<=29 && n%2==1 && excLimit>=0 && cut>0 && cut<(I(1)<<44));
 omp_set_num_threads(stoi(argv[2]));
 vector<Graph> q(1);
 cout<<"n "<<n<<" strict "<<decimal(cut)<<" all digits"<<endl;
 cout<<"size calls above maximal square unique pairs"<<endl;
 auto grow=[&](const vector<Graph>& q,int r){
  vector<Graph> out; L calls=0,hits=0,pass=0,squares=0,pairs=0;
  #pragma omp parallel reduction(+:calls,hits,pass,squares,pairs)
  {
   Node node;
   vector<Graph> tmp;
   auto send=[&](const Graph& g){tmp.push_back(g);};
   #pragma omp for schedule(dynamic,3)
   for(long long j=0;j<(long long)q.size();j++){
    node.build(q[j],r);
    if(r==n-2)node.join(send);
    else {
     auto append=[&](const Graph::Vec& v,I){Graph h=q[j];h.add(r,v);h.arrange(r+1);send(h);};
     node.extend(0,n,append);
    }
   }
   pairs+=node.st.pairs;calls+=node.st.calls;hits+=node.st.hit; pass+=node.st.passed;squares+=node.st.full;
   #pragma omp critical
   out.insert(out.end(),tmp.begin(),tmp.end());
  }
  sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
  cout<<(r==n-2?n:r+1)<<' '<<calls<<' '<<hits<<' '<<pass<<' '<<squares<<' '<<out.size()<<" "<<pairs<<endl;
  return out;
 };
 int split=26;
 for(int r=1;r<split;r++)q=grow(q,r);
 vector<Graph> all;
 for(size_t j=0;j<q.size();j+=2000){
  cout<<"batch "<<j<<" / "<<q.size()<<endl;
  vector<Graph> b(q.begin()+j,q.begin()+min(q.size(),j+2000));
  for(int r=split;r<=n-2;r++)b=grow(b,r);
  all.insert(all.end(),b.begin(),b.end());
 }
 sort(all.begin(),all.end());all.erase(unique(all.begin(),all.end()),all.end());q.swap(all);
 ofstream f(argv[3]);assert(f);
 for(auto &g:q){
  Node node;node.build(g,n);
  f<<decimal(node.d[n]);
  for(int i=1;i<n;i++)for(int j=0;j<i;j++)f<<' '<<base+4*g.t(i,j);
  f<<'\n';
 }
 f.close();assert(f);cout<<"DONE "<<q.size()<<endl;
 return 0;
}
