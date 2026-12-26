// Diagnostic only. Every supplied profile is decoded and its determinant
// recomputed. The bound of the proof is the original strict threshold.
#define main stages_main
#include "layers.cpp"
#undef main
#include <map>

I readInt(){
 string z;cin>>z;assert(cin);
 I n=0;for(char c:z){assert(c>='0'&&c<='9');n=n*10+c-'0';}
 return n;
}
bool square49(I x){
 static const auto res=[](){array<bool,65520> t{};for(L j=0;j<t.size();j++)t[j*j%t.size()]=true;return t;}();
 if(x<=goal*49 || x%49 || !res[x%res.size()])return false;
 I lo=0,hi=I(1)<<49;
 while(hi-lo>1){I m=(lo+hi)>>1;if(m*m<=x)lo=m;else hi=m;}
 return lo*lo==x && lo%7==0;
}
struct Final : Node{
 long boundPairs=0,coarse=0,bounded=0,modest=0,checks=0,grids=0,real=0,leaf=0,allActual=0,maxloss=0;
 void run(int index,int nprofiles,ostream &out,ostream *mask){
  vector<P> v(nprofiles);
  I D=d[r];
  assert(r==27);
  for(auto& a:v){
    a.e=readInt();I code=readInt();
    for(int u=r;u;){
      int t=int(code%16)-7;code/=16;
      assert(-7<=t&&t<=6);
      a.x[--u]=t;
    }
    assert(!code);
    I e=29;
    for(int i=0;i<r;i++){
      if(prev[i]>=0)assert(a.x[prev[i]]>=a.x[i]);
      I z=offset[i]+dot(a.x,row[i],i)+d[i]*a.x[i];
      e=divs[i].det(d[i+1],e,z,z);
    }
    assert(e==a.e);
  }
  assert(is_sorted(v.begin(),v.end(),[](auto&a,auto&b){return a.e>b.e;}));
  int group[M];W cells[M]{};
  for(int i=0;i<r;i++){
    group[i]=prev[i]<0?i:group[prev[i]];
    cells[group[i]]|=bit(i);
  }
  int start=0;
  for(int u=0;u<nprofiles&&v[u].e>limit;u++){
    auto [e,a]=v[u];
    I vec[M],sum=0;
    int first[M],low[M],weight[M]{};
    bool split[M]{};
    for(int i=0;i<r;i++){
      vec[i]=cost[i]+dot(a,K[i],r);sum+=vec[i];
      first[i]=prev[i]<0||a[i]!=a[prev[i]];
      split[group[i]]|=a[i]!=a[group[i]];
    }
    assert((D-sum)%4==0);
    for(int i=0;i<r;i++)if(i==group[i]){
      W w=cells[i],b=w;
      for(;w;w&=w-1){
        int j=countr_zero(w),l=31-countl_zero(b);
        b^=bit(l);weight[j]=a[j]-a[l];low[i]=a[j];
      }
    }
    mpz_t x,y;mpz_inits(x,y,nullptr);
    put(x,goal);put(y,D);mpz_mul(x,x,y);put(y,e);mpz_fdiv_q(x,x,y);I minf=get(x);mpz_clears(x,y,nullptr);
    while(start<u&&v[start].e>e)start++;
    for(int l=start;l<nprofiles&&v[l].e>minf;l++){
      auto [f,b]=v[l];
      st.pairs++;if(l>=u)boundPairs++;
      I z=(D-sum)/4-dot(b,vec,r);
      I N=49*divs[r].det(e,f,z,z);
      int loss=0,rough=0;
      for(int i=0;i<r;i++){
        loss+=weight[i]*b[i];
        rough+=abs(b[i])*(a[group[i]]-low[group[i]]);
      }
      assert(0<=loss&&loss<=rough);
      maxloss=max<long>(maxloss,loss);
      bool maybe=false,any=false,loose=false;
      // All Z obey 7 Z = 7 z + D h. The center h0 and its two
      // monotone rays cover all integers above the original cut.
      int h0=(-7*z)/D;
      // Split at the least integer above the vertex. Both rays must be monotone.
      if(I(h0)*D < -7*z)++h0;
      for(int delta:{-1,1}){
        for(int h=h0+(delta<0?-1:0);;h+=delta){
          I good=N-(14*z+D*h)*h;
          if(good<=goal*49)break;
          checks++;
          int residue=(h%7+7)%7;
          grids+=residue<=loss;
          if(!square49(good))continue;
          any=true;
          if(min(residue,7-residue)<=rough)loose=true;
          if(residue<=loss)maybe=true;
        }
      }
      coarse+=any;modest+=loose;
      if(any&&mask)(*mask)<<index<<" "<<u<<" "<<l<<char(10);
      if(!maybe)continue;
      bounded++;
      int pos[M],len=0;int count[M][14]{};
      bool mix[M]{};
      for(int i=0;i<r;i++)if(split[group[i]]&&b[i]!=b[group[i]])mix[group[i]]=true;
      for(int i=0;i<r;i++)if(mix[group[i]]){pos[len++]=i;count[group[i]][b[i]+7]++;}
      bool used=false;
      auto restore=[&](auto&& self,int s)->void{
        if(s<len){
          int i=pos[s],*q=count[group[i]],hi=first[i]?6:b[prev[i]];
          for(int t=-7;t<=hi;t++)if(q[t+7]){
            b[i]=t;q[t+7]--;self(self,s+1);q[t+7]++;
          }
          return;
        }
        allActual++;
        I z0=(D-sum)/4-dot(b,vec,r);
        I D0=divs[r].det(e,f,z0,z0);
        for(int t=-7;t<=6;t++){
          I value=D0-2*z0*t-D*t*t;
          if(!square49(49*value))continue;
          I lo=0,hi=I(1)<<46;
          while(hi-lo>1){I m=(lo+hi)>>1;if(m*m<=value)lo=m;else hi=m;}
          assert(lo*lo==value);
          I raw=0;for(int i=0;i<r;i++)raw=16*raw+b[i]+7;
          out<<index<<" "<<u<<" "<<l<<" "<<t<<" "<<decimal(raw)<<" "<<decimal(lo)<<'\n';
          leaf++;used=true;
        }
      };
      restore(restore,0);real+=used;
    }
  }
 }
};
int main(int argc,char**argv){
 assert(argc==3||argc==4);n=29;I cut=4429211904320LL;goal=cut*cut;base=1;excLimit=0;
 ofstream stats(argv[1]),out(argv[2]);
 ofstream mask;if(argc==4)mask.open(argv[3]);assert(stats&&out);
 int i,m,k;long c=0;
 while(cin>>i>>m>>k){
   Final f{};Graph g;
   for(int x=0;x<m;x++){
     int a,b,t;cin>>a>>b>>t;assert(0<=b&&b<a&&a<27&&-7<=t&&t<=6);
     g.z[a*(a-1)/2+b]=t;
   }
   f.build(g,27);f.run(i,k,out,argc==4?&mask:nullptr);
   stats<<i<<" "<<f.boundPairs<<" "<<f.st.pairs<<" "<<f.checks<<" "<<f.grids<<" "<<f.coarse<<" "
        <<f.modest<<" "<<f.bounded<<" "<<f.allActual<<" "<<f.real<<" "<<f.leaf<<" "<<f.maxloss<<'\n';
   if(++c%250==0){stats.flush();out.flush();}
 }
 cerr<<"completed "<<c<<" nonempty cores"<<endl;
 return 0;
}
