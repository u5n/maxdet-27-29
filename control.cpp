// Exercise each growth level on the known order-29 example, on both sides.
#define main enumerator_main
#include "order29.cpp"
#undef main
Graph select_block(const Graph& G,const vector<int>& p){
 Graph g;for(int i=1;i<int(p.size());i++)
  for(int j=0;j<i;j++)g.z[i*(i-1)/2+j]=G.t(p[i],p[j]);
 return g;
}
// Only a concrete permutation certifies a match. The first 22 positions
// of this control are fixed (18 isolates and the four leaves of a star).
bool same_control(const Graph& v,const Graph& ref){
 vector<int> p(29);iota(p.begin(),p.end(),0);
 do{if(select_block(v,p)==ref)return true;}while(next_permutation(p.begin()+22,p.end()));
 return false;
}
void test(const Graph& G,ofstream& out){
 Node a;a.build(G,n);I k=I(320)*13841287201;assert(a.d[n]==k*k);
 Div div;div.init(a.d[n]);I best=0;int lo=-1,hi=-1;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  I d=div.det(a.K[i][i],a.K[j][j],a.K[i][j],a.K[i][j]);
  if(d>best){lo=j;hi=i;best=d;}
 }
 vector<int> p;
 for(int i=0;i<n;i++)if(i!=lo&&i!=hi)p.push_back(i);
 auto core=select_block(G,p);
 a.build(core,27);assert(a.d[27]==best);
 int hits=0;Graph ref=G;ref.arrange(29);
 auto target=[&](const Graph& v){if(same_control(v,ref))hits++;};
 a.join(target);
 assert(hits>0);
 cout<<"maximum normalized 27-minor "<<decimal(best)<<" record hits "<<hits<<endl;
 for(int j=27;j>1;j--){
  Node b;b.build(select_block(G,p),j);
  int k=b.order[0],deleted=p[k];
  p.erase(p.begin()+k);
  Node c;c.build(select_block(G,p),j-1);
  Graph::Vec x{};
  for(int i=0;i<j-1;i++){
   x[i]=G.t(deleted,p[i]);
   for(int t=i;c.prev[t]>=0&&x[t]>x[c.prev[t]];t=c.prev[t])swap(x[t],x[c.prev[t]]);
  }
  bool ok=false;
  auto trial=[&](const Graph::Vec& v,I e){
   if(equal(v.begin(),v.begin()+j-1,x.begin())){ok=true;assert(e==b.d[j]);}
  };
  c.extend(0,n,trial);assert(ok);
 }
 out<<decimal(k*k);
 for(int i=1;i<n;i++)for(int j=0;j<i;j++)out<<' '<<1+4*G.t(i,j);
 out<<'\n';
}
int main(int argc,char**argv){
 assert(argc==3);n=29;base=1;
 I c=I(320)*13841287201-1;goal=c*c;
 ifstream f(argv[1]);ofstream o(argv[2]);assert(f&&o);
 int h; string line,rows[M];
 while(f>>h&&h!=n)for(int i=0;i<h;i++)f>>line;
 assert(h==n);
 for(int i=0;i<n;i++){f>>rows[i];assert(rows[i].size()==29);}
 for(int side=0;side<2;side++){
  W mask[M]{};
  for(int i=0;i<n;i++){
   for(int j=0;j<n;j++)if((side?rows[j][i]:rows[i][j])=='-')mask[i]|=bit(j);
   if(popcount(mask[i])%2)mask[i]^=bit(29)-1;
  }
  Graph G;
  for(int i=1;i<n;i++)for(int j=0;j<i;j++)
   G.z[i*(i-1)/2+j]=(28-2*popcount(mask[i]^mask[j]))/4;
  test(G,o);
 }
 cout<<"both record paths passed"<<endl;
}
