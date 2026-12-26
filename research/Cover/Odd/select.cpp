// Untrusted orientation and certificate finder. Only the displayed
// full candidate data and checked arithmetic implications enter Lean.
#define main upstream_columns_main
#include "../../../columns.cpp"
#undef main
using D=long long;
constexpr int p=1009;
int inv[p];
int residue(I z,D q){
  I x=z%q;
  return int(x);
}
D centered(I z,D q){
  D v=z%q;
  if(v>q/2)v-=q;
  if(v< -q/2)v+=q;
  return v;
}
I gcdI(I x,I y){
  if(x<0)x=-x;
  if(y<0)y=-y;
  while(y){I z=x%y;x=y;y=z;}
  return x;
}
struct Machine : Audit{
 // A rank over the prime field is used only to choose the input list.
 // An under-estimate can retain extra matrices. The output is never
 // assumed to cover every high matrix on the basis of this computation.
 bool retain(){
  int A[M][M]{},counts[M]{};
  bool blank=false;
  for(int i=0;i<n;i++){
    bool empty=true;
    for(int j=0;j<n;j++){
      A[i][j]=G[i][j]-28*(i==j);
      if(A[i][j]!=1)empty=false;
    }
    blank|=empty;
  }
  if(!blank)return true;
  int h=0;
  for(int i=0;i<n;i++){
    int t=h;
    while(t<n&&!A[t][i])t++;
    if(t==n)continue;
    swap(A[h],A[t]);
    int u=inv[(A[h][i]+p)%p];
    for(int l=i;l<n;l++)A[h][l]=A[h][l]*u%p;
    for(int k=h+1;k<n;k++)if(A[k][i]){
      int v=A[k][i];for(int l=i;l<n;l++)A[k][l]=(A[k][l]-v*A[h][l])%p;
    }
    h++;
  }
  if(iso>=2&&iso<=26&&28*(2*iso+h-31)-iso*iso>=-1)return false;
  for(int i=0;i<n;i++){
    int t=i;
    for(int j=0;j<i;j++){
      bool same=true;
      for(int l=0;l<n;l++)if(G[i][l]-28*(i==l)!=G[j][l]-28*(j==l)){same=false;break;}
      if(same){t=j;break;}
    }
    counts[t]++;
  }
  sort(counts,counts+n,greater<>());
  int f=0;
  for(int j=0;j<n&&counts[j]>1;j++){
    f+=counts[j];if(f>26)break;
    if(28*(2*f-2*j-2+h-29)-f*f>=-1)return false;
  }
  return true;
 }
 int iso=0;
 void parse(const string& line){
  const char*s=line.c_str();
  d=0;
  while(*s>='0'&&*s<='9')d=d*10+(*s++-'0');
  assert(*s==' ');s++;
  iso=0;
  for(int i=0;i<n;i++){
    G[i][i]=n;
    for(int j=0;j<i;j++){
      int sign=1;if(*s=='-'){sign=-1;s++;}
      int a=0;while(*s>='0'&&*s<='9')a=10*a+(*s++-'0');
      if(*s==' ')s++;
      G[i][j]=G[j][i]=sign*a;
      assert((sign*a-1)%4==0&&abs(a)<29);
    }
  }
  for(int i=0;i<n;i++){
    bool empty=true;for(int j=0;j<n;j++)if(i!=j&&G[i][j]!=1)empty=false;
    iso+=empty;
  }
 }
 bool findLift(int id,ostream& out){
  I a0=0,b0=I(1)<<45;
  while(b0-a0>1){I z=(b0+a0)/2;if(z*z<=d)a0=z;else b0=z;}
  assert(a0*a0==d);
  k=L(a0);
  prepare();
  D q=k;
  int h=0;D low=q;
  for(int i=0;i<n;i++){
   D r=q;for(int l=0;l<n;l++)r=gcd(r,centered(K[i][l],q));
   if(r<low){low=r;h=i;}
  }
  D base[M],v[M]{},w[M]{},b[M]{};
  for(int i=0;i<n;i++)base[i]=centered(K[h][i],2*q);
  int bound=min<D>(5000,q/low);
  for(int z=1;z<=bound;z++){
   D parity=0;
   for(int i=0;i<n;i++){
     b[i]=centered(b[i]+base[i],2*q);
     v[i]=centered(b[i],q);parity+=(b[i]-v[i])/q;
   }
   D sum=accumulate(v,v+n,0LL);
   for(int i=0;i<n;i++){
    w[i]=sum+28*v[i];
    for(int j=0;j<i;j++)if(G[i][j]!=1){
      D m=G[i][j]-1;w[i]+=m*v[j];w[j]+=m*v[i];
    }
   }
   I val=0;
   for(int i=0;i<n;i++)val+=I(w[i])*v[i];
   if(parity%2==0){
     int j=0;for(int i=0;i<n;i++)if(abs(w[i])>abs(w[j]))j=i;
     val+=I(q)*(29*q-2*abs(w[j]));
     v[j]+=w[j]<0?q:-q;
   }
   assert(val%(I(q)*q)==0);
   if(val>=29*I(q)*q)continue;
   I g=0;
   for(int i=0;i<n;i++)g=gcdI(g,K[h][i]);
   D cost=val/q/q;
   out<<id<<' '<<k<<' '<<cost<<' '<<decimal(g*z);
   for(int i=0;i<n;i++){
    I term=K[h][i]/g;
    if(term<0)out<<" -"<<decimal(-term);
    else out<<' '<<decimal(term);
   }
   for(int i=0;i<n;i++)out<<' '<<v[i];
   for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(G[i][j]!=1)
     out<<' '<<i<<' '<<j<<' '<<(G[i][j]-1)/4;
   out<<'\n';
   return true;
  }
  return false;
 }
};
int main(int argc,char**argv){
 assert(argc==4);n=29;
 ofstream all(argv[1]),out(argv[2]),left(argv[3]);assert(all&&out&&left);
 for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
 string s;int i=0,m=0,g=0;
 while(getline(cin,s)){
   Machine a{};a.parse(s);
   if(a.retain()){
    m++;all<<i<<'\n';
    if(!a.findLift(i,out))left<<i<<' '<<s<<'\n';else g++;
   }
   i++;
 }
 cout<<"input "<<i<<" retained "<<m<<" odd "<<g<<" left "<<m-g<<endl;
}
