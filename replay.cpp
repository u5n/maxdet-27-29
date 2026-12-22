// Independent terminal test. No includes from the generators or first column test.
// g++ -std=c++20 -O3 -fopenmp -march=native replay.cpp -o replay
// replay n threads plain-leaf-file [keep-controls]
#ifdef NDEBUG
#error assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
#include <omp.h>
using namespace std;
using I=__int128_t;
using L=int64_t;
using U=uint64_t;
constexpr int N=29;
using Matrix=int[N][N];
using Exact=I[N][N];
using Flag=array<L,3>;
using Key=array<L,4>;
int n;
struct Record{
 array<signed char,406> z;
 L k;
 Key key;
 array<Flag,N> need;
 void expand(Matrix& A)const{
   int u=0;
   for(int i=0;i<n;i++){
     for(int j=0;j<i;j++)A[i][j]=A[j][i]=z[u++];
     A[i][i]=n;
   }
 }
 void read(const string& row){
   const char* p=row.data();
   I d=0;
   while(*p>='0'&&*p<='9')d=d*10+(*p++-'0');
   k=0;
   for(int j=44;j>=0;j--){
     L t=k+(L(1)<<j);
     if(I(t)*t<=d)k=t;
   }
   assert(k>0&&I(k)*k==d);
   for(int u=0;u<n*(n-1)/2;u++){
     while(*p==' ')++p;
     bool neg=*p=='-';if(neg)p++;
     int x=0;while(*p>='0'&&*p<='9')x=x*10+(*p++-'0');
     x=neg?-x:x;
     assert(abs(x)<n&&(n-x)%4==0);z[u]=x;
   }
   assert(!*p||*p=='\r');
 }
 void prepare(){
   Matrix A;expand(A);key={k,0,0,0};
   for(int i=0;i<n;i++){
     Flag f{};
     for(int j=0;j<n;j++){
       int a=0;
       for(int l=0;l<n;l++)a+=A[i][l]*A[j][l];
       f[0]+=A[i][j]*A[i][j];f[1]+=A[i][j]*a;f[2]+=L(a)*a;
     }
     for(int j=0;j<3;j++)key[1+j]+=f[j];
     need[i]=f;
   }
 }
};
// Solve A K = 4 k^2 I separately modulo three primes by Gauss-Jordan.
// CRT only suggests a candidate. Every entry of A K is verified over Z.
template<int P> bool append(const Matrix& A,L k,Exact& K,I& M){
  auto inverse=[](L x){
     L y=1;
     for(int v=P-2;v;v/=2){if(v&1)y=y*x%P;x=x*x%P;}
     return y;
  };
  if(k%P==0)return false;
  alignas(64) int t[N][64]{};
  const int rhs=I(4)*k*k%P;
  for(int i=0;i<n;i++){
    for(int j=0;j<n;j++)t[i][j]=A[i][j]<0?A[i][j]+P:A[i][j];
    t[i][32+i]=rhs;
  }
  for(int j=0;j<n;j++){
    int v=j;while(v<n&&!t[v][j])v++;
    if(v==n)return false;
    if(v!=j)swap(t[v],t[j]);
    L r=inverse(t[j][j]);
    for(int h=j;h<32+n;h++)t[j][h]=r*t[j][h]%P;
    assert(t[j][j]==1);
    for(int i=0;i<n;i++)if(i!=j&&t[i][j]){
       L b=P-t[i][j];
       for(int h=j;h<32+n;h++)t[i][h]=(t[i][h]+b*t[j][h])%P;
    }
  }
  L inv=inverse(M%P);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    L r=(t[i][32+j]+P-L(K[i][j]%P))%P;
    K[i][j]+=M*(r*inv%P);
  }
  M*=P;return true;
}
void reconstruct(const Matrix& A,L k,Exact& K){
  I M=1;
  int got=append<1000000007>(A,k,K,M);
  got+=append<1000000009>(A,k,K,M);
  got+=append<998244353>(A,k,K,M);
  if(got<3)got+=append<1004535809>(A,k,K,M);
  if(got<3)got+=append<985661441>(A,k,K,M);
  assert(got==3&&M>(I(1)<<88));
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(2*K[i][j]>M)K[i][j]-=M;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    I q=0;for(int l=0;l<n;l++)q+=A[i][l]*K[l][j];
    assert(q==(i==j?I(4)*k*k:0));
  }
}
struct Checker{
 Matrix A{};
 Exact K{};
 int m=0,g[N]{},cnt[N]{},rankInGroup[N]{},first[N]{};
 L k,w[N]{},stride[N]{};
 vector<Flag> have;
 int x[N]{};
 L reduce(I u)const{L t=u%(2*k);return t<0?t+2*k:t;}
 void test(){
    I norm=0;
    for(int i=0;i<n;i++){
      I q=0;for(int j=0;j<n;j++)q+=K[i][j]*x[j];
      if(q%(2*k))return;
      norm+=q*x[i];
    }
    if(norm!=I(4)*k*k)return;
    // Successive matrix-vector products, avoiding a matrix-power table.
    L a[N],b[N];copy_n(x,n,a);
    Flag flag{};
    for(int p=0;p<3;p++){
      for(int i=0;i<n;i++){
        L u=0;for(int j=0;j<n;j++)u+=A[i][j]*a[j];
        b[i]=u;flag[p]+=u*x[i];
      }
      copy_n(b,n,a);
    }
    have.push_back(flag);
 }
 void solve(const Record& r){
   r.expand(A);k=r.k;reconstruct(A,k,K);
   // Combine equal rows after a diagonal subtraction. At order 29
   // isolate each two-vertex component of the graph of non-1 edges:
   // the two rows agree after changing their diagonals to the edge
   // value. Swapping its ends fixes A, as does any permutation
   // within one of the original equal-row groups.
   // Signs in a group are represented by the number of plus signs.
   int diag[N],neighbor[N]{},degree[N]{};
   for(int i=0;i<n;i++){
     diag[i]=n%4==1?n-1:n-3;
     for(int j=0;j<n;j++)if(i!=j&&A[i][j]!=1){neighbor[i]=j;degree[i]++;}
   }
   if(n==29)for(int i=0;i<n;i++)if(degree[i]==1&&degree[neighbor[i]]==1)
     diag[i]=n-A[i][neighbor[i]];
   for(int i=0;i<n;i++){
     int v=0;
     for(;v<m;v++){
       int j=first[v],h=0;
       while(h<n&&A[i][h]-diag[i]*(h==i)==A[j][h]-diag[j]*(h==j))++h;
       if(h==n)break;
     }
     if(v==m)first[m++]=i;
     g[i]=v;rankInGroup[i]=cnt[v]++;
   }
   U state=741103;
   L coeff[N];
   for(int i=0;i<n;i++){state=state*6364136223846793005ULL+1;coeff[i]=1+(state>>40);}
   L origin=0;
   for(int j=0;j<n;j++){
     I z=0;
     for(int i=0;i<n;i++)z+=K[i][j]*coeff[g[i]];
     L v=reduce(z);
     if(first[g[j]]==j)w[g[j]]=reduce(2*v);
     else assert(w[g[j]]==reduce(2*v));
     origin=reduce(origin+v);
   }
   // The linear combination is constant on each group. Require that
   // the first group contains a plus sign, using the overall sign flip.
   L prod=1;
   for(int i=0;i<m;i++){stride[i]=prod;prod*=cnt[i]+1;}
   assert(prod<=L(1)<<29);
   int mid=0;
   while(mid+1<m&&stride[mid+1]*stride[mid+1]<=prod)++mid;
   int buckets=1;
   while(buckets<2*stride[mid])buckets+=buckets;
   vector<int> head(buckets,-1);
   struct Half{L value,code;int next;};
   vector<Half> left;left.reserve(stride[mid]);
   auto bucket=[&](L v){return int(((U(v)*0x9e3779b97f4a7c15ULL)>>29)&(buckets-1));};
   auto enumerate=[&](auto&& self,int i,int stop,L val,L code,bool save)->void{
     if(i<stop){
       for(int v=0;v<=cnt[i];v++){
         if(i||v)self(self,i+1,stop,val,code,save);
         val+=w[i];if(val>=2*k)val-=2*k;code+=stride[i];
       }
       return;
     }
     if(save){
       int& h=head[bucket(val)];left.push_back({val,code,h});h=int(left.size())-1;
     }else{
       L value=origin-val;if(value<0)value+=2*k;
       for(int j=head[bucket(value)];j>=0;j=left[j].next)if(value==left[j].value){
          L merged=code+left[j].code;
          int plus[N];
          for(int a=0;a<m;a++){plus[a]=merged%(cnt[a]+1);merged/=cnt[a]+1;}
          for(int i=0;i<n;i++)x[i]=rankInGroup[i]<plus[g[i]]?1:-1;
          test();
       }
     }
   };
   enumerate(enumerate,0,mid,0,0,true);enumerate(enumerate,mid,m,0,0,false);
   sort(have.begin(),have.end());have.erase(unique(have.begin(),have.end()),have.end());
 }
};
int main(int argc,char**argv){
 assert(argc==4||argc==5);
 n=stoi(argv[1]);assert(n==27||n==29);
 omp_set_num_threads(stoi(argv[2]));
 ifstream in(argv[3]);assert(in);
 vector<Record> rows;string line;
 while(getline(in,line)){Record r{};r.read(line);rows.push_back(r);}
 assert(in.eof()&&!rows.empty());
 const int nr=rows.size();
 #pragma omp parallel for schedule(static)
 for(int i=0;i<nr;i++)rows[i].prepare();
 vector<int> ids(nr);iota(ids.begin(),ids.end(),0);
 sort(ids.begin(),ids.end(),[&](int i,int j){return rows[i].key<rows[j].key;});
 int empty=0,fail=0,open=0;
 for(int off=0;off<nr;off+=25000){
   #pragma omp parallel for reduction(+:empty,fail,open) schedule(dynamic,2)
   for(int u=off;u<min(nr,off+25000);u++){
      const auto& a=rows[ids[u]];
      Checker c{};c.solve(a);
      if(c.have.empty()){empty++;continue;}
      int j=u;while(j>0&&rows[ids[j-1]].key==a.key)j--;
      bool ok=false;
      for(;j<nr&&rows[ids[j]].key==a.key;j++){
        bool candidate=true;
        for(int z=0;z<n;z++){
          auto f=rows[ids[j]].need[z];
          if(!binary_search(c.have.begin(),c.have.end(),f)){candidate=false;break;}
        }
        if(candidate){ok=true;break;}
      }
      if(ok){
        if(argc==4)assert(n==27&&a.k==198087192576LL&&ids[u]==2761);
        open++;
        #pragma omp critical
        cout<<"survivor "<<ids[u]<<" "<<a.k<<endl;
      }else fail++;
   }
   cout<<min(nr,off+25000)<<" / "<<nr<<" empty "<<empty<<" missing "<<fail<<" live "<<open<<endl;
 }
 assert(empty+fail+open==nr);
 if(argc==4)assert(open==(n==27?1:0));
}
