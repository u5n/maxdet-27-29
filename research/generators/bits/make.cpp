#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int N=29;
using Word=uint32_t;
using Bytes=array<unsigned char,N>;
using Plane=array<Word,N>;
using Shape=array<int,3>;
struct Encoded {
 int id;                 // zero-based index in the unedited text
 Bytes order;            // new indices -> old indices
 Plane p,q,r,z;
};
struct Machine{
  Plane p{},q{},r{},all{},basis{},transform{},nulls{},zs{};
  int t=0,m=0;
  Word active=0;
  int a[N][N]{};
  Bytes order{};
  int h=0;
  int nextInt(char*&c){
    while(*c==' ')c++;
    int sign=*c=='-'?(c++,-1):1,val=0;
    assert(*c>='0'&&*c<='9');
    while(*c>='0'&&*c<='9')val=val*10+*c++-'0';
    return sign*val;
  }
  void read(char*text){
    *this={};
    char*c=strchr(text,' ');assert(c);
    for(int i=0;i<N;i++)for(int j=0;j<i;j++){
      int e=nextInt(c);assert((e-1)%4==0);
      int x=(e-1)/4;
      assert(-4<=x&&x<=3);
      if(!x)continue;
      a[i][j]=a[j][i]=x;
      auto put=[&](Plane &u){u[i]|=1u<<j;u[j]|=1u<<i;};
      put(all);
      if(x&1)put(p);
      if(x&2)put(q);
      if(x&4)put(r);
    }
    for(int i=0;i<N;i++)if(all[i])active|=1u<<i;
    m=popcount(active);t=N-m;
  }
  void eliminate(){
    for(int i=0;i<N;i++){
      Word x=p[i],z=1u<<i;
      while(x){
        int j=countr_zero(x);
        if(!basis[j]){basis[j]=x;transform[j]=z;break;}
        x^=basis[j];z^=transform[j];
      }
    }
    for(int i=0;i<N;i++){
      Word x=1u<<i,z=0;
      for(int j=i;j<N;j++)if((x>>j)&1u){x^=basis[j];z^=transform[j];}
      nulls[i]=x;zs[i]=z;
    }
  }
  bool find(Word set,int rem,const Plane&ban){
    if(rem==0)return true;
    while(popcount(set)>=rem){
      int i=countr_zero(set);set&=set-1;
      order[h++]=i;
      if(find(set&~ban[i],rem-1,ban))return true;
      h--;
    }
    return false;
  }
  Shape classify(){
    if(t<2)return {};
    eliminate();
    Word seen=0;
    Plane group{};
    for(int i=0;i<N;i++)if(active>>i&1u){
      for(int j=0;j<N;j++)if(nulls[i]==nulls[j])group[i]|=1u<<j;
    }
    Plane ban3{},ban5{};
    for(int i=0;i<N;i++){
      if(!all[i])continue;
      ban3[i]=(p[i]^q[i])|(q[i]^r[i]);
      ban5[i]=(q[i]^r[i])|(q[i]&~p[i]);
    }
    for(int f=2;f<=m;f++){
      if(f*t<=28+f)continue;
      for(int w:{1,3,5,0}){
        if(w ? f*t<=29+(f-1)*w : (f-1)*t<=28)continue;
        seen=0;
        for(int i=0;i<N;i++)if(group[i]&&!(seen>>i&1u)){
          seen|=group[i];
          if(popcount(group[i])<f)continue;
          if(!w&&nulls[i])continue;
          if(find(group[i],f,w==1?all:w==3?ban3:w==5?ban5:Plane{}))
            return {m,f,w};
        }
      }
    }
    return {};
  }
  Encoded encode(int id,Shape sh){
    const auto [m,f,w]=sh;
    Word used=0;
    assert(h==f);
    for(int j=0;j<f;j++)used|=1u<<order[j];
    for(int i=0;i<N;i++)if((active&~used)>>i&1u)order[h++]=i;
    assert(h==m);
    for(int i=0;i<N;i++)if(!(active>>i&1u))order[h++]=i;
    assert(h==N);
    Encoded out{id,order,{},{},{},{}};
    auto perm=[&](Word x){
      Word y=0;
      for(int j=0;j<m;j++)y|=((x>>order[j])&1u)<<j;
      return y;
    };
    for(int i=0;i<m;i++){
      int u=order[i];
      out.p[i]=perm(p[u]);out.q[i]=perm(q[u]);out.r[i]=perm(r[u]);
      if(i<f)out.z[i]=perm(zs[u]^(w?zs[order[0]]:0));
    }
    for(int i=0;i<f;i++){
      Word x=0;
      for(int j=0;j<m;j++)if(out.z[i]>>j&1u)x^=out.p[j];
      assert(x==((1u<<i)^(w?1u:0u)));
      if(w)for(int j=0;j<i;j++)assert(abs(1+4*a[order[i]][order[j]])<=w);
    }
    return out;
  }
};
map<Shape,vector<Encoded>> packets;
int main(int argc,char**argv){
  assert(argc==2);
  string path=argv[1];
  FILE *left=fopen((path+"/left.txt").c_str(),"wb");assert(left);
  int rows=0,extra=0;
  char text[4096];
  while(fgets(text,sizeof(text),stdin)){
    Machine g;g.read(text);
    Shape sh=g.classify();
    if(sh[0])packets[sh].push_back(g.encode(rows,sh));
    else{fprintf(left,"%d %s",rows,text);extra++;}
    rows++;
  }
  fclose(left);
  FILE *pack=fopen((path+"/payload.bin").c_str(),"wb");assert(pack);
  ofstream info(path+"/groups.txt");
  int total=0;
  for(auto&[sh,rows]:packets){
    auto [m,f,w]=sh;total+=rows.size();
    info<<m<<' '<<f<<' '<<w<<' '<<rows.size()<<'\n';
    for(auto &a:rows){
      fwrite(&a.id,sizeof(int),1,pack);
      fwrite(a.order.data(),1,N,pack);
      for(auto u:{&a.p,&a.q,&a.r})fwrite(u->data(),sizeof(Word),m,pack);
      fwrite(a.z.data(),sizeof(Word),f,pack);
    }
  }
  fclose(pack);
  cout<<"total "<<rows<<" packed "<<total<<" buckets "<<packets.size()<<" remaining "<<extra<<"\n";
  assert(total+extra==rows);
}
