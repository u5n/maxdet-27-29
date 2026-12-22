#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <numeric>
#include <string>
#include <gmp.h>
#include <omp.h>
using namespace std;
using I=__int128_t; using U=__uint128_t; using W=uint32_t; using L=uint64_t;
constexpr int M=30;
int n,base,excLimit;
I goal;
string decimal(I a){return a<0?"-"+decimal(-a):a<10?to_string(int(a)):decimal(a/10)+char('0'+a%10);}
void put(mpz_t x,I d){assert(d>0);mpz_import(x,1,-1,16,0,0,&d);}
I get(mpz_t x){I a=0;assert(mpz_sgn(x)>=0 && mpz_sizeinbase(x,2)<100);mpz_export(&a,nullptr,-1,16,0,0,x);return a;}
I floorRoot(I d,int r){
 if(r==1)return goal;
 mpz_t a,b; mpz_inits(a,b,nullptr); put(a,d);put(b,goal);
 mpz_pow_ui(a,a,r-1);mpz_mul(a,a,b);mpz_root(a,a,r);I x=get(a);
 mpz_clears(a,b,nullptr);return x;
}
// Compute (ab-cd)/q, which is known to be integral by the minor identities.
// Below 2^92 in modulus. Drop v2(q) low bits, invert the odd part mod 2^128.
struct Div{
 unsigned shift; U inv;
 void init(I q){
  assert(q>0 && q<(I(1)<<90));
  shift=L(q)?countr_zero(L(q)):64+countr_zero(L(q>>64));
  U u=U(q)>>shift; inv=1;
  for(int i=0;i<7;i++)inv*=2-u*inv;
  assert(u*inv==1);
 }
 static U high(U a,U b){
  U al=L(a),bl=L(b),ah=a>>64,bh=b>>64;
  U m=ah*bl+((al*bl)>>64);
  return ah*bh+(m>>64)+((al*bh+L(m))>>64)-(I(a)<0?b:0)-(I(b)<0?a:0);
 }
 I det(I a,I b,I c,I d)const{
  U x=U(a)*U(b),y=U(c)*U(d),z=x-y;
  assert((z&((U(1)<<shift)-1))==0);
  U t=z>>shift;
  if(shift>32)t|=(high(a,b)-high(c,d)-(x<y))<<(128-shift);
  I ans=I(t*inv);
  if(shift<=32){U mask=(U(1)<<(127-shift))-1;ans=I((U(ans)&mask)-(U(ans)&(mask+1)));}
  assert(ans>-(I(1)<<92)&&ans<(I(1)<<92));
  return ans;
 }
};
inline W bit(int i){return W(1)<<i;}
