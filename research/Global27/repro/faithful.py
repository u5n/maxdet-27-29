"""Fast independent execution of the arithmetic rules in Global27.

Generate a stand-alone translation unit from the published, unmodified
tree.cpp and minor.hpp. Uses exact cut numerator, at most one exception,
all pair transpositions (including nonadjacent twins), four-valued local
tests, and both orientations at ties. Enumerates sorted secondary profiles
up to the first-profile stabilizer by restoring contingency tables.
The fast run is auxiliary evidence only. It is not a proof in Lean.
"""
from pathlib import Path
import hashlib,runpy,sys
root=Path(__file__).resolve().parents[3]
raw=runpy.run_path(str(Path(__file__).with_name('raw_square.py')))
s=raw['source']
h=(root/'minor.hpp').read_text()
print('upstream minor.hpp SHA256',hashlib.sha256(h.encode()).hexdigest())
h=h.replace('I floorRoot(','''void fullgoal(mpz_t b){
  mpz_set_ui(b,198087192576ULL);mpz_mul_2exp(b,b,26);mpz_sub_ui(b,b,1);mpz_mul(b,b,b);
}
I floorRoot(''')
h=h.replace('put(a,d);put(b,goal);','put(a,d);fullgoal(b);')
h=h.replace('mpz_mul(a,a,b);mpz_root','mpz_mul(a,a,b);mpz_fdiv_q_2exp(a,a,52);mpz_root')
s=s.replace('#include "minor.hpp"',h)
s=s.replace(' bool equal(int', ''' bool swap_ok(int i,int j)const{
    W mask=~(bit(i)|bit(j));return !(((a[i]^a[j])|(b[i]^b[j]))&mask);
 }
 bool equal(int''')
s=s.replace('if(g.equal(i,j))prev','if(g.swap_ok(i,j))prev')
s=s.replace('if(g.equal(i,j))q','if(g.swap_ok(i,j))q')
s=s.replace('put(x,goal);put(y,d[r]);mpz_mul(x,x,y);', 'fullgoal(x);put(y,d[r]);mpz_mul(x,x,y);mpz_fdiv_q_2exp(x,x,52);')
s=s.replace('if(e<=ceiling)','if(e<=ceiling && local(e))')
a=s.index(' static int sym(');b=s.index(' static constexpr int primes',a)
s=s[:a]+''' static int mark(int p,int t){
   if(p==2){int u=t%4;return (u+((t/4)&&(u==1||u==2)?2:0))&3;}
   return !(t/2)?0:(p%4==3?(t&1?3:1):2*(t&1));
 }
'''+s[b:]
s=s.replace('h^=sym(a,a^b,p);','h+=mark(p,a^b);')
s=s.replace('if((h^sym(a,a^b,p)^sym(b,b,p))==0)','if(((h+mark(p,a^b)+mark(p,b))&3)==0)')
s=s.replace('for(size_t l=u;l<v.size();l++){','size_t first=u;while(first&&v[first-1].e==e)--first;for(size_t l=first;l<v.size();l++){')
a=s.index('      int vals[M]');b=s.index('      return;',a)
s=s[:a]+'''      int cnts[4]{};int group[M],nq=0;
      for(W z=q;z;z&=z-1){
        int j=countr_zero(z); W y=bit(j);group[nq++]=j;
        ++cnts[(y&C)?((y&H)?3:2):((y&H)?0:1)];
      }
      auto fill=[&](auto&& next,int at,W cc,W hh,int prev)->void{
        if(at==nq){self(self,s+1,cc,hh);return;}
        W u=bit(group[at]);
        if(!at||
            bool(a&u)!=bool(a&bit(group[at-1]))||bool(b&u)!=bool(b&bit(group[at-1])))prev=3;
        for(int val=prev;val>=0;--val)if(cnts[val]){
          --cnts[val];next(next,at+1,cc|(val>=2?u:0),hh|((val==0||val==3)?u:0),val);++cnts[val];
        }
      };
      fill(fill,0,C&~q,H&~q,3);
'''+s[b:]
s=s.replace('if(D<=goal ||','if(D<I(198087192576LL)*198087192576LL ||')
s=s.replace('inclusive witness threshold, at most one exceptional edge, NO local filtering',
    'inclusive witness threshold, exact floor, transpositions, Witt checks, ordered ties')
s=s.replace('75000:(r+1==24?75000:125000)','50000:(r+1==24?90000:150000)')
# Reduce actively retained memory. Once a prefix has emitted all its children,
# its vector will no longer be used when there is only a single batch.
s=s.replace('void walk(const Pool& A,','void walk(Pool& A,')
s=s.replace('   if(r==25)return;','   if(r<=22){Pool{}.swap(A);}\n   if(r==25)return;')
s=s.replace('  walk(Pool{Compact(init,1)},0,1,1);','  Pool root{Compact(init,1)};walk(root,0,1,1);')
s=s.replace('<<" squares "<<terminal.size()<<" "<<seconds()', '<<" squares "<<terminal.size()<<" core "<<sums[25].starts<<" visits "<<sums[25].calls<<" "<<seconds()')
if __name__=='__main__':
    with open(sys.argv[1],'x') as f:f.write(s)
print('generated C++ SHA256',hashlib.sha256(s.encode()).hexdigest())
