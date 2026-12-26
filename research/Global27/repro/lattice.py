"""Order 27 auxiliary enumerator with an interval test before restoration.

Only hints and comparison data. All key tests have separate mathematical
specifications, without relying on the C++ execution as a proof.
"""
from pathlib import Path
import runpy,sys,hashlib
s=runpy.run_path(str(Path(__file__).with_name('faithful.py')))['s']
s=s.replace('struct Stats{',r'''
static constexpr I record2=I(198087192576LL)*198087192576LL;
static L capped=0,tried=0,sieved=0,progress=0,totalProfiles=0;
static bool tooLarge(I limit,I k,I d){
    U a=Div::high(limit+1,k),b=Div::high(d,d);
    return a!=b?a>b:U(limit+1)*U(k)>U(d)*U(d);
}
static I common(I a,I b){
    if(b<0)b=-b;
    while(b){I r=a%b;a=b;b=r;}
    return a;
}
static double when();
struct Stats{''')
s=s.replace('  st.calls++;','''  if(!i&&tooLarge(limit,K[order[0]][order[0]],d[r])){capped++;return;}
  st.calls++;''')
s=s.replace('  if(!best)return;','''  if(!best)return;
  totalProfiles+=v.size();
''')
a=s.index('   size_t first=u;')
s=s[:a]+r'''   // Every displacement of the second profile preserves z modulo L.
   I L=d[r];
   for(int i=0;i<cnt;i++){
       W members=split[i];int first=countr_zero(members);
       for(W z=members&(members-1);z;z&=z-1)
           L=common(L,vec[first]-vec[countr_zero(z)]);
   }
   I q=d[r]/L;assert(0<q&&q<=840&&q*L==d[r]);
   // Rounding down here gives a weaker bound, sufficient to stop.
   assert(d[r]<(I(1)<<80));
   I lower=(((record2>>32)*d[r])/e)<<32;
'''+s[a:]
s=s.replace('    auto [f,c,h]=v[l];','''    auto [f,c,h]=v[l]; if(f<lower)break;''')
a=s.index('    auto restore=')
s=s[:a]+r'''    ++tried;
    if(cnt){
        auto worthwhile=[&](){
            // z = z0 + ell*L. No divisibility assumption on fictitious
            // displacements: score = q*D(ell) is an integer regardless.
            I z0=base*((d[r]-sum)/4)-dot(c,h,vec);
            I start=-z0/L-((-z0%L)<0);
            assert(-z0-start*L>=0 && -z0-start*L<L);
            I v0=q*divs[r].det(e,f,z0,z0);
            for(int dir:{-1,1}){
                for(I ell=start+(dir>0);;ell+=dir){
                    I score=v0-ell*(2*z0+ell*L);
                    if(score<q*record2)break;
                    if(!res[(score*q)%res.size()]) continue;
                    // The residue test is a superset test. Actual square
                    // verification is still made after exact restoration.
                    return true;
                }
            }
            return false;
        };
        if(!worthwhile()){++sieved;continue;}
    }
'''+s[a:]
s=s.replace('void walk(Pool& A,','''static double when(){ return seconds(); }
void walk(Pool& A,''')
s=s.replace('   if(r==25)return;','''   if(r==25){
     progress+=end-off;
     cout<<"  checked "<<progress<<" primaries "<<totalProfiles
         <<" tried "<<tried<<" sieved "<<sieved<<" capped "<<capped
         <<" terminals "<<terminal.size()<<" "<<when()<<endl;
     return;
   }''')
s=s.replace('transpositions, Witt checks, ordered ties','transpositions, Witt checks, ordered ties, cap and spacing')
if __name__=='__main__':
    with open(sys.argv[1],'x') as f:f.write(s)
    print('Interval C++ SHA256',hashlib.sha256(s.encode()).hexdigest())
