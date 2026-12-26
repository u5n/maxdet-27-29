#!/usr/bin/env python3
"""Sample legal secondary extensions using a largest-extension lower bound.

Generate a C++20 source file based on faithful.py. Its graph enumeration
stops after sampling order 18 and is used only to estimate search costs.
"""
import hashlib,sys,runpy
from pathlib import Path
s=runpy.run_path(str(Path(__file__).with_name("faithful.py")))["s"].split('#include <chrono>')[0]
s+=r'''
I lowered(I d,int r,I peak){
 mpz_t a,b; mpz_inits(a,b,nullptr); put(a,d);fullgoal(b);
 mpz_pow_ui(a,a,r-1);mpz_mul(a,a,b);mpz_fdiv_q_2exp(a,a,52);
 put(b,peak);mpz_pow_ui(b,b,r-1);mpz_fdiv_q(a,a,b);I x=get(a);
 mpz_clears(a,b,nullptr);return x;
}
int main(int argc,char**argv){
 n=27;base=-1;excLimit=1;I cut=198087192575LL;goal=cut*cut;
 vector<Graph> curr(1);curr[0].add(0,0,0);
 for(int r=1;r<19;r++){
    vector<Graph> next;int top=0;L tCalls=0,tOpt=0,tHit=0,tCount=0;
    vector<int> values;
    for(int k=0;k<(int)curr.size();k++){
       auto &g=curr[k];
       Node nd;nd.build(g,r);nd.st={};I peak=0;int num=0;
       auto emit=[&](W a,W b,I e){
          peak=max(peak,e);Graph q=g;q.add(r,a,b);q.arrange(r+1);next.push_back(q);num++;
       };
       nd.extend(0,n,0,0,1-nd.exc,emit);
       if(peak){
          top++;
          if(k%max(1,(int)curr.size()/300)==0){
             tCount++;tOpt+=num;
             I lim=lowered(nd.d[r],n-r,peak);
             I rounded=(lim<<38)/nd.d[r];
             for(int i=0;i<r;i++)nd.low[i]=(rounded*nd.d[i+1])>>38;
             nd.low[r-1]=lim;
             nd.st={};int size=0;
             auto collect=[&](W a,W b,I e){size++;};
             nd.extend(0,n,0,0,1-nd.exc,collect);
             tCalls+=nd.st.calls;tHit+=nd.st.passed;values.push_back(size);
          }
       }
    }
    sort(next.begin(),next.end());next.erase(unique(next.begin(),next.end()),next.end());
    sort(values.begin(),values.end());
    cout<<"r="<<r<<" count="<<curr.size()<<" poss="<<top<<" sampled="<<tCount<<" Primary="<<(1.*tOpt/tCount)<<" All="<<(1.*tHit/tCount)<<" Visits="<<(1.*tCalls/tCount)<<" quantile=";
    for(int j:{0,10,25,50,75,90,99})cout<<values[min(int(values.size())-1,int(values.size())*j/100)]<<",";
    cout<<values.back()<<endl;
    curr.swap(next);
 }
}
'''
if __name__=='__main__':
    with open(sys.argv[1],'x') as out:out.write(s)
print('generated survey C++ SHA256',hashlib.sha256(s.encode()).hexdigest())
