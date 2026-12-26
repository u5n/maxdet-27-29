// Untrusted generator for Archive27.  Every certificate is checked in Lean.
// Reuse the published integer inverse routine and the input reader.
#define main upstream_columns_main
#include "../../columns.cpp"
#undef main

using i64 = long long;

I gcd128(I a,I b) {
  if (a<0) a=-a;
  if (b<0) b=-b;
  while (b) { I rem=a%b; a=b; b=rem; }
  return a;
}

// Separate the target moment vector from the span of all profiles over F_31.
// The last coordinate squared is 1, so a separate constant is unnecessary.
vector<int> separate(const vector<vector<int>>& points, vector<int> y) {
  const int d=y.size();
  vector<vector<int>> rows(d);
  auto reduce=[&](vector<int>& v) {
    for (int& b:v) b=(b%31+31)%31;
    for (int i=0;i<d;i++) if (int u=v[i]) {
      if (rows[i].empty()) return i;
      for (int j=i;j<d;j++) v[j]=(v[j]+(31-u)*rows[i][j])%31;
    }
    return d;
  };
  for (auto v:points) {
    int i=reduce(v);
    if (i==d) continue;
    int a=1;
    while ((a*v[i])%31!=1) ++a;
    for (int& x:v) x=(a*x)%31;
    rows[i]=move(v);
  }
  int j=reduce(y);
  assert(j!=d);
  vector<int> f(d);
  f[j]=1;
  for (int i=j-1;i>=0;i--) if (!rows[i].empty()) {
    for (int k=i+1;k<=j;k++) f[i]+=(31-f[k])*rows[i][k];
    f[i]%=31;
  }
  return f;
}

// One non-negative separator.  Found by a linear program and rounded,
// then corrected by the smallest profile value on the last diagonal.
const vector<int> special{
  7,4,7,4,4,7,3,3,3,0,3,3,3,8,0,6,6,-1,4,4,-10,-1,6,6,4,4,-6,-6,
  6,-1,6,4,4,-6,-6,10,10,-4,10,10,10,-4,-4,-9,-10,-1,-1,-1,0,0,
  6,-4,6,10,-10,-1,-1,-1,0,0,6,6,-4,-10,10,-10,10,10,-4,10,10,
  -9,-4,-4,-10,10,10,-10,-4,10,10,10,10,-4,-9,-4,-10,-10,10,
  -10,-10,-1,-1,-1,0,0,-4,6,6,10,10,10,-10,10,8
};

struct Builder : Audit {
  i64 C[M][M]{},t=0,lin[M]{};
  int dualMatrix[M][M]{};
  V x{};
  int r=1;
  vector<vector<int>> points;

  void compact() {
    prepare();
    assert(d%6==0);
    I t0=d/6,g=t0;
    for(int i=0;i<m;i++) for(int j=0;j<m;j++)
      g=gcd128(g,(i==j?t0:0)-K[head[i]][head[j]]);
    assert(t0/g < (I(1)<<55));
    t=t0/g;
    I bound=3*t;
    for(int i=0;i<m;i++) for(int j=0;j<m;j++) {
      I e=((i==j?t0:0)-K[head[i]][head[j]])/g;
      assert(e>-(I(1)<<56)&&e<(I(1)<<56));
      C[i][j]=e;
      bound+=abs(C[i][j])*size[i]*size[j];
    }
    assert(bound<(I(1)<<61));
    for(int a=0;a<m;a++) if(size[a]==1) {
      swap(size[a],size[m-1]);
      swap(head[a],head[m-1]);
      for(int j=0;j<m;j++){swap(T[a][j],T[m-1][j]);swap(C[a][j],C[m-1][j]);}
      for(int j=0;j<m;j++){swap(T[j][a],T[j][m-1]);swap(C[j][a],C[j][m-1]);}
      for(int j=0;j<n;j++)
        if(idx[j]==a) idx[j]=m-1;
        else if(idx[j]==m-1) idx[j]=a;
      break;
    }
    assert(size[m-1]==1);
  }

  void visit(i64 delta) {
    if(delta) {
      // This choice of r keeps exactly the true zeros. Soundness in Lean
      // only uses the fact that true zeros pass the modular filter.
      r=max(r,1+countr_zero(L(delta)));
    } else {
      vector<int> v;
      for(int i=0;i<m;i++) for(int j=0;j<=i;j++) v.push_back(x[i]*x[j]);
      points.push_back(move(v));
    }
  }

  void dfs(int i,i64 remaining) {
    for(int a=i==m-1?1:-size[i];a<=size[i];a+=2) {
      x[i]=a;
      i64 next=remaining-a*(lin[i]+C[i][i]*a);
      if(i==0) {visit(next);continue;}
      for(int j=0;j<i;j++) lin[j]+=2*C[j][i]*a;
      dfs(i-1,next);
      for(int j=0;j<i;j++) lin[j]-=2*C[j][i]*a;
    }
  }

  void emit(int id,const string& line) {
    read(line,true);
    compact();
    dfs(m-1,3*t);
    int kind=points.empty()?0:id==3198?2:1;
    if(kind) {
      vector<int> y;
      for(int i=0;i<m;i++) for(int j=0;j<=i;j++) y.push_back(T[i][j]);
      auto f=kind==2?special:separate(points,y);
      assert(f.size()==y.size());
      auto score=[&](const vector<int>& v) {
        return inner_product(v.begin(),v.end(),f.begin(),0LL);
      };
      for(const auto& v:points) assert(kind==2?score(v)>=0:score(v)%31==0);
      assert(kind==2?score(y)==-588:score(y)%31!=0);
      int l=0;
      for(int i=0;i<m;i++) for(int j=0;j<=i;j++) dualMatrix[i][j]=f[l++];
    }

    vector<int> p(m);
    iota(p.begin(),p.end(),0);
    stable_sort(p.begin(),p.end()-1,[&](int i,int j){return size[i]>size[j];});
    rotate(p.begin(),p.end()-1,p.end());
    cout<<id<<' '<<k<<' '<<m<<' '<<t<<' '<<kind<<' '<<r<<' '<<points.size();
    for(int i:p) cout<<' '<<size[i];
    for(int u=0;u<n;u++) cout<<' '<<(find(p.begin(),p.end(),idx[u])-p.begin());
    for(int i:p) for(int j:p) cout<<' '<<(G[head[i]][head[j]]-24*(i==j));
    for(int i:p) for(int j:p) cout<<' '<<C[i][j];
    for(int i:p) for(int j:p) cout<<' '<<dualMatrix[i][j];
    cout<<'\n';
  }
};

int main(int argc, char **argv) {
  bool extensions = argc==2 && string(argv[1])=="--extensions";
  assert(argc==1 || extensions);
  n=27;
  string line;
  int i=0;
  while(getline(cin,line)) {
    if(i!=2761){ Builder b{}; b.emit(i,line); }
    i++;
  }
  assert(i==(extensions?22:3868));
}
