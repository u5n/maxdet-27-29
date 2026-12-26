// Second finite check of the Solomon census. This program consumes no
// solution files. It works with row masks and computes actual dot products.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using U = std::uint32_t;
using W = std::uint64_t;
using Table = std::array<int,18>;
using Perm = Table;
using Core = std::array<U,18>;
using Matrix = std::array<U,29>;
using Key = std::pair<int,Core>;
constexpr U top = (1u << 18) - 1;
constexpr U edge[] = {3,5,6,9,10,12};
U tag(const Table& t, int k) {
  return edge[t[k]] | (16u << (k/6)) | (128u << (k/2%3));
}

struct Listing {
  std::set<Table> pool;
  Table curr{};
  int e[6]{}, c[3][4]{}, d[3][4]{};

  // Each of nine cells has two edges, with repetitions initially allowed.
  // Enforce all eighteen degree-three edges or margins by upper bounds.
  void visit(int k) {
    if (k == 18) {
      for (int a=0; a<6; ++a) assert(e[a]==3);
      for (int u=0; u<3; ++u) for (int b=0; b<4; ++b)
        assert(c[u][b]==3 && d[u][b]==3);
      for (int i=0; i<18; i+=2) assert(curr[i]!=curr[i+1]);
      assert(pool.insert(curr).second);
      return;
    }
    int r=k/6, s=k/2%3;
    for (int a=(k%2 ? curr[k-1] : 0); a<6; ++a) {
      if (e[a]==3) continue;
      U mask=edge[a];
      int x=std::countr_zero(mask), y=std::countr_zero(mask & (mask-1));
      if (c[r][x]==3 || c[r][y]==3 || d[s][x]==3 || d[s][y]==3) continue;
      ++e[a]; ++c[r][x]; ++c[r][y]; ++d[s][x]; ++d[s][y];
      curr[k]=a;
      visit(k+1);
      --e[a]; --c[r][x]; --c[r][y]; --d[s][x]; --d[s][y];
    }
  }
};

struct Orbit {
  Table rep;
  std::vector<Perm> stabilizer;
};

// Once sorted within a cell, a table has a unique order of point labels.
// Each map stored here is a forward image of the representative positions.
using Transport = std::pair<int,Perm>;
std::map<Table,std::vector<Transport>> transports;

std::vector<Orbit> orbits() {
  Listing a;
  a.visit(0);
  std::cout << "Legal label sets " << a.pool.size() << std::endl;
  assert(a.pool.size()==7896);
  std::vector<Orbit> answer;
  while (!a.pool.empty()) {
    Table t=*a.pool.begin();
    std::set<Table> orbit;
    Orbit part{t,{}};
    std::array<int,4> b{0,1,2,3};
    std::array<int,3> c{0,1,2}, d=c;
    do {
      int e[6];
      for (int j=0; j<6; ++j) {
        U m=0;
        for (int i=0; i<4; ++i) if (edge[j]>>i & 1) m |= 1u<<b[i];
        e[j]=std::find(edge,edge+6,m)-edge;
        assert(e[j]<6);
      }
      do {
        do {
          for (int swap=0; swap<2; ++swap) {
            Table dst{};
            Perm fwd{};
            for (int i=0; i<18; i+=2) {
              int r=i/6, s=i/2%3;
              int j=swap ? 6*d[s]+2*c[r] : 6*c[r]+2*d[s];
              int x=e[t[i]], y=e[t[i+1]];
              fwd[i]=j+(x>y);
              fwd[i+1]=j+(x<y);
              dst[fwd[i]]=x;
              dst[fwd[i+1]]=y;
            }
            assert(a.pool.count(dst));
            orbit.insert(dst);
            transports[dst].push_back({answer.size(),fwd});
            if (dst==t) part.stabilizer.push_back(fwd);
          }
        } while (std::next_permutation(d.begin(),d.end()));
      } while (std::next_permutation(c.begin(),c.end()));
    } while (std::next_permutation(b.begin(),b.end()));
    assert(orbit.size()*part.stabilizer.size()==1728);
    for (const auto& w:orbit) assert(a.pool.erase(w)==1);
    answer.push_back(part);
  }
  assert(answer.size()==20 && transports.size()==7896);
  return answer;
}

int dot(U x, U y) { return 29 - 2*std::popcount(x^y); }
int gram(int i, int j) {
  if (i==j) return 29;
  if (i>j) std::swap(i,j);
  if (18<=i && i<22 && j==28) return -3;
  if (22<=i && i<25 && 25<=j && j<28) return 5;
  return 1;
}

void check(const Matrix& rows, int start) {
  for (int i=start; i<29; ++i)
    for (int j=start; j<i; ++j) assert(dot(rows[i],rows[j])==gram(i,j));
}

Matrix transpose(const Matrix& rows) {
  Matrix r{};
  for (int i=0; i<29; ++i) for (int j=0; j<29; ++j)
    if (rows[i]>>j & 1) r[j] |= 1u<<i;
  return r;
}

struct Bits {
  static constexpr int words=24, cap=words*64;
  W x[words]{};
  void put(int v) { x[v/64] |= W(1)<<(v%64); }
  void erase(int v) { x[v/64] &= ~(W(1)<<(v%64)); }
  int first(int start=0) const {
    for (int i=start/64; i<words; ++i)
      if (x[i]) return 64*i+std::countr_zero(x[i]);
    return cap;
  }
  void remove(const Bits& b) {
    for (int i=0; i<words; ++i) x[i] &= ~b.x[i];
  }
  Bits intersect(const Bits& b) const {
    Bits out;
    for (int i=0; i<words; ++i) out.x[i]=x[i]&b.x[i];
    return out;
  }
};

struct Graph {
  Matrix matrix{};
  std::vector<U> vertices;
  std::map<U,U> full;
  std::vector<Bits> edges;
  std::set<Core> raw;
  std::size_t nodes=0;

  explicit Graph(const Table& t) {
    matrix[28]=2047u<<18;
    for (int i=18; i<28; ++i) {
      U m=1u<<28;
      for (int k=0; k<18; ++k) if (tag(t,k)>>(i-18)&1) m |= 1u<<k;
      int lo=i<22 ? 18 : (i<25 ? 22 : 25);
      int hi=i<22 ? 22 : (i<25 ? 25 : 28);
      for (int k=lo; k<hi; ++k) if (k!=i) m |= 1u<<k;
      matrix[i]=m;
    }
    check(matrix,18);
    // Every seven-subset, every label and all eleven scalar products.
    for (U m=0; m<=top; ++m) if (std::popcount(m)==7) {
      for (auto b:edge) for (int c=22; c<25; ++c) for (int d=25; d<28; ++d) {
        U x=m | (b<<18) | (1u<<c) | (1u<<d);
        bool ok=true;
        for (int i=18; i<29 && ok; ++i) ok=(dot(matrix[i],x)==1);
        if (!ok) continue;
        assert(full.emplace(m,x).second);
        vertices.push_back(x);
      }
    }
    int n=vertices.size();
    assert(n<=Bits::cap);
    edges.resize(n);
    Bits root;
    for (int i=0; i<n; ++i) {
      root.put(i);
      for (int j=0; j<i; ++j) if (dot(vertices[i],vertices[j])==1) {
        edges[i].put(j); edges[j].put(i);
      }
    }
    descend(root,0);
  }

  void descend(Bits p, int k) {
    ++nodes;
    if (k==18) {
      check(matrix,0);
      check(transpose(matrix),0);
      Core key{};
      for (int i=0; i<18; ++i) key[i]=matrix[i]&top;
      std::sort(key.begin(),key.end());
      assert(raw.insert(key).second);
      return;
    }
    // Each color class is an independent set. Every clique in the
    // remaining prefix uses at most one vertex in each color.
    int order[Bits::cap], color[Bits::cap], n=0, used=0;
    Bits sample=p;
    while (sample.first()<Bits::cap) {
      ++used;
      Bits next=sample;
      int v=next.first();
      while (v<Bits::cap) {
        order[n]=v;
        color[n++]=used;
        sample.erase(v);
        next.erase(v);
        next.remove(edges[v]);
        v=next.first(v);
      }
    }
    while (n>0 && k+color[n-1]>=18) {
      int v=order[--n];
      matrix[k]=vertices[v];
      p.erase(v);
      descend(p.intersect(edges[v]),k+1);
    }
  }
};

Core transform(const Core& u, const Perm& perm) {
  Core r{};
  for (int i=0; i<18; ++i)
    for (int j=0; j<18; ++j) if (u[i]>>j & 1) r[i] |= 1u<<perm[j];
  std::sort(r.begin(),r.end());
  return r;
}

Key opposite(const Core& key, const Graph& graph) {
  // For the transpose, its column labels are the old row labels.
  std::array<std::pair<int,int>,18> order{};
  Core at{};
  for (int i=0; i<18; ++i) {
    U val=graph.full.at(key[i])>>18;
    int c=std::countr_zero(val&112)-4, d=std::countr_zero(val&896)-7;
    int e=std::find(edge,edge+6,val&15)-edge;
    order[i]={(3*c+d)*6+e,i};
    for (int j=0; j<18; ++j) if (key[i]>>j&1) at[j] |= 1u<<i;
  }
  std::sort(order.begin(),order.end());
  Table t{};
  for (int i=0; i<18; ++i) {
    assert(order[i].first/6==i/2);
    t[i]=order[i].first%6;
  }
  Key best{20,{}};
  for (const auto& [k,p]:transports.at(t)) {
    Perm perm{};
    for (int i=0; i<18; ++i) perm[order[p[i]].second]=i;
    best=std::min(best,Key{k,transform(at,perm)});
  }
  return best;
}

Key reflection(const Core& key, const Table& t) {
  // Complementing an edge reverses its ordinal in {0,...,5}.
  // Hence both edges of each cell exchange their sorted positions.
  Table target{};
  for (int i=0; i<18; ++i) target[i]=5-t[i^1];
  Key best{20,{}};
  for (const auto& [k,p]:transports.at(target)) {
    Perm perm{};
    for (int i=0; i<18; ++i) perm[p[i]^1]=i;
    best=std::min(best,Key{k,transform(key,perm)});
  }
  return best;
}
} // namespace

int main(int argc, char** argv) {
  if (argc!=4) throw std::invalid_argument("Usage: check_graph raw.txt representatives.txt reflection.txt");
  std::ofstream raw(argv[1]), reps(argv[2]);
  std::ofstream refl(argv[3]);
  refl.exceptions(std::ios::failbit | std::ios::badbit);
  raw.exceptions(std::ios::failbit | std::ios::badbit);
  reps.exceptions(std::ios::failbit | std::ios::badbit);
  auto labels=orbits();
  std::map<Key,int> ids;
  std::map<Key,Key> paired;
  std::map<Key,std::pair<int,Key>> records;
  int count=0;
  for (int index=0; index<(int)labels.size(); ++index) {
    const auto& r=labels[index];
    Graph g(r.rep);
    std::cout << "Graph " << index << " vertices " << g.vertices.size()
              << " nodes " << g.nodes << " cliques " << g.raw.size() << std::endl;
    count+=g.raw.size();
    for (const auto& key:g.raw) {
      raw << index;
      for (auto x:key) raw << ' ' << x;
      raw << '\n';
      // Direct fixed-point calculation for each candidate. No quotient
      // labels from the Python enumeration are read by this program.
      int order=0;
      bool first=true;
      for (const auto& p:r.stabilizer) {
        Core image=transform(key,p);
        assert(g.raw.count(image));
        if (image==key) ++order;
        if (image<key) first=false;
      }
      if (!first) continue;
      Key k{index,key};
      ids.emplace(k,ids.size());
      records.emplace(k,std::pair{order,opposite(key,g)});
      paired.emplace(k,reflection(key,r.rep));
    }
  }
  int fixed=0, fixed_r=0, fixed_dr=0;
  std::set<Key> orbits_both;
  for (const auto& [key,val]:records) {
    auto [order,dual]=val;
    assert(records.at(dual).first==order && records.at(dual).second==key);
    fixed+=(key==dual);
    Key r=paired.at(key);
    assert(paired.at(r)==key && records.at(r).first==order);
    assert(paired.at(dual)==records.at(r).second);
    orbits_both.insert(std::min({key,r,dual,paired.at(dual)}));
    fixed_r+=(key==r);
    fixed_dr+=(dual==r);
    refl << ids.at(key) << ' ' << ids.at(r) << '\n';
    reps << ids.at(key) << ' ' << key.first << ' ' << order << ' ' << ids.at(dual);
    for (auto x:key.second) reps << ' ' << x;
    reps << '\n';
  }
  refl.close();
  raw.close();
  reps.close();
  std::cout << "Total " << count << " H " << ids.size() << " self-dual "
            << fixed << " HT " << (fixed+ids.size())/2 << std::endl;
  std::cout << "Fixed by R " << fixed_r << " fixed by RT " << fixed_dr
            << " joint orbits " << orbits_both.size() << std::endl;
  assert(fixed_r==54 && fixed_dr==232 && orbits_both.size()==1385);
  assert(count==31930 && ids.size()==4918 && fixed==336);
}
