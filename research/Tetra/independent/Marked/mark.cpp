// Exact enumeration of signed column actions and admissible triple orbits.
// Compile with C++20. Checks use assertions throughout.
#ifdef NDEBUG
#error "Build with assertions enabled"
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

namespace {
constexpr int N=28, T=3276;
using U=std::uint32_t;
using Key=std::uint64_t;
using Perm=std::array<int,N>;
std::ofstream lifts_file,leaders_file;
using Masks=std::array<U,N>;
constexpr U bit(int i) { return U(1)<<i; }
constexpr U all=bit(N)-1;
int take(U& m) {
    assert(m);
    int i=std::countr_zero(m);
    m&=m-1;
    return i;
}

// All uses of these keys are one-sided. Different keys rule out
// equivalence. A collision merely increases the amount of search.
template<std::size_t n>
Key mix(std::array<Key,n> a) {
    std::sort(a.begin(),a.end());
    Key out=21061;
    for(Key x:a) out=(out*UINT64_C(43211050904321))^(x+1);
    return out;
}

struct Triple {
    int a,b,c,kind;
};

struct Search {
    Masks X{},R{};
    U heavy[N][N][N]{}, bad[N][N][N]{};
    U pair_ok[N][N][N]{};
    int index[N][N][N]{};
    Key pair[N][N]{};
    std::array<Key,N> vertex{};
    std::array<Triple,T> triples{};
    int count=0, tests=0, order=0;
    int cardinal[3]{},fixed[3]{},orbits[3]{};
    long long nodes=0;
    std::array<int,T> parent{},size{};
    Perm p{},source{};

    int find(int i) {
        return parent[i]==i?i:parent[i]=find(parent[i]);
    }

    void join(int x,int y) {
        x=find(x);
        y=find(y);
        if (x==y) return;
        if (size[x]<size[y]) std::swap(x,y);
        size[x]+=size[y];
        parent[y]=x;
    }

    int corr(int a,int b,int c,int d) const {
        return 28-2*std::popcount(X[a]^X[b]^X[c]^X[d]);
    }

    void prepare(const Masks& data) {
        X=data;
        for(int i=0;i<N;++i) {
            assert(X[i]<=all);
            for(int j=0;j<i;++j) assert(std::popcount(X[i]^X[j])==14);
        }
        for(int r=0;r<N;++r)
            for(int i=0;i<N;++i)
                if (X[i]&bit(r)) R[r]|=bit(i);
        std::sort(R.begin(),R.end());
        assert(R[0]==0);
        for(U row:R) assert(!(row&1));
        for(int a=0;a<N;++a)
            for(int b=a+1;b<N;++b)
                for(int c=b+1;c<N;++c)
                    for(int d=c+1;d<N;++d) {
                        int t=std::abs(corr(a,b,c,d));
                        assert(t==4||t==12||t==20);
                        if(t==4) continue;
                        std::array<int,4> q{a,b,c,d};
                        do {
                            auto& table=t==12?heavy:bad;
                            table[q[0]][q[1]][q[2]]|=bit(q[3]);
                        } while(std::next_permutation(q.begin(),q.end()));
                    }
        for(int a=0;a<N;++a)
            for(int b=a+1;b<N;++b)
                for(int c=b+1;c<N;++c) {
                    U high=heavy[a][b][c],low=bad[a][b][c];
                    assert(std::popcount(high)+3*std::popcount(low)==3);
                    int kind=0;
                    if(!low) {
                        U product=X[a]^X[b]^X[c], common=all;
                        while(high) {
                            U col=product^X[take(high)];
                            if(std::popcount(col)==8) col^=all;
                            assert(std::popcount(col)==20);
                            common&=all^col;
                        }
                        assert(std::popcount(common)<=1);
                        kind=1+std::popcount(common);
                    }
                    std::array<int,3> q{a,b,c};
                    do { index[q[0]][q[1]][q[2]]=count; }
                    while(std::next_permutation(q.begin(),q.end()));
                    ++cardinal[kind];
                    triples[count++]={a,b,c,kind};
                }
        assert(count==T);
        std::iota(parent.begin(),parent.end(),0);
        size.fill(1);
    }

    // Pair invariant from distance shells in the graph with an edge
    // k-l iff this pair together with k,l has correlation 12 or 20 in modulus.
    Key pair_key(int i,int j) const {
        std::array<Key,N> values{};
        for(int k=0;k<N;++k) if(k!=i&&k!=j) {
            Key h=1+std::popcount(bad[i][j][k]);
            U next=bit(k),seen=0;
            while(next) {
                h=h*37+std::popcount(next);
                seen|=next;
                U near=0;
                while(next) {
                    int a=take(next);
                    near|=heavy[i][j][a]|bad[i][j][a];
                }
                next=near&~seen;
            }
            values[k]=h;
        }
        return mix(values);
    }

    Key initialize(Masks& domains) {
        for(int i=0;i<N;++i) for(int j=0;j<i;++j)
            pair[i][j]=pair[j][i]=pair_key(i,j);
        for(int i=0;i<N;++i) {
            std::array<Key,N> row{};
            std::copy(pair[i],pair[i]+N,row.begin());
            vertex[i]=mix(row);
        }
        for(int i=0;i<N;++i) for(int j=0;j<N;++j) if(vertex[i]==vertex[j]) {
            domains[i]|=bit(j);
            for(int k=0;k<N;++k) for(int l=0;l<N;++l)
                if(l!=j && pair[i][k]==pair[j][l])
                    pair_ok[i][k][j]|=bit(l);
        }
        return mix(vertex);
    }

    bool lifts() const {
        // Fix the sign at 0. Compare two four-column correlations
        // with the same other three indices to force each remaining sign.
        U flips=0;
        for(int i=1;i<N;++i) {
            int a=1+(i==1), b=a+1;
            b+=b==i;
            int c=b+1;
            c+=c==i;
            auto ratio=[&](int k){
                int u=corr(k,a,b,c),v=corr(p[k],p[a],p[b],p[c]);
                assert(u==v||u==-v);
                return u!=v;
            };
            if(ratio(0)!=ratio(i)) flips|=bit(i);
        }
        Masks rows{};
        for(int r=0;r<N;++r) {
            U x=flips;
            for(int i=0;i<N;++i) if(X[p[i]]&bit(r)) x^=bit(i);
            rows[r]=x&1?x^all:x;
        }
        std::sort(rows.begin(),rows.end());
        return rows==R;
    }

    void found() {
        ++tests;
        if(!lifts()) return;
        if(lifts_file.is_open()) {
            for(int i=0;i<N;++i) lifts_file<<p[i]<<(i+1==N?'\n':' ');
        }
        ++order;
        for(int i=0;i<T;++i) {
            auto [a,b,c,g]=triples[i];
            int j=index[p[a]][p[b]][p[c]];
            assert(triples[j].kind==g);
            if(i==j) ++fixed[g];
            join(i,j);
        }
    }

    void walk(int depth,U left,const Masks& D) {
        ++nodes;
        if(!left) {
            found();
            return;
        }
        int a=-1,least=N+1;
        U choices=left;
        while(choices) {
            int i=take(choices),n=std::popcount(D[i]);
            if(n<least) {least=n; a=i;}
        }
        assert(a>=0 && least>0);
        U unused=left^bit(a),images=D[a];
        source[depth]=a;
        while(images) {
            int b=take(images);
            p[a]=b;
            Masks next=D;
            bool ok=true;
            U todo=unused;
            while(todo&&ok) {
                int k=take(todo);
                U pool=next[k]&pair_ok[a][k][b];
                for(int u=0;pool&&u<depth;++u) for(int v=0;pool&&v<u;++v) {
                    int i=source[u],j=source[v];
                    U h=heavy[b][p[i]][p[j]],z=bad[b][p[i]][p[j]];
                    if(heavy[a][i][j]&bit(k)) pool&=h;
                    else if(bad[a][i][j]&bit(k)) pool&=z;
                    else pool&=~(h|z);
                }
                next[k]=pool;
                if(!pool) ok=false;
            }
            if(ok) walk(depth+1,unused,next);
        }
    }


    Key triple_key(const Triple& t) {
        auto [i,j,k,kind]=t;
        std::array<Key,N> v{};
        for(int a=0;a<N;++a) {
            std::array<Key,3> edges{pair[a][i],pair[a][j],pair[a][k]};
            int label=((bit(a)&(bit(i)|bit(j)|bit(k)))?2:
                       ((heavy[i][j][k]|bad[i][j][k])&bit(a)?1:0));
            v[a]=mix(edges)*43+vertex[a]*7+label;
        }
        return mix(v);
    }

    void finish(int id) {
        assert(order>0);
        for(int i=0;i<T;++i) if(find(i)==i) {
            assert(order%size[i]==0);
            ++orbits[triples[i].kind];
        }
        for(int j=0;j<3;++j) assert(orbits[j]*order==fixed[j]);
        // Every selected triple has a different invariant. This lower
        // bound pairs with the explicit orbit joins above, even without
        // assuming completeness of the search for permutations.
        std::set<Key> keys;
        std::array<bool,T> chosen{};
        std::array<int,T/4> flags{};
        for(int i=0;i<T;++i) if(triples[i].kind && !chosen[find(i)]) {
            chosen[find(i)]=true;
            flags[i/4]|=1<<(i%4);
            keys.insert(triple_key(triples[i]));
        }
        assert(orbits[1]+orbits[2]==int(keys.size()));
        if(leaders_file.is_open()) {
            for(int i=T/4;i-->0;) leaders_file<<"0123456789abcdef"[flags[i]];
            leaders_file<<'\n';
        }
        std::cout<<id<<" "<<nodes<<" "<<tests<<" "<<order;
        for(int j=0;j<3;++j) std::cout<<" "<<cardinal[j]<<" "<<orbits[j];
        std::cout<<std::endl;
    }
};
}

int main(int argc, char** argv){
    if(argc>1) {lifts_file.open(argv[1]); assert(lifts_file);}
    if(argc>2) {leaders_file.open(argv[2]); assert(leaders_file);}
    std::map<Key,int> seen;
    long long totals[3]{},marks[3]{},steps=0;
    int id=0,largest=0;
    for(Masks X;std::cin>>X[0];) {
        for(int i=1;i<N;++i) {std::cin>>X[i]; assert(std::cin);}
        Search s{};
        s.prepare(X);
        Masks D{};
        Key key=s.initialize(D);
        if(seen.count(key)) std::cerr<<"overlap "<<seen[key]<<" "<<id<<std::endl;
        seen[key]=id;
        s.walk(0,all,D);
        s.finish(id++);
        steps+=s.nodes;
        for(int j=0;j<3;++j) {
            totals[j]+=s.orbits[j];
            marks[j]+=s.cardinal[j];
        }
        largest=std::max(largest,s.order);
    }
    std::cerr<<"Rows "<<id<<" distinct keys "<<seen.size()<<" largest projected order "<<largest<<" search nodes "<<steps<<std::endl;
    for(int j=0;j<3;++j) std::cerr<<"kind "<<j<<" marks "<<marks[j]<<" orbits "<<totals[j]<<std::endl;
    assert(id==487 && seen.size()==487);
    assert(totals[1]==771410 && totals[2]==48100);
}

