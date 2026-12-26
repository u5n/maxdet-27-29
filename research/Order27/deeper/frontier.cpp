// Integer interval filter for the order-27 deletion experiments.
// Final determinants are checked over Z by verify.py and square.py.
// No part of this program is imported by Lean.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef NDEBUG
#error Assertion checking is required
#endif

using i64 = std::int64_t;
using i128 = __int128_t;
using Mask = std::uint32_t;
constexpr int K = 6, N = 25;
constexpr i64 B = 1 << 16, limit = 27 * B;

i64 down(i128 a, i64 b) {
    assert(b > 0);
    i128 x = a >= 0 ? a / b : -((-a+b-1)/b);
    assert(-2*limit < x && x < 2*limit);
    return (i64)x;
}
i64 up(i128 a, i64 b) { return -down(-a,b); }

struct Box { i64 lo, hi; };
Box range(i128 a, i64 z) { return {down(B*a,z),up(B*a,z)}; }

// An accepted prefix has all its pivots in [1,27] in unscaled units.
// The interval bounds make this an explicit run-time check, not a heuristic.
i64 fl(i64 a, i64 b) {
    assert(b >= B && b <= limit);
    return a >= 0 ? a / b : -((-a+b-1)/b);
}

bool update(Box &dst, Box x, Box y, Box pivot) {
    auto [small,large] = std::minmax({x.lo*y.lo,x.lo*y.hi,x.hi*y.lo,x.hi*y.hi});
    dst.lo += fl(-large, large >= 0 ? pivot.lo : pivot.hi);
    dst.hi -= fl( small, small >= 0 ? pivot.hi : pivot.lo);
    // Only positive definite completions matter. Every partial Schur
    // complement of one has all entries in [-27,27].
    dst.lo = std::max(dst.lo,-limit);
    dst.hi = std::min(dst.hi, limit);
    return dst.lo <= dst.hi;
}

struct Pattern {
    i64 b, exact;
    Box diag;
    std::array<int,N> x{};
    Mask less{},equal{};
    std::array<i128,K+1> powers{};
};

struct Search {
    int id, k, m, n;
    i64 p,w,d,z;
    i128 threshold, numerator{}, denominator{}, pairShift{};
    i64 output{};
    std::array<int,N> len{},offset{};
    std::array<Mask,N> cells{};
    std::vector<Pattern> table;
    std::array<int,K> index{};
    std::array<Mask,K> masks{},repairs{},signs{};
    std::array<Box,K> diag{};
    std::array<std::array<Box,K>,K> border{},edge0{},edge1{};
    std::array<i128,K+1> prod{};
    std::array<i64,K> visited{},tried{},passed{};
    std::unordered_map<std::uint64_t,std::vector<Mask>> cache;
    std::array<std::array<const std::vector<Mask>*,N>,K> row{};

    void read() {
        std::string t;
        std::cin >> k >> m >> n >> p >> w >> d >> z >> t;
        assert(2<=k && k<=K && 0<m && m<=N && n>0 && 0<p && p<=360360);
        assert(0<d && d<=4*p && w==4*p-d && z==24*p*d);
        i128 cap=1;
        for (int i=0;i<k;++i) cap*=limit;
        threshold=0;
        for (char c:t) {
            assert(c>='0' && c<='9' && threshold<=(cap-(c-'0'))/10);
            threshold=threshold*10+(c-'0');
        }
        int pos=0;
        for (int i=0;i<m;++i) {
            std::cin >> len[i];
            assert(1<=len[i] && pos+len[i]<=N && p%(6+len[i])==0);
            offset[i]=pos;
            cells[i]=((Mask(1)<<len[i])-1)<<pos;
            pos+=len[i];
        }
        assert(pos==27-k);
        if (k==2) {
            i128 P=1;
            for (int j=0;j<m;++j) {
                P*=6+len[j];
                for (int h=1;h<len[j];++h) P*=6;
            }
            assert(P%p==0);
            i128 a=d*(P/p), b=i128(16)*z*z;
            i128 x=a,y=b;
            while (y) { i128 r=x%y; x=y; y=r; }
            numerator=a/x;
            denominator=b/x;
        }
        table.resize(n);
        i64 prev=limit;
        for (auto &a:table) {
            i64 f;
            std::cin >> f >> a.b;
            a.diag=range(f,z); a.exact=f;
            assert(0<f && f<=27*z && a.diag.hi<=prev && a.b>=0 && a.b<=w);
            prev=a.diag.hi;
            a.powers[0]=1;
            for (int i=1;i<=k;++i) a.powers[i]=a.powers[i-1]*prev;
            for (int j=0;j<m;++j) {
                std::cin >> a.x[j];
                assert(0<=a.x[j] && a.x[j]<=len[j]);
                if (j && len[j-1]==len[j]) {
                    if (a.x[j-1]<a.x[j]) a.less|=Mask(1)<<j;
                    if (a.x[j-1]==a.x[j]) a.equal|=Mask(1)<<j;
                }
            }
        }
        assert(std::cin.good());
        prod[0]=1;
    }

    void add(std::vector<Mask> &out, int r, int need, Mask split, Mask word) {
        if (need<0 || need>r) return;
        if (!r) { out.push_back(word); return; }
        // Higher bits come first inside each core cell.
        add(out,r-1,need,split,word);
        if ((split>>r & 1) || (word>>r & 1))
            add(out,r-1,need-1,split,word | (Mask(1)<<(r-1)));
    }
    const std::vector<Mask> *choices(int r,int x,Mask split) {
        std::uint64_t key=((std::uint64_t(r)*32+x)<<32)|split;
        auto [it,fresh]=cache.try_emplace(key);
        if (fresh) add(it->second,r,x,split,0);
        return &it->second;
    }

    // Optional exact determinant test only for the two-deletion sign scan.
    // Every arithmetic Gram of order 27 has 4^26 dividing its determinant.
    bool square(Mask sign) const {
        i128 q=(sign & 1 ? i128(3)*z : -z)-pairShift
            -i128(16)*p*d*std::popcount(masks[0]&masks[1]);
        i128 det=i128(table[index[0]].exact)*table[index[1]].exact-q*q;
        if (det<=0) return false;
        assert(det%denominator==0);
        i128 factor=det/denominator;
        i128 bound=i128(1)<<84;
        assert(factor <= (bound-1)/numerator);
        i128 value=factor*numerator;
        i128 lo=0,hi=i128(1)<<42;
        while (hi-lo>1) {
            i128 mid=(lo+hi)/2;
            if (mid*mid<=value) lo=mid;
            else hi=mid;
        }
        return lo*lo==value;
    }

    void step(int t, int j, Box pivot, Mask sign) {
        if (j==t) {
            ++passed[t];
            if (t+1==k) {
                if (k==2 && !square(sign)) return;
                ++output;
                std::cout<<"hit "<<id;
                for (int i=0;i<k;++i)
                    std::cout<<' '<<masks[i]<<' '<<(i==t ? sign : signs[i]);
                std::cout<<'\n';
            } else {
                assert(pivot.lo>=B);
                diag[t]=pivot;
                signs[t]=sign;
                prod[t+1]=prod[t]*pivot.hi;
                Mask eq=~Mask(0), split=0;
                for (int i=0;i<=t;++i) {
                    eq &= table[index[i]].equal;
                    split |= masks[i]^(masks[i]<<1);
                }
                loop(t+1,eq,split);
            }
            return;
        }
        Mask common=repairs[j]&repairs[t];
        Mask both=masks[j]&masks[t], diff=masks[j]^masks[t];
        i64 overlap=std::popcount(both);
        // 16*p*d*B/z = 2*B/3. Use directed rounding for this shift.
        i64 l=(2*B*overlap)/3, u=(2*B*overlap+2)/3;
        for (int s=0;s<2;++s) {
            Mask a=s ? diff : both;
            if (common && (!a || (std::has_single_bit(a) && (common&a)))) continue;
            Box q=s ? edge1[t][j] : edge0[t][j];
            q.lo-=u; q.hi-=l;
            if (q.lo>limit || q.hi< -limit) continue;
            q.lo=std::max(q.lo,-limit); q.hi=std::min(q.hi,limit);
            bool ok=true;
            for (int i=0;i<j;++i) {
                if (!update(q,border[j][i],border[t][i],diag[i])) { ok=false; break; }
            }
            if (!ok) continue;
            Box e=pivot;
            if (!update(e,q,q,diag[j]) || e.hi<=0) continue;
            if (prod[t]*e.hi*table[index[t]].powers[k-1-t] < threshold) continue;
            border[t][j]=q;
            step(t,j+1,e,sign|(Mask(s)<<j));
        }
    }

    void assign(int t,int j,Mask mask) {
        if (j<m) {
            for (Mask a:*row[t][j]) assign(t,j+1,mask|(a<<offset[j]));
            return;
        }
        if (t && index[t]==index[t-1] && mask>masks[t-1]) return;
        ++tried[t];
        masks[t]=mask;
        Mask usable=std::has_single_bit(mask) ? mask : 0;
        for (int i=0;i<m;++i) {
            Mask w0=mask^cells[i];
            if (std::has_single_bit(w0)) usable|=w0;
        }
        repairs[t]=usable;
        step(t,0,table[index[t]].diag,0);
    }

    void loop(int t, Mask eq, Mask split) {
        for (int i=t ? index[t-1] : 0;i<n;++i) {
            const Pattern &a=table[i];
            if (prod[t]*a.powers[k-t]<threshold) break;
            if (a.less&eq) continue;
            ++visited[t];
            index[t]=i;
            for (int j=0;j<t;++j) {
                const Pattern &b=table[index[j]];
                i64 mix=0;
                for (int v=0;v<m;++v) mix+=p/(6+len[v])*a.x[v]*b.x[v];
                i128 g=(i128(6)*w-24*(a.b+b.b)-16*mix)*d+
                      i128(6)*(4*a.b-w)*(4*b.b-w);
                if (k==2) pairShift=g;
                edge0[t][j]=range(-z-g,z);
                edge1[t][j]=range(3*z-g,z);
            }
            for (int j=0;j<m;++j) {
                Mask flag=Mask(1)<<len[j];
                Mask breaks=((split>>offset[j])&(flag-1))|flag;
                row[t][j]=choices(len[j],a.x[j],breaks);
            }
            assign(t,0,0);
        }
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    int id;
    while (std::cin>>id) {
        Search s{};
        s.id=id;
        s.read();
        s.loop(0,~Mask(0),0);
        std::cout<<"done "<<id<<" "<<s.output;
        for (int i=0;i<s.k;++i)
            std::cout<<' '<<s.visited[i]<<' '<<s.tried[i]<<' '<<s.passed[i];
        std::cout<<std::endl;
    }
    return !std::cin.eof();
}
