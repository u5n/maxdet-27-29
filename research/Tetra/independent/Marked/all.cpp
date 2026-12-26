// Exhaustively construct and check the 819,510 selected representatives.
#ifdef NDEBUG
#error "Build with assertions enabled"
#endif
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>

namespace {
using U=std::uint32_t;
using M=std::array<U,28>;
constexpr U mask=(U(1)<<28)-1;
constexpr U D=U(1)<<28;
int dot(U a,U b) { return 29-2*std::popcount(a^b); }
int check(const M& H,int i,int j,int k) {
    U t=H[i]^H[j]^H[k];
    U a=H[i]^t,b=H[j]^t,c=H[k]^t;
    assert((a^b)==c);
    // W is negative except on the specified cell and always negative on D.
    std::array<U,29> cols{},rows{};
    for(int w=0;w<4;++w) {
        U cell=(w&2?a:mask^a)&(w&1?b:mask^b);
        assert(std::popcount(cell)==7);
        cols[22+w]=(mask^cell)|D;
    }
    int light=0,heavy=0;
    for(int m=0;m<28;++m) if(m!=i&&m!=j&&m!=k) {
        U z=H[m]^t;
        if(std::popcount(z)<14) z^=mask;
        if(std::popcount(z)==16) {
            assert(light<22);
            cols[light++]=z;
        } else {
            assert(std::popcount(z)==20&&heavy<3);
            cols[26+heavy++]=z;
        }
    }
    assert(light==22&&heavy==3);
    for(int m=0;m<29;++m) {
        U z=cols[m];
        assert(std::popcount(z)%2==0);
        for(int n=0;n<m;++n)
            assert(dot(z,cols[n])==(m>=26&&n>=22&&n<26?5:1));
        while(z) {
            rows[std::countr_zero(z)]|=U(1)<<m;
            z&=z-1;
        }
    }
    std::array<int,4> counts{};
    assert(rows[28]==(U(15)<<22));
    for(int m=0;m<28;++m) {
        U z=rows[m];
        assert(std::popcount(z)%2==0);
        assert(std::popcount((z>>22)&15U)==3);
        int h=std::popcount(z>>26);
        int l=std::popcount(z&((U(1)<<22)-1));
        assert(l==19-3*h);
        ++counts[h];
        for(int n=0;n<m;++n) assert(dot(z,rows[n])==1);
        assert(dot(z,rows[28])==-11+4*h);
    }
    if(counts==std::array<int,4>{0,3,18,7}) return 10;
    assert((counts==std::array<int,4>{1,0,21,6}));
    return 21;
}

int byte(char ch) {
    if(ch>='0'&&ch<='9') return ch-'0';
    assert(ch>='a'&&ch<='f');
    return ch-'a'+10;
}
}

int main() {
    // det(28 I_3 + C diag(22,4,3)), where C has off-pair W,T equal to 5.
    constexpr int det=50*(32*31-15*20)-4*(22*31-15*22)+3*(22*20-32*22);
    static_assert(det==16*45*45);
    std::ifstream bases("columns.txt"), leaders("leaders.txt");
    assert(bases&&leaders);
    int n=0,left=0,right=0;
    std::string line;
    while(leaders>>line) {
        assert(line.length()==819);
        M H{};
        for(U& x:H) {
            bases>>x;
            assert(bases&&x<=mask);
        }
        int u=0;
        for(int i=0;i<28;++i) for(int j=i+1;j<28;++j) for(int k=j+1;k<28;++k,++u)
            if(byte(line[818-u/4])&(1<<(u%4))) {
                if(check(H,i,j,k)==10) ++left;
                else ++right;
            }
        assert(u==3276);
        ++n;
    }
    assert(!(bases>>line));
    assert(n==487&&left==771410&&right==48100);
    std::cout<<"Checked both Grams, line profiles and normalization on "
             <<left+right<<" representatives\n";
    std::cout<<"Types (10,24) "<<left<<" and (21,24) "<<right<<"\n";
    std::cout<<"Gram determinant = 28^26 * "<<det<<" = (2^28 * 315 * 7^12)^2\n";
}
