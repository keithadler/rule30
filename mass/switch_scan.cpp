// Enumerate inferred seed bits for B35 traces starting with the specified 16 or 38 bits.
// Check the zero continuation at every mandatory 110 repair. C++17.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>

using Word = std::uint64_t;
using Bits = std::array<Word,5>;
constexpr int cap = 320;
constexpr Word suffix = 0x301c9f8156ULL;
struct Row { Word count=0; int cutoff=0; Bits witness{}; };
Row table[cap];
int limit, width;

bool bit(const Bits& x, int t) { return (x[t/64] >> (t%64)) & 1; }

// Reconstruct diagonal t with a zero observation. Flipping it complements
// all t+1 cells, including the new seed bit at the far end.
Bits diagonal(int t, const Bits& a, const Bits& b) {
    Bits d{};
    Word carry=0, prev=0;
    for (int j=0; j<=t/64; ++j) {
        Word x=a[j] | (b[j]<<1) | prev;
        prev=b[j]>>63;
        x^=x<<1; x^=x<<2; x^=x<<4; x^=x<<8; x^=x<<16; x^=x<<32;
        d[j]=(x<<1) ^ (Word(0)-carry);
        carry ^= x>>63;
    }
    return d;
}
void finish(Bits& d, int t, bool observation) {
    if (observation) for (int j=0; j<=t/64; ++j) d[j]=~d[j];
    d[t/64] &= ~Word(0) >> (63-t%64);
}

int death(int t, int last, Bits a, Bits b) {
    for (; t<cap; ++t) {
        auto d=diagonal(t,a,b);
        const bool obs=bit(d,t);
        const int age=t-last;
        if (obs ? age>=10 : (age!=6 && age!=10)) return t+1;
        finish(d,t,obs);
        if (!obs) last=t;
        b=a; a=d;
    }
    std::fprintf(stderr,"Unresolved candidate at horizon %d\n",cap);
    std::exit(3);
}

void visit(int t, int last, const Bits& a, const Bits& b, Bits seed) {
    if (t>limit) return;
    const auto base=diagonal(t,a,b);
    const int age=t-last;
    for (int obs=0; obs<=1; ++obs) {
        if (obs ? (t==0 || age>=10) : (t!=0 && age!=6 && age!=10)) continue;
        auto d=base;
        finish(d,t,obs);
        const bool top=bit(d,t);
        if (t<width && top!=bool((suffix>>t)&1)) continue;
        auto z=seed;
        if (top) z[t/64] |= Word(1)<<(t%64);
        const int reset=obs ? last : t;
        if (t>=width && age!=6 && top && bit(seed,t-1) && !bit(seed,t-2)) {
            const int h=death(t+1,reset,d,a);
            Row& r=table[t];
            ++r.count;
            if (h>r.cutoff) { r.cutoff=h; r.witness=z; }
        }
        visit(t+1,reset,d,a,z);
    }
}

int main(int argc,char** argv) {
    limit=argc>1 ? std::atoi(argv[1]) : 200;
    width=argc>2 ? std::atoi(argv[2]) : 38;
    if ((width!=16 && width!=38) || limit<width || limit>=cap) return 2;
    visit(0,0,{},{},{});
    std::puts("k,candidates,first_empty_horizon,repaired_witness_hex");
    for (int k=width;k<=limit;++k) {
        const auto& r=table[k];
        std::printf("%d,%llu,",k,(unsigned long long)r.count);
        if (r.count) {
            std::printf("%d,0x",r.cutoff);
            for (int j=k/64;j>=0;--j)
                std::printf("%016llx",(unsigned long long)r.witness[j]);
        } else std::putchar(',');
        std::puts("");
    }
}
