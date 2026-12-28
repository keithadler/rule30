// Enumerate every distinct B35 prefix once. Column bit t is observed at
// time t. Seed bit t is the last bit in antidiagonal t.
// Build with c++ -std=c++17 -O3 signals.cpp -o signals
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>

using Word = std::uint64_t;
using Bits = std::array<Word,4>;
constexpr int cap = 256;
struct Stats {
    int mass = cap+1, signalMass = cap+1;
    Word paths = 0, ties = 0, signals = 0;
    Bits witness{};
};
Stats stats[cap+1];
int limit;

// Bit i of the new diagonal is its predecessor bit i-1 XOR the OR
// of bits i-1 and i-2 in the preceding two diagonals. Compute all
// running XORs six shift steps per 64-bit word, low bit first.
void visit(int t, int last, const Bits& a, const Bits& b, Bits& seed, int mass) {
    if (t == limit) return;
    const int lane = t / 64;
    const Word mask = Word(1) << (t % 64);
    Bits d{};
    Word carry = 0, bcarry = 0;
    for (int j=0; j<=lane; ++j) {
        Word x = a[j] | (b[j]<<1) | bcarry;
        bcarry = b[j] >> 63;
        x ^= x<<1; x ^= x<<2; x ^= x<<4;
        x ^= x<<8; x ^= x<<16; x ^= x<<32;
        d[j] = (x<<1) ^ (Word(0)-carry);
        carry ^= x >> 63;
    }
    const int age = t-last;
    const bool fork = age == 6;
    const int first = (t == 0 || age == 10 || fork) ? 0 : 1;
    const int end = (t == 0 || age == 10) ? 0 : 1;
    for (int bit=first; bit<=end; ++bit) {
        if (bit) for (int j=0; j<=lane; ++j) d[j] = ~d[j];
        d[lane] &= mask | (mask-1);
        const bool top = (d[lane] & mask) != 0;
        seed[lane] = (seed[lane] & (mask-1)) | (d[lane] & mask);
        const int cost = mass+top;
        auto& u = stats[t+1];
        ++u.paths;
        if (cost < u.mass) {
            u.mass=cost; u.ties=0;
            u.witness=seed;
            for (int j=lane+1; j<4; ++j) u.witness[j]=0;
        }
        if (cost == u.mass) ++u.ties;
        if (top && !fork) {
            if (cost < u.signalMass) {u.signalMass=cost; u.signals=0;}
            if (cost == u.signalMass) ++u.signals;
        }
        visit(t+1, bit ? last : t, d, a, seed, cost);
    }
}

int main(int argc,char** argv) {
    limit=argc==2 ? std::atoi(argv[1]) : 150;
    if (limit<1 || limit>cap) return 2;
    Bits zero{}, seed{};
    stats[0].mass=0; stats[0].ties=1;
    visit(0,0,zero,zero,seed,0);
    std::puts("H,paths,minimum,ties,previous_minima_failing,witness_hex");
    for (int h=1; h<=limit; ++h) {
        auto& u=stats[h];
        auto& p=stats[h-1];
        // At a forced tick the high-bit extension of a canonical parent
        // survives exactly when the zero-bit extension dies.
        Word died = u.signalMass == p.mass+1 ? u.signals : 0;
        if (u.mass < p.mass || u.mass > p.mass+1 ||
            (u.mass==p.mass ? u.ties+died != p.ties : died!=p.ties)) return 3;
        std::printf("%d,%llu,%d,%llu,%llu,0x",h,(unsigned long long)u.paths,
            u.mass,(unsigned long long)u.ties,(unsigned long long)died);
        for (int j=(h-1)/64; j>=0; --j)
            std::printf("%016llx",(unsigned long long)u.witness[j]);
        std::puts("");
    }
}
