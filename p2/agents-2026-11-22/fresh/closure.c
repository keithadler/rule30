// Adversarial closure: window = columns 1..m (bit k-1 = column k), column 0 = t mod 2, column m+1 arbitrary.
// usage: closure m startword(bits, column 1 first) phase kproj  [maxstates]
// prints closure size and number of distinct (phase, columns 1..k) for k=1..kproj
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 *tab; static u64 cap, cnt;
static int ins(u64 key){ // key nonzero-encoded: key+1
    u64 h=(key*0x9E3779B97F4A7C15ULL)>>20; h%=cap;
    while(tab[h]){ if(tab[h]==key+1) return 0; if(++h==cap) h=0; }
    tab[h]=key+1; cnt++; return 1;
}
int main(int argc,char**argv){
    int m=atoi(argv[1]); const char*w=argv[2]; int ph=atoi(argv[3]); int kp=atoi(argv[4]);
    u64 maxs= argc>5? strtoull(argv[5],0,10): 200000000ULL;
    cap=maxs*2+1; tab=calloc(cap,8);
    u64 R=0; for(int i=0;i<m && w[i];i++) if(w[i]=='1') R|=1ULL<<i;
    u64 mask=(m==64)?~0ULL:((1ULL<<m)-1);
    u64 *q=malloc(8*maxs); u64 head=0,tail=0;
    u64 s=(R<<1)|ph; ins(s); q[tail++]=s;
    while(head<tail){
        u64 s=q[head++]; int p=s&1; u64 R=s>>1;
        for(int inp=0;inp<2;inp++){
            u64 full=R|((u64)inp<<m);
            u64 N=(((R<<1)|p)^(R|(full>>1)))&mask;
            u64 ns=(N<<1)|(p^1);
            if(ins(ns)){ if(tail>=maxs){printf("OVERFLOW at %llu states\n",(unsigned long long)tail);return 1;} q[tail++]=ns; }
        }
    }
    printf("m=%d closure=%llu\n",m,(unsigned long long)tail);
    // projections
    for(int k=1;k<=kp;k++){
        u64 c2=1ULL<<(k+1); char*seen=calloc(c2,1); u64 n=0;
        for(u64 i=0;i<tail;i++){ u64 key=((q[i]>>1)&((1ULL<<k)-1))<<1|(q[i]&1); if(!seen[key]){seen[key]=1;n++;} }
        printf("%llu ",(unsigned long long)n); free(seen);
    }
    printf("\n");
    return 0;
}
