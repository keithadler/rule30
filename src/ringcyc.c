// Rule 30 on a ring of N cells: find every cycle on which some site carries an alternating trace 0,1,0,1,... (so the cycle length is even).
// Print, for each N, the cycle lengths and number of such cycles, split by the minimal spatial period of the cycle's states.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static inline uint64_t step(uint64_t s,int N){ uint64_t m=(1ULL<<N)-1; uint64_t l=((s<<1)|(s>>(N-1)))&m; uint64_t r=((s>>1)|(s<<(N-1)))&m; return (l^(s|r))&m; }
static int minper(uint64_t s,int N){ for(int d=1;d<=N;d++) if(N%d==0){ uint64_t rot=((s<<d)|(s>>(N-d)))&((1ULL<<N)-1); if(rot==s) return d; } return N; }
int main(int argc,char**argv){
  int lo=atoi(argv[1]),hi=atoi(argv[2]);
  for(int N=lo;N<=hi;N++){
    uint64_t S=1ULL<<N; uint8_t *col=calloc(S,1); uint32_t *path=malloc(S*4);
    long found[64][64]; memset(found,0,sizeof found); // [cycle length][minimal period bucket by index?] -> keep simple: map (len) -> count, and track min periods in a small list
    typedef struct{int len,mp;long cnt;} E; E ent[4096]; int ne=0;
    for(uint64_t s0=0;s0<S;s0++){ if(col[s0])continue;
      uint64_t n=0,s=s0; while(col[s]==0){col[s]=1;path[n++]=s;s=step(s,N);}
      if(col[s]==1){ // new cycle
        uint64_t j=0; while(path[j]!=s)j++; uint64_t len=n-j;
        if(len%2==0){
          // alternating at some site i: bit i of state t must flip every step and be periodic with period 2
          uint64_t acc=~0ULL; // sites where bit(t) != bit(t+1) for all t on the cycle
          for(uint64_t q=0;q<len;q++){ uint64_t a=path[j+q], b=path[j+(q+1)%len]; acc&=(a^b); }
          acc&=(1ULL<<N)-1;
          if(acc){ int mp=N; for(uint64_t q=0;q<len;q++){int m=minper(path[j+q],N); if(m<mp)mp=m;}
            int f=0; for(int e=0;e<ne;e++) if(ent[e].len==(int)len&&ent[e].mp==mp){ent[e].cnt++;f=1;break;}
            if(!f&&ne<4096){ent[ne].len=len;ent[ne].mp=mp;ent[ne].cnt=1;ne++;} }
        }
        for(uint64_t q=j;q<n;q++) col[path[q]]=2; for(uint64_t q=0;q<j;q++) col[path[q]]=2;
      } else for(uint64_t q=0;q<n;q++) col[path[q]]=2;
    }
    printf("N=%d:",N); int any=0; for(int e=0;e<ne;e++){ printf(" [cycle length %d, min spatial period %d: %ld cycles]",ent[e].len,ent[e].mp,ent[e].cnt); any=1;} if(!any) printf(" none"); printf("\n"); fflush(stdout);
    free(col);free(path);
  }
}
