// Bitsliced forced-left-half search: 64 right halves per machine word (one per lane). Rule 30 is bitwise, so every step handles all 64 at once.
//   forced64 H r tr lo hi   : horizon histogram over right halves R in [lo,hi) (lo multiple of 64), trace tr 0..3. Prints best horizon and its count.
//   forced64 T w tr N start maxp lo hi : right halves whose forced left half has an eventually periodic tail (depths start..N, period <= maxp); prints "R period".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t W;
#ifndef MAXN
#define MAXN 1700
#endif
#define MAXW 40
static W A[MAXN+2][2*MAXN+MAXW+8];
#define OFF (MAXN+2)
static const W LANE[6]={0xAAAAAAAAAAAAAAAAULL,0xCCCCCCCCCCCCCCCCULL,0xF0F0F0F0F0F0F0F0ULL,0xFF00FF00FF00FF00ULL,0xFFFF0000FFFF0000ULL,0xFFFFFFFF00000000ULL};
static inline W trace_mask(int tr,int t){ int b; switch(tr){case 0:b=0;break;case 1:b=1;break;case 2:b=t&1;break;default:b=(t&1)^1;} return b?~0ULL:0ULL; }
static void forced(int tr,int w,uint64_t R0,int N,W*L){
  int Wd=w+N+3;
  for(int t=0;t<=N;t++) A[t][OFF]=trace_mask(tr,t);
  for(int p=1;p<=Wd;p++){ W v=0; if(p<=w){ int b=p-1; v = (b<6)? LANE[b] : (((R0>>b)&1)?~0ULL:0ULL); } A[0][OFF+p]=v; }
  for(int t=0;t<N;t++) for(int p=1;p<=Wd-1;p++) A[t+1][OFF+p]=A[t][OFF+p-1]^(A[t][OFF+p]|A[t][OFF+p+1]);
  for(int k=1;k<=N;k++){
    A[0][OFF-k]=0;
    for(int t=1;t<k;t++){ int pos=t-k; A[t][OFF+pos]=A[t-1][OFF+pos-1]^(A[t-1][OFF+pos]|A[t-1][OFF+pos+1]); }
    W pred=A[k-1][OFF-1]^(A[k-1][OFF]|A[k-1][OFF+1]);
    W flip=pred^trace_mask(tr,k);
    if(flip) for(int t=0;t<k;t++) A[t][OFF+t-k]^=flip;
    L[k]=flip;
  }
}
int main(int argc,char**argv){
  static W L[MAXN+2];
  if(!strcmp(argv[1],"H")){
    int r=atoi(argv[2]),tr=atoi(argv[3]); uint64_t lo=strtoull(argv[4],0,10),hi=strtoull(argv[5],0,10); int N=2*r+40;
    static long hist[MAXN+4]; memset(hist,0,sizeof hist);
    for(uint64_t R0=lo;R0<hi;R0+=64){
      forced(tr,r,R0,N,L);
      W nz = (trace_mask(tr,0)); for(int p=1;p<=r;p++){ W v=0; int b=p-1; v=(b<6)?LANE[b]:(((R0>>b)&1)?~0ULL:0ULL); nz|=v; }
      for(int k=1;k<=r;k++) nz|=L[k];
      W done=0;
      for(int k=r+1;k<=N;k++){ W nb=L[k]&~done&nz; if(nb){ hist[k]+=__builtin_popcountll(nb); done|=nb; } }
      W rest=nz&~done; if(rest) hist[N+1]+=__builtin_popcountll(rest);
    }
    int best=0; for(int k=N+1;k>=0;k--) if(hist[k]){best=k;break;}
    printf("r=%d tr=%d R=[%llu,%llu) best=%d count=%ld\n",r,tr,(unsigned long long)lo,(unsigned long long)hi,best,hist[best]);
    return 0; }
  if(!strcmp(argv[1],"T")){
    int w=atoi(argv[2]),tr=atoi(argv[3]),N=atoi(argv[4]),start=atoi(argv[5]),maxp=atoi(argv[6]); uint64_t lo=strtoull(argv[7],0,10),hi=strtoull(argv[8],0,10);
    for(uint64_t R0=lo;R0<hi;R0+=64){
      forced(tr,w,R0,N,L);
      W found=0;
      for(int p=1;p<=maxp&&start+p<N;p++){
        W ok=~found; for(int k=start;k+p<=N&&ok;k++) ok&=~(L[k]^L[k+p]);
        if(ok){ for(int lane=0;lane<64;lane++) if((ok>>lane)&1) printf("%llu %d\n",(unsigned long long)(R0+lane),p); found|=ok; }
        if(found==~0ULL) break; }
    }
    return 0; }
}
