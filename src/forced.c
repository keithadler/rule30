// Forced left halves of Rule 30 for a prescribed periodic center trace (period 1 or 2), and the horizon they imply.
// Row at time 0: x_0 = c_0, right half R = x_1..x_r (bit j-1 of R is x_j), left half x_{-k} forced one cell at a time so the center trace matches.
//   forced H r tr lo hi : for traces tr (0:000.. 1:111.. 2:0101.. 3:1010..), right halves R in [lo,hi): print max horizon, count of extremizers, one example.
//   forced L tr w R N   : print the forced left half L[1..N] for one right half.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#ifndef MAXN
#define MAXN 400
#endif
#ifndef MAXW
#define MAXW 700
#endif
static uint8_t A[MAXN+2][2*MAXN+MAXW+8];
#define OFF (MAXN+2)
static inline int rule(int l,int c,int r){return l^(c|r);}
static int trace_bit(int tr,int t){ switch(tr){case 0:return 0;case 1:return 1;case 2:return t&1;default:return (t&1)^1;} }
// compute forced left half into L[1..N]; right half bits R (x_1..x_w)
static void forced(int tr,int w,uint64_t R,int N,uint8_t*L){
  int W=w+N+3;
  for(int t=0;t<=N;t++){ A[t][OFF]=trace_bit(tr,t); }
  for(int p=1;p<=W;p++) A[0][OFF+p]=(p<=w)?((R>>(p-1))&1):0;
  for(int t=0;t<N;t++) for(int p=1;p<=W-1;p++) A[t+1][OFF+p]=rule(A[t][OFF+p-1],A[t][OFF+p],A[t][OFF+p+1]);
  for(int k=1;k<=N;k++){
    // diagonal k: cells (t, t-k) for t=0..k-1, with x_{-k}^0 guessed 0
    A[0][OFF-k]=0;
    for(int t=1;t<k;t++){ int pos=t-k; A[t][OFF+pos]=rule(A[t-1][OFF+pos-1],A[t-1][OFF+pos],A[t-1][OFF+pos+1]); }
    int pred=rule(A[k-1][OFF-1],A[k-1][OFF],A[k-1][OFF+1]);   // center at time k
    int want=trace_bit(tr,k);
    if(pred!=want){ for(int t=0;t<k;t++) A[t][OFF+t-k]^=1; L[k]=1; } else L[k]=0;
  }
}
int main(int argc,char**argv){
  if(!strcmp(argv[1],"L")){ int tr=atoi(argv[2]),w=atoi(argv[3]); uint64_t R=strtoull(argv[4],0,10); int N=atoi(argv[5]);
    uint8_t L[MAXN+2]; forced(tr,w,R,N,L); for(int k=1;k<=N;k++) putchar('0'+L[k]); putchar('\n'); return 0; }
  if(!strcmp(argv[1],"T2")){ // T2 tr w N start maxp lo hi : print R and the smallest period p <= maxp with L[k]==L[k+p] for k in [start,N-p]
    int tr=atoi(argv[2]),w=atoi(argv[3]),N=atoi(argv[4]),start=atoi(argv[5]),maxp=atoi(argv[6]); uint64_t lo=strtoull(argv[7],0,10),hi=strtoull(argv[8],0,10);
    static uint8_t L[MAXN+2];
    for(uint64_t R=lo;R<hi;R++){ forced(tr,w,R,N,L);
      for(int p=1;p<=maxp&&start+p<N;p++){ int ok=1; for(int k=start;k+p<=N;k++) if(L[k]!=L[k+p]){ok=0;break;}
        if(ok){printf("%llu %d\n",(unsigned long long)R,p);break;} } }
    return 0; }
  if(!strcmp(argv[1],"T")){ // tails: forced left halves with an eventually periodic tail (period <= 64 over depths 150..N)
    int tr=atoi(argv[2]),w=atoi(argv[3]); int N=300; uint8_t L[MAXN+2]; long hist[65]; memset(hist,0,sizeof hist); long tot=0;
    for(uint64_t R=0;R<(1ULL<<w);R++){ forced(tr,w,R,N,L); tot++;
      for(int p=1;p<=64;p++){ int ok=1; for(int k=150;k+p<=N;k++) if(L[k]!=L[k+p]){ok=0;break;}
        if(ok){hist[p]++; if(hist[p]<=3) printf("  tr=%d w=%d R=%llu period=%d\n",tr,w,(unsigned long long)R,p); break;} } }
    printf("tr=%d w=%d: %ld right halves; with a tail of period<=64:",tr,w,tot); for(int p=1;p<=64;p++) if(hist[p]) printf(" p%d:%ld",p,hist[p]); printf("\n"); return 0; }
  int r=atoi(argv[2]); int N=2*r+40; if(N>MAXN){fprintf(stderr,"N too big\n");return 1;}
  int trlo=atoi(argv[3]),trhi=atoi(argv[4]); uint64_t lo=strtoull(argv[5],0,10),hi=strtoull(argv[6],0,10);
  int best=0; long cnt=0; int exTr=-1; uint64_t exR=0; uint8_t L[MAXN+2];
  for(int tr=trlo;tr<=trhi;tr++) for(uint64_t R=lo;R<hi;R++){
    forced(tr,r,R,N,L);
    int nz=trace_bit(tr,0)||R; for(int k=1;k<=r&&!nz;k++) if(L[k]) nz=1;
    if(!nz) continue;                       // zero seed excluded
    int h=N+1; for(int k=r+1;k<=N;k++) if(L[k]){h=k;break;}
    if(h>best){best=h;cnt=0;exTr=tr;exR=R;}
    if(h==best) cnt++;
  }
  printf("r=%d tr=%d-%d R=[%llu,%llu) best=%d count=%ld exTr=%d exR=%llu\n",r,trlo,trhi,(unsigned long long)lo,(unsigned long long)hi,best,cnt,exTr,(unsigned long long)exR);
}
