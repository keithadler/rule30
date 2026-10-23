// Right half of the cone driven by a periodic left boundary (the center trace). For every right half R of width r (x_1..x_r), evolve the cells x_1.. with x_0^t = trace(t) and
// record the eventual behaviour of column 1 and column 2: the minimal period p (<= 64) with col[t] == col[t+p] on t in [T/2, T-p], and the tail as a canonical word.
// Usage: rightcols r tr T lo hi   (bitsliced over 64 right halves); prints "p1 p2 tail1 tail2" lines with counts via aggregation in the caller.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t W;
#define MAXT 4096
static W ROW[2*MAXT+64], C1[MAXT+4], C2[MAXT+4];
static const W LANE[6]={0xAAAAAAAAAAAAAAAAULL,0xCCCCCCCCCCCCCCCCULL,0xF0F0F0F0F0F0F0F0ULL,0xFF00FF00FF00FF00ULL,0xFFFF0000FFFF0000ULL,0xFFFFFFFF00000000ULL};
static inline W tm(int tr,int t){ return (tr==2?(t&1):((t&1)^1))?~0ULL:0ULL; }
int main(int argc,char**argv){
  int r=atoi(argv[1]),tr=atoi(argv[2]),T=atoi(argv[3]); uint64_t lo=strtoull(argv[4],0,10),hi=strtoull(argv[5],0,10);
  for(uint64_t R0=lo;R0<hi;R0+=64){
    int Wd=r+T+4;
    for(int p=1;p<=Wd+1;p++){ W v=0; if(p<=r){ int b=p-1; v=(b<6)?LANE[b]:(((R0>>b)&1)?~0ULL:0ULL);} ROW[p]=v; }
    for(int t=0;t<=T;t++){ C1[t]=ROW[1]; C2[t]=ROW[2]; if(t==T)break; W prev=tm(tr,t); for(int p=1;p<=Wd;p++){ W cur=ROW[p]; ROW[p]=prev^(cur|ROW[p+1]); prev=cur; } }
    for(int lane=0;lane<64;lane++){
      char out1[80],out2[80]; int pp[2]; W *cols[2]={C1,C2};
      for(int c=0;c<2;c++){ int found=0; for(int p=1;p<=64&&!found;p++){ int ok=1; for(int t=T/2;t+p<=T;t++) if(((cols[c][t]>>lane)&1)!=((cols[c][t+p]>>lane)&1)){ok=0;break;} if(ok){found=p;} }
        pp[c]=found; char*o=c?out2:out1; int p=found?found:1; 
        // canonical rotation of the tail word (length p) starting at T/2
        char w[80]; for(int i=0;i<p;i++) w[i]='0'+((cols[c][T/2+i]>>lane)&1); w[p]=0; 
        int best=0; for(int s=1;s<p;s++){ int cmp=0; for(int i=0;i<p;i++){ char a=w[(best+i)%p], b=w[(s+i)%p]; if(a!=b){cmp=(b<a)?-1:1;break;} } if(cmp<0) best=s; }
        for(int i=0;i<p;i++) o[i]=w[(best+i)%p]; o[p]=0; if(!found) strcpy(o,"NONE"); }
      printf("%llu %d %d %s %s\n",(unsigned long long)(R0+lane),pp[0],pp[1],out1,out2);
    }
  }
}
