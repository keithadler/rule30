// For every finite seed of width K (bit0 = 1), run rule 30 and look for a column that is
// eventually periodic over a long tail. Usage: seeds K lo hi   (seed index range, odd seeds only via s*2+1)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define NW 80
#define STEPS 2400
#define T0 900
#define MAXP 600
int main(int argc,char**argv){
  int K=atoi(argv[1]); uint64_t lo=strtoull(argv[2],0,10), hi=strtoull(argv[3],0,10);
  static uint8_t col[64][STEPS];
  for(uint64_t s=lo;s<hi;s++){
    uint64_t seed=(s<<1)|1; if(K<64 && (seed>>K)) continue;
    uint64_t row[NW],nr[NW]; memset(row,0,sizeof row);
    int base=NW/2*64-32;
    for(int j=0;j<K;j++) if((seed>>j)&1){int p=base+j; row[p/64]|=1ULL<<(p%64);}
    for(int t=0;t<STEPS;t++){
      for(int j=0;j<K;j++){int p=base+j; col[j][t]=(row[p/64]>>(p%64))&1;}
      for(int w=0;w<NW;w++){
        uint64_t c=row[w];
        uint64_t l=(c<<1)|(w?row[w-1]>>63:0);
        uint64_t r=(c>>1)|(w<NW-1?row[w+1]<<63:0);
        nr[w]=l^(c|r);
      }
      memcpy(row,nr,sizeof row);
    }
    for(int j=0;j<K;j++){
      for(int p=1;p<=MAXP;p++){
        int ok=1; for(int t=T0;t+p<STEPS;t++) if(col[j][t]!=col[j][t+p]){ok=0;break;}
        if(ok){printf("seed=%llu K=%d col=%d period=%d\n",(unsigned long long)seed,K,j,p);break;}
      }
    }
  }
}
