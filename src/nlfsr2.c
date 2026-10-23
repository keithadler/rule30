// tau=2 traveling backgrounds as cycles of a nonlinear shift register: F^2(x)(i) = x(i-D) (shift left by D per two steps).
// F^2(x)(i) = e ^ (a|b) ^ ((a^(b|c)) | (b^(c|d)))  with e,a,b,c,d = x(i-2..i+2), so  x(i-D) = e ^ H(a,b,c,d), a recurrence read leftwards.
// Window of D+2 cells (bit k = x(j+1+k)); new cell x(j) uses bits D-3 (e), D-2 (a), D-1 (b), D (c), D+1 (d). Prints every cycle of length <= PMAX as a bit string.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc,char**argv){
  int D=atoi(argv[1]); uint64_t PMAX=argc>2?strtoull(argv[2],0,10):4000;
  uint64_t S=1ULL<<(D+2), mask=S-1; uint8_t *col=calloc(S,1); uint64_t cap=1<<20; uint64_t *path=malloc(cap*8);
  long ncyc=0; 
  for(uint64_t s0=0;s0<S;s0++){ if(col[s0])continue;
    uint64_t n=0,s=s0;
    while(col[s]==0){ col[s]=1; if(n==cap){cap*=2;path=realloc(path,cap*8);} path[n++]=s;
      int e=(s>>(D-3))&1,a=(s>>(D-2))&1,b=(s>>(D-1))&1,c=(s>>D)&1,d=(s>>(D+1))&1;
      uint64_t nb=e^(a|b)^((a^(b|c))|(b^(c|d))); s=((s<<1)&mask)|nb; }
    if(col[s]==1){ uint64_t j=0; while(path[j]!=s)j++; uint64_t P=n-j; ncyc++;
      printf("D=%d cycle P=%llu ",D,(unsigned long long)P);
      if(P<=PMAX){ for(uint64_t t=0;t<P;t++) putchar('0'+(path[j+t]&1)); } putchar('\n'); }
    for(uint64_t q=0;q<n;q++) col[path[q]]=2;
  }
  fprintf(stderr,"D=%d: %ld cycles\n",D,ncyc);
}
