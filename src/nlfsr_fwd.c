// FORWARD version (F(x)=x shifted right by D): x(i+D) = x(i-1)^(x(i)|x(i+1)); tau=1 traveling backgrounds as cycles of a nonlinear shift register.
// F(x)(i) = x(i-1) ^ (x(i) | x(i+1)). F(x) = x shifted left by D (x(i-D)) gives the leftward recurrence
//   x(j) = x(j+D-1) ^ (x(j+D) | x(j+D+1)).   State = window of D+1 cells; the map is NOT a bijection (OR), so cycles live in the image.
// Every cycle of length P is a ring state of period P with F(x) = S^{-D} x. It is an alternating-site background when, along some residue class mod g=gcd(D,P) of the
// generated sequence b, b[t+D] != b[t] for every t in the class (site 0 flips every step).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc,char**argv){
  int Dlo=atoi(argv[1]),Dhi=atoi(argv[2]);
  for(int D=Dlo;D<=Dhi;D++){
    uint64_t S=1ULL<<(D+1), mask=S-1; uint8_t *col=calloc(S,1); uint32_t *path=malloc(S*4);
    long ncyc=0, nalt=0; printf("D=%d:",D);
    for(uint64_t s0=0;s0<S;s0++){ if(col[s0])continue;
      uint64_t n=0,s=s0;
      while(col[s]==0){ col[s]=1; path[n++]=s; uint64_t nb=((s&1)^(((s>>1)&1)|((s>>2)&1))); s=(s>>1)|(nb<<D); }
      if(col[s]==1){ uint64_t j=0; while(path[j]!=s)j++; uint64_t P=n-j; ncyc++;
        // sequence of generated bits along the cycle: bit 0 of each state on the cycle
        static uint8_t b[1<<20]; int ok=(P<=(1<<19));
        if(ok){ for(uint64_t t=0;t<P;t++) b[t]=(path[j+t]>>D)&1;
          uint64_t g=P; { uint64_t a=D,c=P; while(c){uint64_t r=a%c;a=c;c=r;} g=a; }
          int alt=0; for(uint64_t r=0;r<g&&!alt;r++){ int good=1; for(uint64_t t=r;t<P;t+=g){ if(b[(t+D)%P]==b[t]){good=0;break;} } if(good) alt=1; }
          if(alt){ nalt++; printf(" [P=%llu, g=%llu]",(unsigned long long)P,(unsigned long long)g); } }
        for(uint64_t q=0;q<n;q++) col[path[q]]=2; }
      else for(uint64_t q=0;q<n;q++) col[path[q]]=2;
    }
    printf("  (cycles %ld, alternating %ld)\n",ncyc,nalt); fflush(stdout); free(col);free(path);
  }
}
