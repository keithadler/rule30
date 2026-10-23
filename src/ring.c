// Rule 30 on a ring of N cells. Mode "all": every state, prints aggregated (N, transient, period, count).
// Mode "seed": single black cell, prints (N, transient, period) found by Brent cycle detection.  Usage: ring all Nlo Nhi | ring seed Nlo Nhi
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static inline uint64_t step(uint64_t s,int N){ uint64_t m=(N==64)?~0ULL:((1ULL<<N)-1);
  uint64_t l=((s<<1)|(s>>(N-1)))&m; uint64_t r=((s>>1)|(s<<(N-1)))&m; return (l^(s|r))&m; }
// bit i = cell i; left neighbor of i is i-1 -> l has bit i = s bit i-1 => s<<1. right neighbor i+1 -> s>>1.
static int cmp(const void*a,const void*b){uint64_t x=*(const uint64_t*)a,y=*(const uint64_t*)b;return x<y?-1:x>y;}
int main(int argc,char**argv){
  int all=!strcmp(argv[1],"all"); int lo=atoi(argv[2]),hi=atoi(argv[3]);
  for(int N=lo;N<=hi;N++){
    if(all){
      uint64_t S=1ULL<<N; uint32_t *tail=malloc(S*4),*per=malloc(S*4); uint8_t *col=calloc(S,1); uint32_t *path=malloc(S*4);
      for(uint64_t s0=0;s0<S;s0++){ if(col[s0])continue;
        uint64_t n=0,s=s0; while(col[s]==0){col[s]=1;path[n++]=s;s=step(s,N);}
        uint64_t k=n;
        if(col[s]==1){ // new cycle: find where s sits in path
          uint64_t j=0; while(path[j]!=s)j++;
          uint32_t cl=n-j; for(uint64_t q=j;q<n;q++){tail[path[q]]=0;per[path[q]]=cl;col[path[q]]=2;} k=j;
          for(int64_t q=(int64_t)k-1;q>=0;q--){tail[path[q]]=tail[path[q+1]]+1;per[path[q]]=cl;col[path[q]]=2;}
        } else { for(int64_t q=(int64_t)n-1;q>=0;q--){uint64_t nx=(q==(int64_t)n-1)?s:path[q+1];tail[path[q]]=tail[nx]+1;per[path[q]]=per[nx];col[path[q]]=2;} }
      }
      // aggregate by (tail,per): use simple sort of keys
      uint64_t *key=malloc(S*8); for(uint64_t s0=0;s0<S;s0++) key[s0]=((uint64_t)tail[s0]<<32)|per[s0];
      qsort(key,S,8,cmp);
      for(uint64_t i=0;i<S;){uint64_t j=i;while(j<S&&key[j]==key[i])j++; printf("all %d %llu %llu %llu\n",N,key[i]>>32,key[i]&0xffffffff,j-i); i=j;}
      free(tail);free(per);free(col);free(path);free(key);
    } else {
      uint64_t s0=1,pw=1,lam=1,s=s0,h=step(s0,N); 
      while(s!=h){ if(pw==lam){s=h;pw<<=1;lam=0;} h=step(h,N);lam++; if(pw>(1ULL<<34)){lam=0;break;} }
      if(!lam){printf("seed %d too-long\n",N);fflush(stdout);continue;}
      uint64_t a=s0,b=s0; for(uint64_t i=0;i<lam;i++)b=step(b,N);
      uint64_t mu=0; while(a!=b){a=step(a,N);b=step(b,N);mu++;}
      printf("seed %d %llu %llu\n",N,mu,lam); fflush(stdout);
    }
  }
}
