// referee's one-sided search, free e. Left row bit d-1 = depth d. phase: c(t)=(t+ph)&1. Condition: col -1 == 1 whenever c(t)==1.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u;
static int A,ph; static long n[80],capn[80]; static int best[80];
#define CAP 180
static int fail_time(u row,int cap){ for(int t=0;t<cap;t++){int c=(t+ph)&1; if(c&&!(row&1))return t; u l=row>>1, r=(row<<1)|c; row=l^(row|r);} return cap;}
// prefix of depth k valid iff conditions at times t<k hold (they depend only on depths<=t+1<=k)
static void go(u row,int k){
  if(k){ // check newest condition only: time k-1 depends on depth<=k ; recheck fully for simplicity
    u r=row; for(int t=0;t<k;t++){int c=(t+ph)&1; if(c&&!(r&1))return; r=(r>>1)^(r|(r<<1)|c);} }
  if(k && (row>>(k-1)&1)){ int h=fail_time(row,CAP); n[k]++; if(h>best[k])best[k]=h; if(h>=CAP)capn[k]++; }
  if(k==A)return; go(row,k+1); go(row|((u)1<<k),k+1);
}
int main(int c,char**v){A=atoi(v[1]);ph=atoi(v[2]);go(0,0);for(int k=1;k<=A;k++)printf("a=%d n=%ld best=%d excess=%d ratio=%.2f cap=%ld\n",k,n[k],best[k],best[k]-k,(best[k]-k)/(double)k,capn[k]);}
