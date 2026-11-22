// one-sided survivors with free e (and optionally no-11). phase ph: c(t)=(t+ph)&1
// left row: bit k-1 = depth k (uint64 pair -> use __int128)
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int ph, no11, A;
static long cnt[200]; static int best[200]; static u128 bestL[200];
static long hist[200][260];
// forward sim from row L (width a), return first time t at which condition fails (col -1 must be 1 when c(t)=1), cap
static int horizon(u128 row, int cap, int checkno11){
    int prev_e=0;
    for(int t=0;t<cap;t++){
        int c=(t+ph)&1;
        if(c){ if(!(row&1)) return t; }
        else if(checkno11){ int e=!(row&1); if(e&&prev_e) return t; prev_e=e; }
        row=(row>>1)^(row|(row<<1)|(u128)c);
    }
    return cap;
}
// DFS over left halves by depth using the local validity: we enumerate L by brute force on valid prefixes:
// prefix L(1..k) valid iff its evolution restricted to the light cone is OK: simulate cone.
// simpler: enumerate rows of width a recursively, checking the cone condition for prefix k: cells at depth<=k-t at time t are determined.
static int cone_ok(u128 row,int k){ // row has bits depth1..k known; times t< k: col -1 at time t known if 1<=k-t
    u128 mask=(k>=128)?~(u128)0:(((u128)1<<k)-1); int prev_e=0;
    for(int t=0;t<k;t++){
        int c=(t+ph)&1;
        if(c){ if(!(row&1)) return 0; }
        else if(no11){ int e=!(row&1); if(e&&prev_e) return 0; prev_e=e; }
        row=((row>>1)^(row|(row<<1)|(u128)c));
        mask>>=1; row&=mask;
    }
    return 1;
}
static void dfs(u128 row,int k){
    if(k>0 && !cone_ok(row,k)) return;
    if(k>0 && (row>>(k-1)&1)){ // width exactly k
        int h=horizon(row,250,no11); cnt[k]++;
        if(h>best[k]){best[k]=h;bestL[k]=row;}
        hist[k][h]++;
    }
    if(k==A) return;
    dfs(row,k+1); dfs(row|((u128)1<<k),k+1);
}
int main(int argc,char**argv){
    A=atoi(argv[1]); ph=atoi(argv[2]); no11=atoi(argv[3]);
    dfs(0,0);
    for(int k=1;k<=A;k++){ printf("a=%d n=%ld best=%d excess=%d L=",k,cnt[k],best[k],best[k]-k);
        for(int j=0;j<k;j++) putchar('0'+(int)(bestL[k]>>j&1)); 
        // survivors >= k+ something
        long s=0; printf("  tail:"); for(int h=249;h>=0;h--){ s+=hist[k][h]; if(h==k+10||h==k+20||h==k+30||h==k+40) printf(" >=a+%d:%ld",h-k,s);} 
        printf("  cap:%ld\n",hist[k][250]);
    }
}
