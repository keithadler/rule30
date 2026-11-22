// exhaustive: all right halves width<=W, both phases; first entry into any of 5 sets
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define NW 64
static const char*names[5]={"T35","T2","T2b","T2c","T25"};
static int K[5]; static uint64_t *S[5][2]; static int N[5][2];
static int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
static void load(int i,const char*dir){char fn[1024];snprintf(fn,1024,"%s/cert_%s.txt",dir,names[i]);FILE*f=fopen(fn,"r");char line[256];
  S[i][0]=malloc(8*2000);S[i][1]=malloc(8*2000);
  while(fgets(line,256,f)){ if(line[0]=='#'){K[i]=atoi(strstr(line,"k=")+2);continue;} int p; unsigned long long s; sscanf(line,"%d %llu",&p,&s); S[i][p][N[i][p]++]=s;}
  fclose(f); for(int p=0;p<2;p++)qsort(S[i][p],N[i][p],8,cmp);}
static int in(int i,int c,uint64_t low){ uint64_t v=low&((1ULL<<K[i])-1); return bsearch(&v,S[i][c],N[i][c],8,cmp)!=NULL;}
int main(int argc,char**argv){
  int W=atoi(argv[2]); int TM=atoi(argv[3]);
  for(int i=0;i<5;i++)load(i,argv[1]);
  long cnt[6]={0}; int worst[5]={0}; long wR[5]={0}; int wph[5]={0};
  static uint64_t row[NW],nr[NW];
  for(int ph=0;ph<2;ph++) for(long R=0;R<(1L<<W);R++){
    memset(row,0,sizeof row); row[0]=R; int used=1; int ent=-1,t;
    for(t=0;t<TM;t++){
      int c=(t+ph)&1;
      for(int i=0;i<5;i++) if(in(i,c,row[0])){ent=i;break;}
      if(ent>=0)break;
      // new = ((row<<1)|c) ^ (row | (row>>1))
      if(used<NW && row[used-1]>>62) used++;
      for(int j=0;j<used;j++){
        uint64_t l=(row[j]<<1)|(j?row[j-1]>>63:(uint64_t)c);
        uint64_t r=(row[j]>>1)|((j+1<NW?row[j+1]:0)<<63);
        nr[j]=l^(row[j]|r);
      }
      memcpy(row,nr,8*used);
    }
    if(ent<0){cnt[5]++; if(cnt[5]<10)printf("unclassified ph=%d R=%ld\n",ph,R);}
    else{cnt[ent]++; if(t>worst[ent]){worst[ent]=t;wR[ent]=R;wph[ent]=ph;}}
  }
  for(int i=0;i<5;i++)printf("%s: %ld  latest entry t=%d (ph=%d R=%ld)\n",names[i],cnt[i],worst[i],wph[i],wR[i]);
  printf("unclassified: %ld\n",cnt[5]);
}
