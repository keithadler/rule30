import sys
from trap2 import trap, elang
for m in map(int,sys.argv[1:]):
    start,S=trap(m,4096)
    cnt,succ=elang(S,m,80)
    print(m,'trap',len(S),'words n=30,60,80:',cnt[29],cnt[59],cnt[79],'ratio',round((cnt[79]/cnt[59])**(1/20),4),flush=True)
