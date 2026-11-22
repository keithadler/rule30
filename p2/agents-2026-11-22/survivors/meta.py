import sys,random
random.seed(1)
# attractor strip at time t0 (t0 %8==0), cells 1..14 ; random cells beyond (width m). how often does gap-2 break within T steps?
R=0b100000; row=R
for t in range(4000): row=((row<<1)|(t&1))^(row|(row>>1)); row&=(1<<400)-1
for k in (14,16,20,24,30,40):
    strip=row&((1<<k)-1)
    T=3000; trials=300; broke=0; times=[]
    for _ in range(trials):
        r=strip|(random.getrandbits(T+50)<<k)   # random infinite continuation
        ok=True
        for t in range(4000,4000+T):
            c=t&1
            if c==0:
                want=1 if t%4==2 else 0   # from picture: col1=1 at t=2 mod 4
                if (r&1)!=want: ok=False; times.append(t-4000); break
            r=((r<<1)|c)^(r|(r>>1)); r&=(1<<(T+60))-1
        broke+=not ok
    times.sort()
    print(f"keep {k} cells, random beyond: broke {broke}/{trials}; break times median {times[len(times)//2] if times else None} max {times[-1] if times else None}")
