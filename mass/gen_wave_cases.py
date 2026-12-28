"""Find short return times. Lean rechecks every cycle and rejection."""
import ast
from pathlib import Path
import re

source = Path(__file__).with_name('ChainBand.lean').read_text()
bands = ast.literal_eval(re.search('band : List Nat := (.*)',source)[1])
wave = 9033412154058778556068118

def step(x):
    x=(x<<168)+(wave<<84)+wave
    for _ in range(84):
        x=(x>>2)^((x>>1)|x)
    return x

def accepts(x,n):
    last=0
    for i in range(n):
        if i:
            if x&1:
                if i-last>=10:
                    return False
            elif i-last in (6,10):
                last=i
            else:
                return False
        x=(x>>1)^(x|(x<<1))
    return True

def cycle(b,r):
    for d in range(1,21):
        mod=1<<(r+d)
        first=((b<<r)+wave%(1<<r))%mod
        x=first
        for n in range(1,1025):
            if accepts(wave+(x<<84),84+r+d):
                break
            x=step(x)%mod
            if x==first:
                return d,n
    raise ValueError(r)

print('''import WaveCycle
open Ruliology.CellularAutomata Endpoint
namespace WaveReturn
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048''')
for i in [6,14]:
    for r in range(84):
        d,n=cycle(bands[i],r)
        k=r+d
        x=((bands[i]<<r)+wave%(1<<r))%(1<<k)
        proofs=[]
        chunk=min(32,n)
        for j in range(n//chunk):
            y=x
            states=[]
            for _ in range(chunk):
                y=step(y)%(1<<k)
                states.append(y)
            name=f's{i}_{r}_{j}'
            print(f'private theorem {name} : Checked {k} {chunk} {x} {y} :=\n  chunk (as:={states}) (by decide +kernel)')
            proofs.append(name)
            x=y
        while len(proofs)>1:
            proofs=[f'(link {a} {b})' for a,b in zip(proofs[::2],proofs[1::2])]
        proof=f'(close (by decide) (by decide +kernel) {proofs[0]})'
        print(f'private theorem c{i}_{r} : Stop {r} (ChainBand.band[{i}]!) :=\n  stop (d:={d}) (n:={n}) (by decide) {proof}')
print('''theorem covered {r b : Nat} (lo : r<84) (tip : b∈tips) : Stop r b := by
  simp only [tips,List.mem_cons,List.not_mem_nil,or_false] at tip
  rcases tip with rfl|rfl''')
for i in [6,14]:
    for r in range(84):
        print('  '+('· ' if r==0 else '  ')+f'rcases r with _|r\n    · exact c{i}_{r}')
    print('    omega')
print('#print axioms covered\nend WaveReturn')
