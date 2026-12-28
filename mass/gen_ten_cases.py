"""Find short return times. Lean rechecks every cycle and rejection."""
import ast
from pathlib import Path
import re

source = Path(__file__).with_name('EndpointBand.lean').read_text()
bands = ast.literal_eval(re.search('band : List Nat := (.*)',source)[1])
bands = [x>>1865 for x in bands]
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

def rim(b,r):
    tile=5720487927625727933406857
    x=(b<<r)+tile%(1<<r)
    for _ in range(4):
        x=(x<<84)+tile
    for _ in range(166):
        x=(x>>2)^((x>>1)|x)
    return x

def cycle(b,r):
    for d in range(1,28):
        mod=1<<(4+r+d)
        first=rim(b,r)%mod
        x=first
        for n in range(1,4097):
            if accepts(wave+(x<<84),88+r+d):
                break
            x=step(x)%mod
            if x==first:
                return d,n
    raise ValueError(r)

print('''import WaveCycle
import TenTiles
open Ruliology.CellularAutomata Rule30ZeroCoastBridge Endpoint Repeat84 WaveReturn
namespace FirstTen
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 4096
def endBits (r b : Nat) := join r (unit84%2^r) b
def ceiling (r b : Nat) := if r=5 ∧ b=EndpointBand.band[14]! >>> 1865 then 27 else 17
def Dies (r b : Nat) := ∀ m, ¬SurvivesTo (rep wave (m+1) (rim (endBits r b))) (84*m+(88+r+ceiling r b))
theorem dies {r b d n : Nat} (le : d≤ceiling r b)
    (ok : safeCycle (4+r+d) n (rim (endBits r b))=true) : Dies r b := by
  intro m live
  exact kills ok m (survivesTo_mono (by omega) live)
''')
for i in [6,14]:
    for r in range(84):
        d,n=cycle(bands[i],r)
        k=4+r+d
        x=rim(bands[i],r)%(1<<k)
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
        if i==14 and r==5:
            a=rim(bands[i],r)%(1<<36)
            v=a
            for _ in range(2016):
                v=step(v)%(1<<36)
            tail=[]
            for _ in range(8):
                tail.append(step(tail[-1] if tail else v)%(1<<36))
            print(f'private theorem tail8 : Checked 36 8 {v} {tail[-1]} :=\n  chunk (as:={tail}) (by decide +kernel)')
            ps=proofs[:63]+['tail8']
            while len(ps)>1:
                ps=[f'(link {a} {b})' for a,b in zip(ps[::2],ps[1::2])]
            print(f'theorem peakPath : Checked 36 2024 {a} {tail[-1]} := {ps[0]}')
        while len(proofs)>1:
            proofs=[f'(link {a} {b})' for a,b in zip(proofs[::2],proofs[1::2])]
        proof=f'(close (by decide) (by decide +kernel) {proofs[0]})'
        if i==14 and r==5:
            print(f'theorem peakCycle : safeCycle 36 4096 (rim (endBits 5 (EndpointBand.band[14]! >>> 1865)))=true := {proof}')
        print(f'private theorem c{i}_{r} : Dies {r} (EndpointBand.band[{i}]! >>> 1865) :=\n  dies (d:={d}) (n:={n}) (by decide +kernel) {proof}')
print('''theorem covered {r b : Nat} (lo : r<84) (tip : b∈deepTips) : Dies r b := by
  simp only [deepTips,List.mem_cons,List.not_mem_nil,or_false] at tip
  rcases tip with rfl|rfl''')
for i in [6,14]:
    for r in range(84):
        print('  '+('· ' if r==0 else '  ')+f'rcases r with _|r\n    · exact c{i}_{r}')
    print('    omega')
print('#print axioms covered\nend FirstTen')
