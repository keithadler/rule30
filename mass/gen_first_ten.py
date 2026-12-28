"""Certify rewinds preserving the two 1935-bit patterns."""
import ast
import re
from pathlib import Path
from gen_history import edge

src = Path(__file__).with_name("EndpointBand.lean").read_text()
states = ast.literal_eval(re.search(r'band : List Nat := (.*)', src)[1])
steps=[]
for _ in range(100):
    u={2*x+b for x in states for b in (0,1)}
    d=0
    while True:
        v={edge(x) for x in u}
        if v==u: break
        d+=1
        u=v
    states=sorted(v)
    steps.append(max(d,1))
prev={edge(x):x for x in states}
assert len(prev)==16
print("""import PairTest
open Ruliology.CellularAutomata Rule30LateTwins HeadBand Endpoint
namespace FirstTenBand
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 4096""")
print(f'def band : List Nat := {states}')
print(src[src.index('def project'):src.index('theorem first')].replace('3800-n','3900-n').rstrip())
print("""theorem first : Good 3800 17092 (project 3800) := by
  rw [show project 3800=EndpointBand.band by decide +kernel]
  exact EndpointBand.ready""")
last='first'
for i in range(20,101,20):
    age=17092+sum(steps[:i])
    print(f'theorem g{i} : Good {3800+i} {age} (project {3800+i}) :=\n  grow {last} {steps[i-20:i]} (by decide +kernel)')
    last=f'g{i}'
assert age<=18000
print('''theorem ready : Good 3900 18000 band := by
  have h := g100
  rw [show project 3900=band by decide +kernel] at h
  exact ⟨by decide,fun y nz t q l => h.2 y nz t q (by omega)⟩
def paths : List (List (Nat × Nat)) := [''')
paths=[]
for i in [6,14]:
    v=states[i]
    for d in range(1,191):
        v=edge(v)
        if d<182 or d%2: continue
        x,q,path=v,0,[]
        for _ in range(d):
            w=bin(x)[2:][::-1]
            q,p,k=min((p+len(t)+1,p,k) for k,t in enumerate(('010','011110'))
                       if (p:=w.find(t,q))>=0)
            assert q<=1965
            path.append((p,k))
            x=prev[x]
        assert x==states[i]
        paths.append(path[::-1])
print(',\n'.join('  '+str(p) for p in paths)+']')
print("""theorem routes : band.all (fun u =>
    decide (u >>> 2100 ∉ tips) || (decide (u >>> 1965 ∈ deepTips) &&
    (List.range 5).all fun j => paths.any fun p =>
      decide (p.length = 182+2*j) && History.ok u 1965 p)) = true := by decide +kernel
#print axioms ready
#print axioms routes
end FirstTenBand""")
