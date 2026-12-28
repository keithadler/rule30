"""Certify rewinds preserving the two 5500-bit patterns."""
import ast
import re
from pathlib import Path
def edge(x): return (x>>2)^((x>>1)|x)

src = Path(__file__).with_name("MarkerBand.lean").read_text()
states = ast.literal_eval(re.search(r'band : List Nat := (.*)', src)[1])
steps=[]
for _ in range(500):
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
print("""import MarkerBand
open Ruliology.CellularAutomata Rule30LateTwins HeadBand Endpoint
namespace OuterBand
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 8192""")
print(f'def band : List Nat := {states}')
print(src[src.index('def project'):src.index('theorem first')].replace('5500-n','6000-n').rstrip())
print("""theorem first : Good 5500 24938 (project 5500) := by
  rw [show project 5500=MarkerBand.band by decide +kernel]
  exact MarkerBand.ready""")
last='first'
for i in range(20,501,20):
    age=24938+sum(steps[:i])
    print(f'theorem g{i} : Good {5500+i} {age} (project {5500+i}) :=\n  grow {last} {steps[i-20:i]} (by decide +kernel)')
    last=f'g{i}'
assert age<=27500
print('''theorem ready : Good 6000 27500 band := by
  have h := g500
  rw [show project 6000=band by decide +kernel] at h
  exact ⟨by decide,fun y nz t q l => h.2 y nz t q (by omega)⟩
def paths : List (List (Nat × Nat)) := [''')
paths=[]
for i in range(16):
    v=states[i]
    for d in range(1,41):
        v=edge(v)
        if d<40 or d%2: continue
        x,q,path=v,0,[]
        for _ in range(d):
            w=bin(x)[2:][::-1]
            q,p,k=min((p+len(t)+1,p,k) for k,t in enumerate(('010','011110'))
                       if (p:=w.find(t,q))>=0)
            assert q<=500
            path.append((p,k))
            x=prev[x]
        assert x==states[i]
        paths.append(path[::-1])
print(',\n'.join('  '+str(p) for p in paths)+']')
print("""theorem routes : band.all (fun u =>
    paths.any fun p => decide (p.length = 40) && History.ok u 500 p) = true := by decide +kernel
#print axioms ready
#print axioms routes
end OuterBand""")
