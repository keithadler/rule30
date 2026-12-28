"""Certify rewinds preserving the two 4860-bit patterns."""
import ast
import re
from pathlib import Path
from gen_history import edge

src = Path(__file__).with_name("FifthBand.lean").read_text()
states = ast.literal_eval(re.search(r'band : List Nat := (.*)', src)[1])
steps=[]
for _ in range(640):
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
print("""import FifthBand
open Ruliology.CellularAutomata Rule30LateTwins HeadBand Endpoint
namespace MarkerBand
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 8192""")
print(f'def band : List Nat := {states}')
print(src[src.index('def project'):src.index('theorem first')].replace('4860-n','5500-n').rstrip())
print("""theorem first : Good 4860 21994 (project 4860) := by
  rw [show project 4860=FifthBand.band by decide +kernel]
  exact FifthBand.ready""")
last='first'
for i in range(20,641,20):
    age=21994+sum(steps[:i])
    print(f'theorem g{i} : Good {4860+i} {age} (project {4860+i}) :=\n  grow {last} {steps[i-20:i]} (by decide +kernel)')
    last=f'g{i}'
assert age<=24938
print('''theorem ready : Good 5500 24938 band := by
  have h := g640
  rw [show project 5500=band by decide +kernel] at h
  exact ⟨by decide,fun y nz t q l => h.2 y nz t q (by omega)⟩
def paths : List (List (Nat × Nat)) := [''')
paths=[]
for i in range(16):
    v=states[i]
    for d in range(1,51):
        v=edge(v)
        if d<50 or d%2: continue
        x,q,path=v,0,[]
        for _ in range(d):
            w=bin(x)[2:][::-1]
            q,p,k=min((p+len(t)+1,p,k) for k,t in enumerate(('010','011110'))
                       if (p:=w.find(t,q))>=0)
            assert q<=640
            path.append((p,k))
            x=prev[x]
        assert x==states[i]
        paths.append(path[::-1])
print(',\n'.join('  '+str(p) for p in paths)+']')
print("""theorem routes : band.all (fun u =>
    paths.any fun p => decide (p.length = 50) && History.ok u 640 p) = true := by decide +kernel
#print axioms ready
#print axioms routes
end MarkerBand""")
