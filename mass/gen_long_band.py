"""Certify rewinds preserving the two 4860-bit patterns."""
import ast
import re
from pathlib import Path
from gen_history import edge

src = Path(__file__).with_name("OuterBand.lean").read_text()
states = ast.literal_eval(re.search(r'band : List Nat := (.*)', src)[1])
prev={edge(x):x for x in states}
assert len(prev)==16
print("""import OuterBand
open Ruliology.CellularAutomata Rule30LateTwins HeadBand Endpoint
namespace LongBand
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 8192
abbrev band := OuterBand.band
theorem ready : Good 6000 28000 band := by
  have h := OuterBand.ready
  exact ⟨by decide,fun y nz t q l => h.2 y nz t q (by omega)⟩
def paths : List (List (Nat × Nat)) := [""")
paths=[]
for i in range(16):
    v=states[i]
    for d in range(1,97):
        v=edge(v)
        if d<96 or d%2: continue
        x,q,path=v,0,[]
        for _ in range(d):
            w=bin(x)[2:][::-1]
            q,p,k=min((p+len(t)+1,p,k) for k,t in enumerate(('010','011110'))
                       if (p:=w.find(t,q))>=0)
            assert q<=1140
            path.append((p,k))
            x=prev[x]
        assert x==states[i]
        paths.append(path[::-1])
print(',\n'.join('  '+str(p) for p in paths)+']')
print("""theorem routes : band.all (fun u =>
    paths.any fun p => decide (p.length = 96) && History.ok u 1140 p) = true := by decide +kernel
#print axioms ready
#print axioms routes
end LongBand""")
