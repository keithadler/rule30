"""Generate a second rewind certificate preserving the full 1800-bit band."""
import ast
import re
from pathlib import Path
from gen_history import edge

src = Path(__file__).with_name("ChainBand.lean").read_text()
states = ast.literal_eval(re.search(r'band : List Nat := (.*)', src)[1])
steps = []
width = 3800
for i in range(1801,width+1):
    u = {2*x+b for x in states for b in (0,1)}
    d = 0
    while True:
        v = {edge(x) for x in u}
        if u == v:
            break
        u = v
        d += 1
    steps.append(max(d,1))
    states = sorted(v)
prev = {edge(x):x for x in states}
paths=[]
for v in states:
    q=0
    route=[]
    for _ in range(158):
        w=bin(v)[2:][::-1]
        q,p,k=min((p+len(t)+1,p,k) for k,t in enumerate(('010','011110'))
                  if (p:=w.find(t,q))>=0)
        assert q<=width-1800, q
        route.append((p,k))
        v=prev[v]
    paths.append(route[::-1])
template = Path(__file__).with_name("ChainBand.lean").read_text()
print("""import ChainBand
open Ruliology.CellularAutomata Rule30LateTwins HeadBand
namespace EndpointBand
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4096""")
print(f'def band : List Nat := {states}')
print(template[template.index('def project'):template.index('theorem first')].replace('1800-n',f'{width}-n').rstrip())
print("""theorem first : Good 1800 7904 (project 1800) := by
  rw [show project 1800=ChainBand.band by decide +kernel]
  exact ChainBand.ready""")
last='first'
for start in range(0,len(steps),20):
    block=steps[start:start+20]
    i=start+1820
    age=7904+sum(steps[:start+20])
    print(f'theorem g{i} : Good {i} {age} (project {i}) :=\n  grow {last} {block} (by decide +kernel)')
    last=f'g{i}'
print(f"""theorem ready : Good {width} {age} band := by
  have h := {last}
  rwa [show project {width}=band by decide +kernel] at h
#print axioms ready""")
print('def paths : List (List (Nat × Nat)) := [')
print(',\n'.join('  '+str(path) for path in paths)+']')
print("""theorem routes : band.all (fun u => paths.any (fun p =>
    decide (p.length = 158) && History.ok u 2000 p)) = true := by decide +kernel
#print axioms routes
end EndpointBand""")
