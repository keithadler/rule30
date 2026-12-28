"""Project the last edge band to certify all preceding widths."""
import ast
import re
from pathlib import Path
from gen_history import edge

src = Path(__file__).with_name('Band1200.lean').read_text()
states = ast.literal_eval(re.search(r's1200 : List Nat := (.*)', src)[1])
age = 5163
steps = []
for i in range(1201,1801):
    u = {2*x+b for x in states for b in (0,1)}
    d = 0
    while True:
        v = {edge(x) for x in u}
        if u == v:
            break
        u = v
        d += 1
    d = max(d,1)
    age += d
    steps.append(d)
    states = sorted(v)
assert age == 7904
print('''import BandRewind
open Ruliology.CellularAutomata Rule30LateTwins HeadBand
namespace ChainBand
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000''')
print(f'def band : List Nat := {states}')
print('''
def project (n : Nat) := band.map fun x => x >>> (1800-n)
def checkSteps : Nat → List Nat → Bool
  | _, [] => true
  | w, d::ds => decide (1≤d) && HeadBand.check (project w) (project (w+1)) d &&
    checkSteps (w+1) ds

theorem grow {w T : Nat} (h : Good w T (project w)) (ds : List Nat)
    (ok : checkSteps w ds=true) :
    Good (w+ds.length) (T+ds.sum) (project (w+ds.length)) := by
  induction ds generalizing w T with
  | nil => exact h
  | cons d ds ih =>
    simp only [checkSteps,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.length_cons,List.sum_cons,show w+(ds.length+1)=w+1+ds.length by omega,
        ← Nat.add_assoc]
    exact ih (HeadBand.step h d _ ok.1.1 ok.1.2) ok.2

theorem first : Good 1200 5163 (project 1200) := by
  rw [show project 1200=History.s1200 by decide +kernel]
  exact History.g1200''')
last='first'
for start in range(0,600,20):
    block=steps[start:start+20]
    i=start+1220
    print(f'theorem g{i} : Good {i} {5163+sum(steps[:start+20])} (project {i}) :=\n  grow {last} {block} (by decide +kernel)')
    last=f'g{i}'
print('''theorem ready : Good 1800 7904 band := by
  have h := g1800
  rwa [show project 1800=band by decide +kernel] at h
#print axioms ready''')
prev = {edge(x):x for x in states}
paths=[]
for v in states:
    q=0
    route=[]
    for _ in range(158):
        w=bin(v)[2:][::-1]
        q,p,k=min((p+len(t)+1,p,k) for k,t in enumerate(('010','011110'))
                  if (p:=w.find(t,q))>=0)
        assert q<=1700
        route.append((p,k))
        v=prev[v]
    paths.append(route[::-1])
print('def paths : List (List (Nat × Nat)) := [')
print(',\n'.join('  '+str(path) for path in paths)+']')
print('''theorem routes : band.all (fun u => paths.any (fun p =>
    decide (p.length = 158) && History.ok u 1700 p)) = true := by decide +kernel
#print axioms routes
end ChainBand''')
