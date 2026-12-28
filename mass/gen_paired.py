"""Enumerate suffixes after each pair. Lean rechecks the search and both sharp examples."""
from pathlib import Path
import ast
import re
from gen_history import edge

src=Path(__file__).with_name('EndpointBand.lean').read_text()
bands=ast.literal_eval(re.search('band : List Nat := (.*)',src)[1])
heads=[bands[i]>>1865 for i in (6,14)]

def passes(x,n):
    last=0
    for t in range(n):
        if x&1:
            if t-last>=10: return False
        elif t:
            if t-last not in (6,10): return False
            last=t
        x=(x>>1)^(x|(x<<1))
    return True

print('''import PairedSearch
open Ruliology.CellularAutomata Rule30ZeroCoastBridge Endpoint
namespace Paired
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096''')
for p,t,tile,lo in [('false',176,18710701909845843435208973,12),('true',182,17573322286255905340146557,18)]:
    def small(x):
        for _ in range(5): x=(x<<84)+tile
        for _ in range(t): x=edge(x)
        return (x<<84)+9033412154058778556068118
    w=84+420-2*t
    s=[0]
    print(f'private theorem c{p}0 : Cover {p} 0 [0] := base {p}')
    for n in range(1,lo+16):
        s=[z for x in s for z in (x,x+(1<<(n-1))) if passes(small(z),w+n)]
        print(f'private theorem c{p}{n} : Cover {p} {n} {s} := grow {p} c{p}{n-1} (by decide +kernel)')
        if n>=lo:
            print(f'private theorem d{p}{n} : Dead {p} {n} := close {p} (by decide) c{p}{n} (by decide +kernel)')
            for x in s:
                for i,h in enumerate(heads):
                    if passes(small((h<<n)+x),363-t): witness=(x,n,i)
    x,n,i=witness
    print(f'def witness{p} := {x} + 2^{n} * deepTips[{i}]!')
    print(f'theorem edge{p} : witness{p} >>> {n} ∈ deepTips ∧ SurvivesTo (small {p} witness{p}) {363-t} := by decide +kernel')
    print(f'theorem dead{p} (n : Nat) (l : {lo}≤n) (h : n≤{lo+15}) : Dead {p} n := by')
    print('  rcases (show '+' ∨ '.join(f'n={i}' for i in range(lo,lo+16))+' by omega) with '+'|'.join(['rfl']*16))
    for n in range(lo,lo+16):
        print(f'  · exact d{p}{n}')
print('end Paired')
