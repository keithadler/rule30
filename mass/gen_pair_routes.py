"""Generate Lean certificates for the two phases and five reset times."""
import ast
import re
from pathlib import Path
from gen_history import edge

src = Path(__file__).with_name("EndpointBand.lean").read_text()
states = ast.literal_eval(re.search(r'band : List Nat := (.*)', src)[1])
prev = {edge(v): v for v in states}
assert len(prev) == 16
print("""import EndpointTest
namespace Endpoint
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096
def deepTips := [EndpointBand.band[6]! >>> 1865, EndpointBand.band[14]! >>> 1865]
def pairPaths : List (List (Nat × Nat)) := [""")
paths = []
for i in [6,14]:
    v = states[i]
    for d in range(1,183):
        v = edge(v)
        if d < 174 or d%2:
            continue
        x, q, path = v, 0, []
        for _ in range(d):
            w = bin(x)[2:][::-1]
            q,p,k = min((p+len(t)+1,p,k) for k,t in enumerate(('010','011110'))
                        if (p := w.find(t,q)) >= 0)
            assert q <= 1865
            path.append((p,k))
            x = prev[x]
        assert x == states[i]
        paths.append(path[::-1])
print(',\n'.join('  '+str(p) for p in paths)+']')
print("""theorem pairRoutes : EndpointBand.band.all (fun u =>
    decide (u >>> 2000 ∉ tips) || (decide (u >>> 1865 ∈ deepTips) &&
    (List.range 5).all fun j => pairPaths.any fun p =>
      decide (p.length = 174+2*j) && History.ok u 1865 p)) = true := by decide +kernel
theorem projectTips : deepTips.all (fun b => decide (b >>> 135 ∈ tips)) = true := by
  decide +kernel
#print axioms pairRoutes
end Endpoint""")
