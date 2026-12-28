import TenSearch
open Ruliology.CellularAutomata Rule30ZeroCoastBridge Endpoint
namespace FirstTen
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096
private theorem c0 : Cover 0 [0] := base
private theorem c1 : Cover 1 [1] := grow c0 (by decide +kernel)
private theorem c2 : Cover 2 [1] := grow c1 (by decide +kernel)
private theorem c3 : Cover 3 [1, 5] := grow c2 (by decide +kernel)
private theorem c4 : Cover 4 [9, 13] := grow c3 (by decide +kernel)
private theorem c5 : Cover 5 [9, 13] := grow c4 (by decide +kernel)
private theorem c6 : Cover 6 [9, 13] := grow c5 (by decide +kernel)
private theorem c7 : Cover 7 [9, 77] := grow c6 (by decide +kernel)
private theorem c8 : Cover 8 [137, 205] := grow c7 (by decide +kernel)
private theorem c9 : Cover 9 [137, 393, 461] := grow c8 (by decide +kernel)
private theorem c10 : Cover 10 [649, 905, 461] := grow c9 (by decide +kernel)
private theorem c11 : Cover 11 [1673, 1929, 1485] := grow c10 (by decide +kernel)
private theorem c12 : Cover 12 [3721, 1929, 1485] := grow c11 (by decide +kernel)
private theorem c13 : Cover 13 [7817, 1929, 1485, 5581] := grow c12 (by decide +kernel)
private theorem c14 : Cover 14 [7817, 1929, 1485, 5581] := grow c13 (by decide +kernel)
private theorem c15 : Cover 15 [7817, 24201, 1929, 1485, 21965] := grow c14 (by decide +kernel)
private theorem c16 : Cover 16 [7817, 56969, 1929, 1485, 54733] := grow c15 (by decide +kernel)
private theorem d16 : Dead 16 := close (by decide) c16 (by decide +kernel)
private theorem c17 : Cover 17 [7817, 122505, 1929, 1485, 120269] := grow c16 (by decide +kernel)
private theorem d17 : Dead 17 := close (by decide) c17 (by decide +kernel)
private theorem c18 : Cover 18 [138889, 253577, 133001, 132557, 251341] := grow c17 (by decide +kernel)
private theorem d18 : Dead 18 := close (by decide) c18 (by decide +kernel)
private theorem c19 : Cover 19 [401033, 515721, 133001, 395145, 132557, 251341, 513485] := grow c18 (by decide +kernel)
private theorem d19 : Dead 19 := close (by decide) c19 (by decide +kernel)
private theorem c20 : Cover 20 [401033, 515721, 657289, 395145, 656845, 775629, 513485] := grow c19 (by decide +kernel)
private theorem d20 : Dead 20 := close (by decide) c20 (by decide +kernel)
private theorem c21 : Cover 21 [401033, 515721, 1564297, 1705865, 395145, 1705421, 1824205, 1562061] := grow c20 (by decide +kernel)
private theorem d21 : Dead 21 := close (by decide) c21 (by decide +kernel)
private theorem c22 : Cover 22 [401033, 515721, 3661449, 3803017, 2492297, 3802573, 3921357, 3659213] := grow c21 (by decide +kernel)
private theorem d22 : Dead 22 := close (by decide) c22 (by decide +kernel)
private theorem c23 : Cover 23 [401033, 4710025, 3661449, 7997321, 6686601, 3802573, 7996877, 8115661, 7853517] := grow c22 (by decide +kernel)
private theorem d23 : Dead 23 := close (by decide) c23 (by decide +kernel)
private theorem c24 : Cover 24 [8789641, 13098633, 3661449, 16385929, 15075209, 12191181, 7996877, 16504269, 7853517] := grow c23 (by decide +kernel)
private theorem d24 : Dead 24 := close (by decide) c24 (by decide +kernel)
private theorem c25 : Cover 25 [8789641, 25566857, 29875849, 3661449, 16385929, 33163145, 31852425, 28968397, 7996877, 16504269, 33281485, 7853517] := grow c24 (by decide +kernel)
private theorem d25 : Dead 25 := close (by decide) c25 (by decide +kernel)
private theorem c26 : Cover 26 [42344073, 25566857, 63430281, 3661449, 49940361, 33163145, 31852425, 62522829, 41551309, 16504269, 33281485, 41407949] := grow c25 (by decide +kernel)
private theorem d26 : Dead 26 := close (by decide) c26 (by decide +kernel)
private theorem c27 : Cover 27 [109452937, 92675721, 63430281, 3661449, 70770313, 117049225, 33163145, 98961289, 62522829, 108660173, 16504269, 33281485, 108516813] := grow c26 (by decide +kernel)
private theorem d27 : Dead 27 := close (by decide) c27 (by decide +kernel)
private theorem c28 : Cover 28 [109452937, 92675721, 197648009, 137879177, 70770313, 117049225, 33163145, 233179017, 62522829, 242877901, 150721997, 33281485, 242734541] := grow c27 (by decide +kernel)
private theorem d28 : Dead 28 := close (by decide) c28 (by decide +kernel)
private theorem c29 : Cover 29 [109452937, 361111177, 197648009, 137879177, 70770313, 117049225, 33163145, 233179017, 501614473, 62522829, 330958285, 511313357, 150721997, 33281485, 242734541, 511169997] := grow c28 (by decide +kernel)
private theorem d29 : Dead 29 := close (by decide) c29 (by decide +kernel)
private theorem c30 : Cover 30 [109452937, 897982089, 197648009, 674750089, 70770313, 117049225, 33163145, 770049929, 1038485385, 62522829, 867829197, 1048184269, 687592909, 33281485, 779605453, 511169997] := grow c29 (by decide +kernel)
private theorem d30 : Dead 30 := close (by decide) c30 (by decide +kernel)
private theorem c31 : Cover 31 [1183194761, 897982089, 1971723913, 197648009, 1271389833, 1748491913, 70770313, 117049225, 1190791049, 1106904969, 1843791753, 1038485385, 1136264653, 867829197, 1048184269, 687592909, 33281485, 1107023309, 779605453, 511169997] := grow c30 (by decide +kernel)
private theorem d31 : Dead 31 := close (by decide) c31 (by decide +kernel)
theorem all_dead {n : Nat} (l : 16≤n) (h : n≤31) : Dead n := by
  rcases (show n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=29 ∨ n=30 ∨ n=31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact d16
  · exact d17
  · exact d18
  · exact d19
  · exact d20
  · exact d21
  · exact d22
  · exact d23
  · exact d24
  · exact d25
  · exact d26
  · exact d27
  · exact d28
  · exact d29
  · exact d30
  · exact d31
def witness := 70770313 + 2^31 * deepTips[1]!
theorem edge : witness >>> 31 ∈ deepTips ∧ SurvivesTo (small witness) 128 := by decide +kernel
#print axioms all_dead
#print axioms edge
end FirstTen
