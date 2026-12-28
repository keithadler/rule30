import PairedDeadline
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 Endpoint SecondTen
namespace Paired
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096

def sample (a : Bool) := if a then witnesstrue else witnessfalse

theorem align (m : Nat) :
    rep (tile84 true) (m+5) witnesstrue >>> 6=rep (tile84 false) (m+5) witnessfalse := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    let x := rep (tile84 true) (m+5) witnesstrue
    have l : x%2^6=tile84 true%2^6 := by
      unfold x
      rw [rep,clip 84 _ _ 0 6 (by decide),join,Nat.mul_zero,Nat.add_zero]
    have e := Repeat84.split x 6
    rw [l] at e
    rw [show m+1+5=m+5+1 by omega,rep]
    conv => rhs; rw [rep,← ih]
    change join 84 (tile84 true) x >>> 6=join 84 (tile84 false) (x >>> 6)
    conv => lhs; rw [e,compose]
    rw [show 84+6=6+84 by decide]
    rw [show join 84 (tile84 true) (tile84 true%2^6)=
        join 6 (tile84 true%2^6) (tile84 false) by decide,← compose,
        Repeat84.drop _ _ _ (by decide : tile84 true%2^6<2^6)]

theorem merge (m : Nat) :
    iter F 177 (family false m witnessfalse)=iter F 177 (family true m witnesstrue) := by
  have top : family false m witnessfalse >>> 2428=family true m witnesstrue >>> 2428 := by
    unfold family
    rw [show stem false=2428 by decide,show stem true=2422 by decide]
    rw [Repeat84.drop _ _ _ (by decide : lead false<2^2428)]
    rw [show 2428=2422+6 by decide,Nat.shiftRight_add,Repeat84.drop _ _ _
      (by decide : lead true<2^2422),align]
  have low (a : Bool) :
      iter F 177 (family a m (sample a))%2^(2428+177)=iter F 177 (family a 0 0)%2^(2428+177) := by
    apply localF
    have z := rep_congr (tile84 a) (rep (tile84 a) m (sample a)) 0 5 0 (by simp [Nat.mod_one])
    have g := join_congr (lead a) _ _ (stem a) _ z
    have dvd := Nat.pow_dvd_pow 2 (show 2428+177+177≤stem a+(84*5+0) by cases a <;> decide)
    unfold family
    rw [FirstTen.repAdd (tile84 a) m 5,← Nat.mod_mod_of_dvd _ dvd,g,Nat.mod_mod_of_dvd _ dvd]
  have lo : iter F 177 (family false m witnessfalse)%2^(2428+177)=
      iter F 177 (family true m witnesstrue)%2^(2428+177) :=
    (low false).trans (Eq.trans (by decide +kernel) (low true).symm)
  rw [Repeat84.split (iter F 177 (family false m witnessfalse)) (2428+177),
      Repeat84.split (iter F 177 (family true m witnesstrue)) (2428+177),
      lo,iter_F_shiftRight,iter_F_shiftRight,top]

def exampleRow (m : Nat) (a : Bool) := family a (copies m) (sample a)

theorem sharp (m : Nat) (a : Bool) :
    let y := exampleRow m a
    y >>> (offset m+352)=deepTips[0]! ∧ trace y (ticks a)=pairWord a ∧
      follow a y (cut a m) ∧ SurvivesTo y (offset m+363) ∧ ¬SurvivesTo y (offset m+364) := by
  intro y
  have top : y >>> (offset m+352)=deepTips[0]! := by
    have g (x n : Nat) : rep (tile84 a) n x >>> (84*n)=x := by
      induction n with
      | zero => simp [rep]
      | succ n ih =>
        rw [show 84*(n+1)=84+84*n by omega,Nat.shiftRight_add,rep,
          Repeat84.drop _ _ _ (bounds a).2.2.2.2.2,ih]
    have eq : offset m+352=cut a m+(ticks a-152) := by
      rw [cut_eq];cases a <;> simp [ticks] <;> omega
    unfold y exampleRow family
    rw [eq,cut,boundary,Nat.shiftRight_add,Nat.shiftRight_add,
      Repeat84.drop _ _ _ (bounds a).2.2.2.2.1,g]
    cases a <;> decide +kernel
  have tr : trace y (ticks a)=pairWord a := initial _ _ _
  have p : follow a y (cut a m) := clock_run _ _ _
  have tip : y >>> (offset m+352)∈deepTips := by rw [top];exact List.mem_cons.mpr (.inl rfl)
  refine ⟨top,tr,p,?_,deadline (m:=m) (by omega) (by omega) tip tr p⟩
  have h : 176≤ticks a ∧ ticks a≤182 := by cases a <;> decide
  rw [show offset m+363=offset m+(ticks a+(363-ticks a)) by omega]
  apply (shrink a m (sample a) (by omega) (by omega)).mpr
  cases a
  · exact edgefalse.2
  · exact edgetrue.2
#print axioms sharp
#print axioms merge
end Paired
