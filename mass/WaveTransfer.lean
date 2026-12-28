import WaveReturn
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Repeat84 MassFrontier
namespace WaveReturn
set_option maxHeartbeats 3000000

theorem strip (m x H : Nat) : SurvivesTo (rep wave (m+1) x) (84*m+(84+H)) ↔
    SurvivesTo (rep wave 1 (iter next m x)) (84+H) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [show 84*(m+1)+(84+H)=84+(84*m+(84+H)) by omega,step_ok _ _ _ (by omega),ih]
    rw [show iter next (m+1) x=iter next m (next x) by
      rw [Nat.add_comm,add]; rfl]

theorem transfer (m x H : Nat) :
    SurvivesTo (rep wave (2^H*m+1) x) (84*(2^H*m)+(84+H)) ↔
    SurvivesTo (rep wave 1 x) (84+H) := by
  rw [strip]
  have e := rep_congr wave _ _ 1 H (returns H m x)
  change rep wave 1 _ % 2^(84+H)=rep wave 1 x % 2^(84+H) at e
  rw [← survivesTo_mod_pow2,e,survivesTo_mod_pow2]

theorem high (n x q : Nat) : rep wave n x >>> (84*n+q)=x >>> q := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show 84*(n+1)+q=84+(84*n+q) by omega,Nat.shiftRight_add,rep,
      drop _ _ _ (by decide : wave<2^84),ih]

theorem identify {n y : Nat} (pos : 0<n)
    (same : ∀ t, t<84*n → readBit y t=clock t) :
    y=rep wave n (y >>> (84*n)) := by
  let z := rep wave n (y >>> (84*n))
  have low : y%2^(84*n)=z%2^(84*n) := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    apply List.ext_getElem
    · rw [trace_length,trace_length]
    intro i l _
    rw [trace_length] at l
    rw [trace_getElem _ _ _ l,trace_getElem _ _ _ l]
    cases n with
    | zero => omega
    | succ n => exact (same i l).trans (wave_read n _ i l).symm
  have hi : z >>> (84*n)=y >>> (84*n) := by
    simpa using high n (y >>> (84*n)) 0
  change y=z
  exact (Repeat84.split y (84*n)).trans (by rw [low,← hi];exact (Repeat84.split z (84*n)).symm)

/-- The positions above the prescribed run can be arbitrary. -/
theorem drop_run {m y H : Nat} (same : ∀ t, t<84*(2^H*m+1) → readBit y t=clock t) :
    SurvivesTo y (84*(2^H*m)+(84+H)) ↔
    SurvivesTo (y >>> (84*(2^H*m))) (84+H) := by
  let x := y >>> (84*(2^H*m+1))
  have e : y=rep wave (2^H*m+1) x := identify (by omega) same
  have crop (a z : Nat) : rep wave (a+1) z >>> (84*a)=rep wave 1 z := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show 84*(a+1)=84+84*a by omega,Nat.shiftRight_add,rep,
        drop _ _ _ (by decide : wave<2^84),ih]
  rw [e,crop,transfer]
#print axioms transfer
#print axioms drop_run
end WaveReturn
