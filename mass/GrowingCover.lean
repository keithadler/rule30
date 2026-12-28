import LateTails
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
namespace Endpoint

/-- A forecast may start at its own tick. No regularity is assumed. -/
def Matches (Y t L : Nat) (f : Nat → Bool) :=
  ∀ j, j<L → readBit (iter F t Y) j=f j

theorem collision {Q N i j t a b Y Z : Nat} (wide : 293≤Q)
    (lt : i<j) (h : j≤N) (u : Locked (Q+16*i) a Y) (v : Locked (Q+16*j) b Z)
    {f : Nat → Bool} (x : Matches Y t (Q+16*N+t-121) f)
    (y : Matches Z t (Q+16*N+t-121) f) : False := by
  have left := at_tick u t
  have right := at_tick v t
  rw [show Q+16*i-135+t=Q-135+t+16*i by omega] at left
  rw [show Q+16*j-135+t=Q-135+t+16*j by omega] at right
  apply separate (all_phases N) lt h left right (L:=Q+16*N+t-121) (by omega)
  apply List.ext_getElem
  · rw [trace_length,trace_length]
  intro k hk _
  rw [trace_length] at hk
  rw [trace_getElem _ _ _ hk,trace_getElem _ _ _ hk]
  exact (x k hk).trans (y k hk).symm

theorem escape {Q : Nat} (wide : 293≤Q) (N : Nat)
    (tick : Nat → Nat) (forecast : Nat → Nat → Bool) :
    ∃ i, i≤N ∧ ∀ b Y, Locked (Q+16*i) b Y → ∀ z, z<N →
      ¬Matches Y (tick z) (Q+16*N+tick z-121) (forecast z) := by
  apply Classical.byContradiction
  intro no
  have hit : ∀ i, ∃ z, i≤N → z<N ∧ ∃ b Y, Locked (Q+16*i) b Y ∧
      Matches Y (tick z) (Q+16*N+tick z-121) (forecast z) := by
    intro i
    by_cases h : i≤N
    · apply Classical.byContradiction
      intro miss
      exact no ⟨i,h,fun b Y k z hz e => miss ⟨z,fun _ => ⟨hz,b,Y,k,e⟩⟩⟩
    exact ⟨0,fun a => False.elim (h a)⟩
  let f := fun i => Classical.choose (hit i)
  have spec := fun i => Classical.choose_spec (hit i)
  obtain ⟨i,j,l,h,e⟩ := MixedClock.collide N f (fun i a => (spec i a).1)
  obtain ⟨a,Y,k,x⟩ := (spec i (by omega)).2
  obtain ⟨b,Z,u,y⟩ := (spec j h).2
  unfold f at e
  rw [e] at x
  exact collision wide l h k u x y

/-- Every dyadic window contains an index in the chosen residue
where even a growing initial segment of the catalogue misses. -/
theorem arbitrarily_large (p M : Nat) (hp : p<16)
    (tick : Nat → Nat) (forecast : Nat → Nat → Bool) :
    ∃ q, M≤q ∧ 293≤q ∧ q%16=p ∧ q≤2*max M 293+30 ∧
      ∀ b Y, Locked q b Y → ∀ z, z<q/32 →
        ¬Matches Y (tick z) (2*q+tick z-121) (forecast z) := by
  let Q := max M 293 + (p+16-max M 293%16)%16
  have range : M≤Q ∧ 293≤Q ∧ Q%16=p ∧ Q≤max M 293+15 := by unfold Q;omega
  obtain ⟨i,h,out⟩ := escape range.2.1 (Q/16) tick forecast
  refine ⟨Q+16*i,by omega,by omega,by omega,by omega,?_⟩
  intro b Y k z hz a
  apply out b Y k z (by omega)
  exact fun j l => a j (by omega)

/-- With a common list of at most N forecasts in a window of N+1 widths,
even width-dependent choices of the two words are allowed. -/
def ForecastTest (Q N H b : Nat) (tick : Nat → Nat) (forecast : Nat → Nat → Bool) :=
  ∀ i, i≤N → ∃ v∈words 158, ∀ Y, Locked (Q+16*i) b Y → trace Y 158=v →
    SurvivesTo Y H → ∃ z, z<N ∧ Matches Y (tick z) (Q+16*N+tick z-121) (forecast z)

theorem forecast_iff (size : Nat → Nat) : MassDiverges ↔
    ∀ b∈tips, ∀ p, p<16 → ∀ M, ∃ Q H, M≤Q ∧ 293≤Q ∧ Q%16=p ∧ 11≤H ∧
      ∃ tick forecast, ForecastTest Q (size Q) H b tick forecast := by
  constructor
  · intro md b tip p hp M
    let Q := 16*M+304+p
    obtain ⟨H,ok⟩ := FiniteTransfer.stabilize ((b+1)*2^(Q+16*size Q))
    obtain ⟨v,hv,lv,_⟩ := fill_even (n:=158) (by decide) (by decide)
    have mem := complete hv
    rw [lv] at mem
    refine ⟨Q,H+11,by unfold Q;omega,by unfold Q;omega,by unfold Q;omega,
      by omega,fun _ => 0,fun _ _ => false,?_⟩
    intro i hi
    refine ⟨v,mem,?_⟩
    intro Y k _ s
    have e := k.1
    rw [Nat.shiftRight_eq_div_pow] at e
    have small : Y<(b+1)*2^(Q+16*i) :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Y
    exact False.elim (dead (ok Y (Nat.lt_of_lt_of_le small
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
      (survivesTo_mono (by omega) s) T))
  intro tests
  apply pair_iff.mpr
  intro b tip p hp M
  obtain ⟨Q,H,l,wide,r,time,tick,forecast,cover⟩ := tests b tip p hp M
  obtain ⟨i,h,out⟩ := escape wide (size Q) tick forecast
  obtain ⟨v,mv,all⟩ := cover i h
  refine ⟨Q+16*i,H,by omega,by omega,by omega,time,v,mv,v,mv,?_⟩
  apply (first_free (by omega) tip time mv mv).mpr
  intro Y k tr s
  obtain ⟨z,hz,e⟩ := all Y k tr s
  exact out b Y k z hz e
#print axioms escape
#print axioms arbitrarily_large
#print axioms forecast_iff
end Endpoint
