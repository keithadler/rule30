import JointPair
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier ResetCount Adjacent Frame80
namespace Endpoint

/-- Once the second word and endpoint are fixed, the first word cannot
be used as an additional filter. -/
theorem first_free {q b H : Nat} (wide : 293≤q) (tip : b∈tips) (time : 11≤H)
    {w v : Word} (mw : w∈words 158) (mv : v∈words 158) :
    MissingPair q b H w v ↔ ∀ Y, Locked q b Y → trace Y 158=v → ¬SurvivesTo Y H := by
  constructor
  · intro miss Y k tr s
    obtain ⟨h,hp,l⟩ := lift (by omega) tip k.1
    obtain ⟨x,r,e⟩ := realized (by omega) hp l (by omega) s w (sound mw).1 (sound mw).2
    exact miss Y k tr h hp x r e
  rintro dead Y k tr h _ x ⟨_,_,m,s⟩ _
  have z : Y.testBit 0=false := by
    obtain ⟨a,e⟩ := sound mv
    cases a with
    | empty => contradiction
    | six | ten =>
      have h := congrArg (fun l : Word => l.head?) tr
      exact Option.some.inj (show some (Y.testBit 0)=some false from h)
  have zero : (iter F (2*79) x).testBit 0=false := by change (iter F 158 x).testBit 0=false; rwa [m]
  have r : SurvivesTo (iter F 158 x) H := (survivesTo_shift_at_even_zero x 79 H s zero).1
  exact dead Y k tr (m ▸ r)

/-- On arbitrarily late windows one common collection of 120 continuations
after a chosen second word suffices for exclusion. -/
theorem tails_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ Q H, M≤Q ∧ 293≤Q ∧ Q%16=p ∧ 11≤H ∧
      ∃ v∈words 158, ∃ tail : Nat → Word, ∀ i, i≤120 → ∀ Y,
        Locked (Q+16*i) b Y → trace Y 158=v → SurvivesTo Y H →
        ∃ z, z<120 ∧ trace (iter F 158 Y) (Q+1635)=tail z := by
  constructor
  · intro md b tip p hp M
    let Q := 16*M+304+p
    obtain ⟨H,ok⟩ := FiniteTransfer.stabilize ((b+1)*2^(Q+1920))
    obtain ⟨v,hv,lv,_⟩ := fill_even (n:=158) (by decide) (by decide)
    have mem := complete hv
    rw [lv] at mem
    refine ⟨Q,H+11,by unfold Q;omega,by unfold Q;omega,by unfold Q;omega,
      by omega,v,mem,fun _ => [],?_⟩
    intro i hi Y k _ s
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
  obtain ⟨Q,H,l,wide,r,time,v,mv,tail,cover⟩ := tests b tip p hp M
  obtain ⟨i,h,miss⟩ := excludes_menu (N:=120) wide v tail
  refine ⟨Q+16*i,H,by omega,by omega,by omega,time,v,mv,v,mv,?_⟩
  apply (first_free (by omega) tip time mv mv).mpr
  intro Y k tr s
  obtain ⟨z,hz,e⟩ := cover i h Y k tr s
  exact miss b Y k tr z hz (by rw [show Q+16*120-285=Q+1635 by omega];exact e)

theorem covered_iff : MassDiverges ↔ ∀ p, p<16 → ∀ M,
    ∃ Q H, M≤Q ∧ 2000≤Q ∧ Q%16=p ∧ 182≤H ∧ ∃ menu, Covered Q 237 H menu := by
  constructor
  · intro md p hp M
    let Q := 16*M+2000+p
    obtain ⟨H,ok⟩ := FiniteTransfer.stabilize (2^(Q+3792+1642))
    refine ⟨Q,H+182,by unfold Q;omega,by unfold Q;omega,by unfold Q;omega,by omega,
      fun _ => [],?_⟩
    intro i hi b _ Z _ all
    obtain ⟨v,hv,lv,_⟩ := fill_even (n:=158) (by decide) (by decide)
    have mem := complete hv
    rw [lv] at mem
    obtain ⟨_,_,_,_,_,_,f⟩ := all v mem
    obtain ⟨x,⟨e,_,_,s⟩,_⟩ := f v mem
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    exact False.elim (dead (ok x (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))) (survivesTo_mono (by omega) s) T))
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := phase (nonzero live)
  obtain ⟨Q,H,l,wide,p,_,menu,cover⟩ := tests ((y.log2+s-1799)%16) (by omega) (y.log2+s)
  obtain ⟨i,h,miss⟩ := uncovered wide cover
  let q := Q+16*i
  let t := q+1799-y.log2
  have late : 17100≤t := by unfold t q;omega
  have sz : q+1799=y.log2+t := by unfold t q;omega
  have band : iter F t y >>> q=b := by
    have f := a t (by unfold t q;omega) (by unfold t q;omega)
    rwa [show y.log2+t-1799=q by omega] at f
  exact miss b tip _ (anchor (nonzero live) late sz band tip)
    (forced live late (by unfold t q;omega) sz band tip H)
#print axioms first_free
#print axioms tails_iff
#print axioms covered_iff
end Endpoint
