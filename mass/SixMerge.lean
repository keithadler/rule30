import SixRows
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint WaveReturn Repeat84
open FiniteTransfer
namespace SixMerge
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

def Six (q b U : Nat) := ∀ a i, ∃ y,
    Locked (q+135) b y ∧ trace y 208=word a i ∧ iter F 208 y=U

theorem legal (a i) : Blocks (word a i) ∧ (word a i).length=208 := by
  refine ⟨Odd80.combine (Paired.valid a).1 (JointThird.legal i).1,?_⟩
  rw [word,List.length_append,(Paired.valid a).2,(JointThird.legal i).2]

theorem of_joint {q b U : Nat} (j : JointThird.Joint q b U) : Six q b U := by
  intro a i
  obtain ⟨z,f,t,e⟩ := j i
  obtain ⟨y,h,tr,m⟩ := f _ (Paired.valid a).1 (Paired.valid a).2
  refine ⟨y,h,?_,?_⟩
  · rw [show 208=182+26 by decide,trace_add,tr,m,t]; rfl
  rw [show 208=182+26 by decide,iter_F_add,m,e]

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ q H, M≤q ∧ q%16=p ∧ ∀ U, SurvivesTo U H → ¬Six q b U := by
  constructor
  · intro md b _ p hp M
    let q := 16*M+p
    obtain ⟨H,ok⟩ := stabilize ((b+1)*2^(q+135))
    refine ⟨q,H+1,by unfold q;omega,by unfold q;omega,?_⟩
    intro U s six
    obtain ⟨y,band,tr,eq⟩ := six false 0
    have top := band.1
    rw [Nat.shiftRight_eq_div_pow] at top
    have small : y<(b+1)*2^(q+135) :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md y
    apply dead
    apply ok y small _ T
    apply survivesTo_mono (show H≤208+(H+1) by omega)
    unfold SurvivesTo
    rw [trace_add,tr,eq]
    exact (OddDescent.glue _ (legal false 0).1 _ s (by simp [trace])).1
  intro h
  apply JointThird.mass_iff.mpr
  intro b tip p hp M
  obtain ⟨q,H,l,r,test⟩ := h b tip p hp M
  exact ⟨q,H,l,r,fun U s j => test U s (of_joint j)⟩

theorem splice {q b x : Nat} (wide : 3142≤q) (lock : Locked (q+135) b x)
    (low : x%2^3142=row false 0) : Six q b (iter F 208 x) := by
  intro a i
  let y := join 3142 (row a i) (x >>> 3142)
  obtain ⟨lt,t,high,meet⟩ := check a i
  have e : y%2^3142=row a i%2^3142 := crop _ _ _
  have same (k : Nat) (h : 2726≤k) : y >>> k=x >>> k := by
    have s : y >>> 2726=x >>> 2726 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
      by_cases l : 2726+j<3142
      · have v := congrArg (fun z : Nat => z.testBit (2726+j)) e
        have u := congrArg (fun z : Nat => z.testBit (2726+j)) low
        simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at v u
        rw [v,u,← Nat.testBit_shiftRight,high,Nat.testBit_shiftRight]
      have g : y >>> 3142=x >>> 3142 := Repeat84.drop _ _ _ lt
      have z := congrArg (fun n : Nat => n.testBit (2726+j-3142)) g
      simp only [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega : 3142≤2726+j)] at z
      exact z
    rw [show k=2726+(k-2726) by omega,Nat.shiftRight_add,Nat.shiftRight_add,s]
  refine ⟨y,⟨(same _ (by omega)).trans lock.1,?_⟩,?_,?_⟩
  · rw [same _ (by omega)]; exact lock.2
  · apply Eq.trans _ t
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
    have dvd := Nat.pow_dvd_pow 2 (by decide : 208≤3142)
    rw [← Nat.mod_mod_of_dvd _ dvd,e,Nat.mod_mod_of_dvd _ dvd]
  have u : x%2^3142=row false 0%2^3142 := by rw [low,Nat.mod_eq_of_lt (check false 0).1]
  have v := localF (n:=2726+208) (t:=208) e
  have w := localF (n:=2726+208) (t:=208) u
  rw [Repeat84.split (iter F 208 y) (2726+208),Repeat84.split (iter F 208 x) (2726+208),
    iter_F_shiftRight,iter_F_shiftRight,same _ (by omega),v,w,meet]
#print axioms mass_iff
#print axioms splice
end SixMerge
