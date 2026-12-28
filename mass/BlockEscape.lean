import GrowingCover
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins ResetCount Frame80 MassFrontier
namespace Endpoint
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 4096

def after158 := deepTips.map (iterR 158)
theorem fingerprint : after158.all (fun x => after158.all fun y =>
    decide (x < 2^1935 ∧ y%2^18≠0) &&
    (List.range 1934).all (fun i => (x >>> (i+1))%2^18 != y%2^18)) = true := by
  decide +kernel

theorem shifted {q b Y : Nat} (wide : 293≤q) (k : Locked q b Y) :
    iter F 158 Y >>> (q+23) ∈ after158 := by
  rw [show q+23=q-135+158 by omega,iter_F_shiftRight]
  exact List.mem_map.mpr ⟨_,k.2,rfl⟩

theorem distinct {q r b c Y Z L : Nat} (wide : 293≤q) (lt : q<r)
    (a : Locked q b Y) (d : Locked r c Z) (len : r+41≤L)
    {f : Nat → Bool} (u : Matches Y 158 L f) (v : Matches Z 158 L f) : False := by
  have l := shifted wide a
  have h := shifted (by omega) d
  have e := List.all_eq_true.mp (List.all_eq_true.mp fingerprint _ l) _ h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  have tr : trace (iter F 158 Y) L=trace (iter F 158 Z) L := by
    apply List.ext_getElem
    · rw [trace_length,trace_length]
    intro i hi _
    rw [trace_length] at hi
    rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi]
    exact (u i hi).trans (v i hi).symm
  have eq := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp tr
  have bits : ((iter F 158 Y >>> (q+23)) >>> (r-q))%2^18 =
      (iter F 158 Z >>> (r+23))%2^18 := by
    rw [← Nat.shiftRight_add,show q+23+(r-q)=r+23 by omega]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    by_cases hi : i<18
    · have m := congrArg (fun x => x.testBit (r+23+i)) eq
      simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : r+23+i<L),Bool.true_and] at m
      rw [m]
    simp [hi]
  by_cases small : r-q≤1934
  · have m := List.all_eq_true.mp e.2 (r-q-1) (List.mem_range.mpr (by omega))
    rw [show r-q-1+1=r-q by omega,bits] at m
    simp at m
  have zero : (iter F 158 Y >>> (q+23)) >>> (r-q)=0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le e.1.1 (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [zero,Nat.zero_mod] at bits
  exact e.1.2 bits.symm
#print axioms distinct
end Endpoint

namespace Endpoint

/-- N predictions can hit at most N of the N+1 disjoint blocks.
L counts observations AFTER the second 158-tick word. -/
theorem clear_block {M : Nat} (lo : 293≤M) (N W : Nat)
    (forecast : Nat → Nat → Bool) :
    ∃ Q, M≤Q ∧ Q≤M+W*N ∧ ∀ q, Q≤q → q<Q+W → ∀ b Y, Locked q b Y →
      ∀ z, z<N → ¬Matches Y 158 (M+W*(N+1)+40) (forecast z) := by
  apply Classical.byContradiction
  intro no
  have hit : ∀ i, ∃ z, i≤N → z<N ∧ ∃ q, M+W*i≤q ∧ q<M+W*i+W ∧
      ∃ b Y, Locked q b Y ∧ Matches Y 158 (M+W*(N+1)+40) (forecast z) := by
    intro i
    by_cases h : i≤N
    · apply Classical.byContradiction
      intro miss
      exact no ⟨M+W*i,by omega,Nat.add_le_add_left (Nat.mul_le_mul_left W h) M,
        fun q l r b Y k z hz e => miss ⟨z,fun _ => ⟨hz,q,l,r,b,Y,k,e⟩⟩⟩
    exact ⟨0,fun a => False.elim (h a)⟩
  let f := fun i => Classical.choose (hit i)
  have spec := fun i => Classical.choose_spec (hit i)
  obtain ⟨i,j,l,h,e⟩ := MixedClock.collide N f (fun i a => (spec i a).1)
  obtain ⟨q,ql,qr,b,Y,k,x⟩ := (spec i (by omega)).2
  obtain ⟨r,rl,rr,c,Z,u,y⟩ := (spec j h).2
  unfold f at e
  rw [e] at x
  have step := Nat.mul_le_mul_left W (show i+1≤j by omega)
  have last := Nat.mul_le_mul_left W h
  rw [Nat.mul_succ] at step
  exact distinct (by omega) (by omega) k u (by rw [Nat.mul_succ];omega) x y

/-- The restricted test still quantifies over both leading patterns,
both histories, and every seed. The catalogue is fixed before q is chosen. -/
def MissingOn (q b H N L : Nat) (forecast : Nat → Nat → Bool) (w v : Word) :=
  ∀ Y, Locked q b Y → trace Y 158=v →
    (∃ z, z<N ∧ Matches Y 158 L (forecast z)) →
    ∀ h∈reps, ∀ x, Row (q+1641) h 158 Y H x → trace x 158≠w

theorem all_residues (M N : Nat) (forecast : Nat → Nat → Bool) :
    ∃ Q, M≤Q ∧ 293≤Q ∧ Q≤max M 293+16*N ∧
      ∀ p, p<16 → ∃ q, Q≤q ∧ q<Q+16 ∧ q%16=p ∧
      ∀ b H w v, MissingOn q b H N (max M 293+16*(N+1)+40) forecast w v := by
  obtain ⟨Q,l,r,miss⟩ := clear_block (show 293≤max M 293 by omega) N 16 forecast
  refine ⟨Q,by omega,by omega,r,?_⟩
  intro p hp
  let q := Q+(p+16-Q%16)%16
  refine ⟨q,by unfold q;omega,by unfold q;omega,by unfold q;omega,?_⟩
  rintro b H w v Y k _ ⟨z,hz,e⟩
  exact False.elim (miss q (by unfold q;omega) (by unfold q;omega) b Y k z hz e)

#print axioms clear_block
#print axioms all_residues
end Endpoint
