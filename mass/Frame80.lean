import Outer100
import Odd80
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Adjacent MassFrontier HeadBand FiniteTransfer
namespace Frame80
def headAt (y k : Nat) := iter F (k-y.log2) y >>> (k-99)
def Target (k h : Nat) := ∃ d Z, 90 ≤ d ∧ d ≤ 98 ∧ ∀ v ∈ Odd80.codes,
    ∃ x, SwitchParent x k k ∧ x % 2^80 = v ∧ iter F d (x+2^k) = Z ∧
    (x+2^k) >>> (k-99) = h ∧ Immortal (x+2^k)

theorem realize {y k : Nat} (s : Immortal y) (big : y.log2+5173≤k)
    (par : k%2=y.log2%2) (bit : readBit y (2*k-y.log2-6) = true) :
    Target k (headAt y k) := by
  let r := (k+90-y.log2)/2
  obtain ⟨i,hi,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1 (by decide) (s _)
  let t := 2*(r+i)
  let d := 90+2*i
  have e : y.log2+t=k+d := by unfold t r d; omega
  have b : 90≤d ∧ d≤98 ∧ d%2=0 := by unfold d; omega
  have live : Immortal (iter F t y) :=
    fun H => (survivesTo_shift_at_even_zero y (r+i) H (s _) z).1
  obtain ⟨tail,ht,lt,first⟩ := Odd80.tail b.1 b.2.1 b.2.2
  refine ⟨d,iter F t y,b.1,b.2.1,?_⟩
  intro v mem
  obtain ⟨w,hw,lw,code⟩ := Odd80.init mem
  have app : past (w++tail) = past w ++ tail := by simp [past,List.append_assoc]
  have len : (past (w++tail)).length=d := by rw [app,List.length_append,lw,lt]
  obtain ⟨u,tr,meet,head⟩ := History.prescribe (nonzero s) (by omega) e (by omega) _ len
  have te := trace_take u 80 d (by omega)
  rw [tr,app,List.take_append,lw,List.take_of_length_le (by omega : (past w).length ≤ 80),
    show 80-74=6 by decide,first,← code] at te
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp te.symm
  rw [Nat.mod_eq_of_lt (Odd80.codeFacts.2.2 v mem).1] at low
  have low16 : u % 65536 = 33110 := by
    have p := trace_take u 16 d (by omega)
    rw [tr] at p
    have same : trace u 16 = trace 33110 16 := by rw [← p]; rfl
    exact (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp same
  have agree (l : Nat) (h : k-99≤l) :
      u.testBit l = (iter F (k-y.log2) y).testBit l := by
    have a := congrArg (fun n : Nat => n.testBit (l-(k-99))) head
    simp only [Nat.testBit_shiftRight,Nat.add_sub_of_le h] at a
    exact a
  have top := Top_iter (top_log2 (nonzero s)) (k-y.log2)
  rw [show y.log2+(k-y.log2)=k by omega] at top
  have cand : Candidate u k := by
    refine ⟨⟨(agree k (by omega)).trans top.1,fun l h =>
      (agree l (by omega)).trans (top.2 l h)⟩,?_,?_,low16,
      MassFrontier.extend (Odd80.combine hw ht) tr (meet.symm ▸ live)⟩
    · have q := second (nonzero s) (k-y.log2-1)
      rw [show k-y.log2-1+1=k-y.log2 by omega,show y.log2+(k-y.log2-1)=k-1 by omega] at q
      exact (agree _ (by omega)).trans q
    · have q := third (nonzero s) (k-y.log2-2)
      rw [show k-y.log2-2+2=k-y.log2 by omega,show y.log2+(k-y.log2-2)=k-2 by omega] at q
      exact (agree _ (by omega)).trans q
  have mark : readBit u (k-6) = true := by
    unfold readBit
    rw [show k-6=d+(k-6-d) by omega,iter_F_add,meet,← iter_F_add,
      show t+(k-6-d)=2*k-y.log2-6 by omega]
    exact bit
  obtain ⟨x,p,life,rfl⟩ := parent_of_bit (by omega) cand mark
  refine ⟨x,p,?_,meet,head,life⟩
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 80≤k)),
    (add_two_pow_mod_and_bits p.2.1).2.1] at low
  exact low
#print axioms realize
end Frame80
