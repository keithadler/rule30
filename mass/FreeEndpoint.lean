import ThirdBand
import SecondTen
open Ruliology.CellularAutomata
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Rule30LateTwins HeadBand

namespace History

theorem flexible (cert : List (Nat × Nat)) (x q bound : Nat)
    (good : ok (x >>> q) bound cert = true) (w : List Bool) (len : w.length = cert.length)
    (Z : Nat) (top : Agree Z (iter F w.length x) (q+w.length)) :
    ∃ z, trace z w.length = w ∧ iter F w.length z = Z ∧
      Agree z x (q+bound) := by
  induction cert generalizing x q bound w with
  | nil =>
    have e : w = [] := List.length_eq_zero_iff.mp len
    subst w
    exact ⟨Z,rfl,rfl,fun j h => top j (by simp;omega)⟩
  | cons p rest ih =>
    obtain ⟨i,k⟩ := p
    cases w with
    | nil => simp at len
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
        List.mem_range,beq_iff_eq] at good
      rw [← F_shiftRight] at good
      obtain ⟨⟨⟨lim,kind⟩,bits⟩,next⟩ := good
      rw [List.length_cons,iter_succ',show q+(w.length+1)=q+1+w.length by omega] at top
      obtain ⟨y,ty,fy,a⟩ := ih (F x) (q+1) i next w len top
      have f : Fac (F x) (q+1+i) k := by
        refine ⟨kind,fun j hj => ?_⟩
        have e := bits j hj
        rw [Nat.testBit_shiftRight] at e
        rw [show q+1+i+j = q+1+(i+j) by omega]
        exact e
      obtain ⟨z,bz,ez,az⟩ := pull a f b
      refine ⟨z,?_,?_,fun j hj => az _ (by omega)⟩
      · rw [List.length_cons,trace,bz,ez,ty]
      · rw [List.length_cons,iter_succ',ez,fy]
end History

open MassFrontier Endpoint
namespace FreeEndpoint
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

/-- An endpoint needs only the displayed band. Its remaining low bits are unrestricted. -/
theorem any_word {r c Z : Nat} (mem : c∈ThirdBand.band)
    (head : Z >>> (r+232)=iterR 232 c)
    (w : List Bool) (len : w.length=232) :
    ∃ y, trace y 232=w ∧ iter F 232 y=Z ∧ y >>> (r+2525)=c >>> 2525 := by
  let x := c <<< r
  have high : x >>> r=c := by simp [x]
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp ThirdBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  have agree : History.Agree Z (iter F w.length x) (r+w.length) := by
    rw [len]
    have eq : Z >>> (r+232)=iter F 232 x >>> (r+232) := by
      rw [iter_F_shiftRight,high,head]
    intro i h
    have e := congrArg (fun u : Nat => u.testBit (i-(r+232))) eq
    simp only [Nat.testBit_shiftRight,Nat.add_sub_of_le h] at e
    exact e
  rw [← high] at law
  obtain ⟨y,t,e,a⟩ := History.flexible p x r 2525 law.2 w (len.trans law.1.symm) Z agree
  rw [len] at t e
  refine ⟨y,t,e,?_⟩
  rw [← high,← Nat.shiftRight_add]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  exact a _ (by omega)
#print axioms any_word
end FreeEndpoint
