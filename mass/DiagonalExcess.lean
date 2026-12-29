import DiagonalLedger
import GapPairs
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock
namespace DiagonalLedger
set_option maxHeartbeats 1400000

theorem separated {Y H i j : Nat} (live : SurvivesTo Y H) (room : i+11≤H)
    (lt : i<j) (near : j≤i+5) (z : readBit Y i=false) : readBit Y j=true := by
  have h := gap_spec (survivesTo_mono room live) z (j-i) (by unfold gap;split <;> omega)
  rw [Nat.add_sub_of_le (by omega),decide_eq_true (by unfold gap;split <;> omega)] at h
  exact h

theorem dense {Y H a n : Nat} (live : SurvivesTo Y H) (room : a+n+11≤H) :
    6*ones Y a n+5≥5*n := by
  have gen : ∀ k m, m+k=n → ∀ r, r≤5 → (∀ i, i<r → readBit Y (a+m+1+i)=true) →
      6*ones Y a m+r≥5*m → 6*ones Y a n+5≥5*n := by
    intro k
    induction k with
    | zero => intro m e r l p h; rw [Nat.add_zero] at e;subst m;omega
    | succ k prev =>
      intro m lt
      have ih := prev (m+1) (by omega)
      intro r cap p h
      have e : ones Y a (m+1)=ones Y a m+b (readBit Y (a+m+1)) := rfl
      cases f : readBit Y (a+m+1) with
      | false =>
        have z : r=0 := by
          apply Classical.byContradiction;intro nz
          have := p 0 (by omega)
          rw [Nat.add_zero,f] at this
          contradiction
        refine ih 5 (by decide) (fun i hi => separated live (by omega) (by omega) (by omega) f) ?_
        rw [e,f];simp [b];omega
      | true =>
        refine ih (r-1) (by omega) ?_ ?_
        · intro i l
          rw [show a+(m+1)+1+i=a+m+1+(i+1) by omega]
          exact p _ (by omega)
        rw [e,f];simp [b];omega
  exact gen n 0 (by omega) 0 (by decide) (by intros;omega) (by omega)

def width (Y a n : Nat) := (Y.log2+a+n+6)/2

theorem smallEnd {Y a n : Nat} (nz : Y≠0) (late : Y.log2+1<a) :
    ∃ i, n≤i ∧ i≤n+2 ∧ 5*mass Y (a+i) (width Y a n)≤3*width Y a n+1 := by
  have e := (full (m:=a+n+1) (w:=width Y a n) nz (by omega) (by unfold width;omega)).2
  rw [Nat.add_sub_cancel,show a+n+1=a+(n+1) by omega, show a+(n+1)+1=a+(n+2) by omega] at e
  by_cases p : 5*mass Y (a+n) (width Y a n)≤3*width Y a n+1
  · exact ⟨n,by omega,by omega,p⟩
  by_cases q : 5*mass Y (a+(n+1)) (width Y a n)≤3*width Y a n+1
  · exact ⟨n+1,by omega,by omega,q⟩
  exact ⟨n+2,by omega,by omega,by omega⟩

def threshold (Y a n i : Nat) :=
  let w := width Y a n
  60*bonds Y a i w+7*n+60*mass Y a w ≤
    30*newCells Y a i w+18*(Y.log2+a)+145

theorem forced {Y a n : Nat} (nz : Y≠0) (late : Y.log2+1<a)
    (live : SurvivesTo Y (a+n+13)) :
    ∃ i, n≤i ∧ i≤n+2 ∧ threshold Y a n i := by
  obtain ⟨i,l,u,s⟩ := smallEnd (n:=n) nz late
  have d := dense (a:=a) (n:=i) live (by omega)
  have p := balance (n:=i) (w:=width Y a n) nz late (by unfold width;omega)
  have w : 2*width Y a n≤Y.log2+a+n+6 := by unfold width;omega
  refine ⟨i,l,u,?_⟩
  unfold threshold
  dsimp
  omega
#print axioms forced
end DiagonalLedger
