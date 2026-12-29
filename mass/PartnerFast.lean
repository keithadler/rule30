import ResetPartner
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace DiagonalLedger

def miss (x : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    ((!readBit x 4) && (readBit x 0 == readBit x 8)) || miss (F x) n

theorem miss_iff (x n : Nat) :
    miss x n=true ↔ ∃ t, t<n ∧ readBit x (t+4)=false ∧ readBit x t=readBit x (t+8) := by
  induction n generalizing x with
  | zero => simp [miss]
  | succ n ih =>
    rw [miss,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,ih]
    have f (t : Nat) : readBit (F x) t=readBit x (1+t) := by
      unfold readBit
      rw [iter_F_add];rfl
    simp only [f,←Nat.add_assoc]
    constructor
    · rintro (⟨a,b⟩|⟨t,l,a,b⟩)
      · exact ⟨0,by omega,a,b⟩
      exact ⟨1+t,by omega,a,b⟩
    rintro ⟨_|t,l,a,b⟩
    · exact .inl ⟨a,b⟩
    exact .inr ⟨t,by omega,by rwa [Nat.add_comm 1 t],by rwa [Nat.add_comm 1 t]⟩

theorem fastReject {x n : Nat} (h : miss x n=true) : ¬Partner x := by
  obtain ⟨t,l,a,b⟩ := (miss_iff x n).mp h
  intro p
  have r := p t a
  rw [b] at r
  simp at r

def slab (i : Nat) := (List.range 1024).all fun j => miss (256*(1024*i+j)+129) 43
#print axioms fastReject
end DiagonalLedger
