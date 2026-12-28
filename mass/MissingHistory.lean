import FullBarrier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 FiniteRun FiniteTransfer
namespace ResetCount

def Missing (i h H : Nat) := ∀ d Y : Nat, 150≤d → d≤158 → d%2=0 → Y.testBit 0=false →
  ∃ w∈words d, ∀ x, Row i h d Y H x → trace x d≠w

theorem excludes {i h H : Nat} (time : 11≤H) (test : Missing i h H) :
    ¬Families i h H := by
  rintro ⟨d,Y,l,r,e,z,p⟩
  obtain ⟨w,m,absent⟩ := test d Y l r e z
  have f : Full i h d Y H := (p 0 (by decide)).1
  have law : ∀ x, Row i h d Y H x → SurvivesTo x (d+11) ∧ iter F d x=Y :=
    fun _ a => ⟨survivesTo_mono (by omega) a.2.2.2,a.2.2.1⟩
  obtain ⟨x,px,eq⟩ := (exact_iff law z).mp f w m
  exact absent x px eq

theorem break_chain {k j q h N i H : Nat} (wide : 99≤k) (head : h∈reps)
    (late : k+7912≤i) (phase : i%8=k%8) (time : 11≤H) (test : Missing i h H) :
    ¬Common k j q h N (i-k+158+H) := by
  rintro ⟨_,pairs⟩
  obtain ⟨x,_,⟨nz,sz,top,_,s⟩,_⟩ := pairs 0 (by omega) code (by decide +kernel)
  exact excludes time test (finite wide nz sz top head late phase (by omega) s)

theorem delay {i h H : Nat} (head : h∈reps) (wide : 1799≤i)
    (time : 11≤H) (test : Missing i h H) : i<H+1641 :=
  Nat.lt_of_not_ge (fun room => excludes time test (construct head wide time room))

theorem missing_iff : MassDiverges ↔ ∀ h∈reps, ∀ p, p<8 → ∀ M,
    ∃ i H, M≤i ∧ i%8=p ∧ 11≤H ∧ Missing i h H := by
  constructor
  · intro md h _ p hp M
    let i := 8*M+p
    obtain ⟨H,ok⟩ := stabilize (2^(i+1))
    refine ⟨i,H+11,by unfold i; omega,by unfold i; omega,by omega,?_⟩
    intro d Y l r e z
    have pos : 0<(words d).length := Nat.lt_of_lt_of_le (by decide : 0<154603) (minimum l r e).1
    refine ⟨_,List.get_mem _ ⟨0,pos⟩,?_⟩
    rintro x ⟨k,_,_,s⟩ _
    have live := ok x (by rw [← k]; exact Nat.lt_log2_self) (survivesTo_mono (by omega) s)
    obtain ⟨T,bad⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    exact bad (live T)
  intro test
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,h,y,wide,head,res,_,live⟩ := frontier265.mp bad
  obtain ⟨i,H,late,phase,time,no⟩ := test h head (k%8) (by omega) (k+8062)
  exact excludes time no (force (by omega) res.1 live head late phase (by omega))
#print axioms break_chain
#print axioms delay
#print axioms missing_iff
end ResetCount
