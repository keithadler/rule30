import TileLift
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Spatial.Tiles
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def expected (k : Nat) := word (k%84) (k/84+31)

theorem periodic (k : Nat) : expected (k+2688)=expected k := by
  unfold expected word phase
  rw [show (k+2688)%84=k%84 by omega,show ((k+2688)/84+31)%32=(k/84+31)%32 by omega]

def shortRow (k : Nat) := cycleAt k 1

theorem short {k : Nat} (lo : 6≤k) (lt : k<84) (six : k%6=0) :
    shortRow k%2^(k+10)=signature (k-6) := by
  rw [show k+10=k-6+16 by omega,signature_iff]
  have a : ∀ i, i<k → readBit (shortRow k) i=clock i := by
    apply (agrees _ _).mp
    intro i hi
    have h := congrArg (fun x : Nat => x.testBit i) (low lt 1)
    simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at h
    rw [Nat.mod_eq_of_lt (show i<84 by omega)]
    exact h
  refine ⟨fun i h => a i (by omega),?_⟩
  have c : (List.range 13).all (fun j => decide
    (trace (iter F (6*(j+1)-6) (shortRow (6*(j+1)))) 16=block10++block6))=true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp c (k/6-1) (List.mem_range.mpr (by omega)))
  rwa [show 6*(k/6-1+1)=k by omega] at h

theorem compact (Y : Nat) :
    passes Y ↔ 6≤departure Y ∧ departure Y%6=0 ∧
      (Y >>> departure Y)%1024=expected (departure Y) := by
  by_cases good : 6≤departure Y ∧ departure Y%6=0
  · rw [and_iff_right good.1,and_iff_right good.2]
    by_cases lt : departure Y<84
    · have a := short good.1 lt good.2
      have e : Y%2^(departure Y)=shortRow (departure Y)%2^(departure Y) := by
        rw [shortRow,low lt]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
        by_cases h : i<departure Y
        · rw [(scan_spec Y _).2.1 i h,Nat.mod_eq_of_lt (show i<84 by omega)]
        simp [h]
      unfold passes expected word phase
      simp only [good.1,good.2,← a,parts,e,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,true_and]
      rfl
    have a := test (Y:=Y) (m:=departure Y/84-1) (r:=departure Y%84) (by omega) (by omega) (by omega)
    rw [a,expected,word,word,phase,phase,show (departure Y/84-1)%32=(departure Y/84+31)%32 by omega]
  exact iff_of_false (fun h => good ⟨h.1,h.2.1⟩) (fun h => good ⟨h.1,h.2.1⟩)

theorem compact_mass_iff : MassDiverges ↔ ∀ Y, readBit Y 0=false → ∃ n,
    let X := Spatial.orbit Y n
    let k := departure X
    ¬(6≤k ∧ k%6=0 ∧ (X >>> k)%1024=expected (k%2688)) := by
  have same (k : Nat) : expected (k%2688)=expected k := by
    unfold expected word phase
    rw [show (k%2688)%84=k%84 by omega,show (k%2688/84+31)%32=(k/84+31)%32 by omega]
  simp only [orbit_mass_iff,compact,same]
#print axioms compact_mass_iff
end CountLift.Header.Spatial.Tiles
