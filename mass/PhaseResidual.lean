import PhaseDeep
import PhaseLinks
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Adjacent MassFrontier HeadBand FiniteTransfer PhaseStep
namespace Frame80

/-- Within the two selected phases a missing link is possible only
before the 1200-bit band settles. -/
theorem match82 {k h y : Nat} (wide : 1209≤k) (phase : h∈s100)
    (row : Row (k+8) h y) (surv : SurvivesTo y 107)
    (band : iter F 82 y >>> (k+90-1199) ∈ History.s1200) :
    found k h y = true := by
  obtain ⟨u,d,lo,hi,hm,low,live,meet⟩ := retreat (j := k+8) (y := y) (D := 115)
    wide (by omega) (by omega) (by decide +kernel : code ∈ Odd80.codes)
    (by rw [show k+90-(k+8)=82 by omega]; exact band)
    (by rw [show k+max 99 115-(k+8)=107 by omega]; exact surv)
  have join : iter F 106 u = iter F 98 y := by
    rw [show 106=d+(106-d) by omega,iter_F_add,meet,← iter_F_add,
      show k+d-(k+8)+(106-d)=98 by omega]
  have eq := congrArg (fun z : Nat => z >>> (k-99+106)) join
  rw [iter_F_shiftRight,show k-99+106=k+8-99+98 by omega,
    iter_F_shiftRight,row.2.2.2.2] at eq
  have same := congrArg (iterR 6) eq
  have cycles : s100.all (fun a => decide (iterR 112 a=a ∧ iterR 104 a=a)) = true :=
    by decide +kernel
  rw [← iterR_add,← iterR_add] at same
  have hu := (of_decide_eq_true (List.all_eq_true.mp cycles _ hm)).1
  have hh := (of_decide_eq_true (List.all_eq_true.mp cycles _ phase)).2
  change iterR 112 _ = iterR 104 _ at same
  rw [hu,hh] at same
  obtain ⟨nz,size⟩ := size_of_head (by omega : 99≤k) hm
  exact (exact_search (by omega)).mpr ⟨u,⟨(Nat.log2_lt nz).mp (by omega),nz,size,low,same⟩,
    live,join⟩

def Residual (k h y : Nat) := Row k h y ∧ found (k-8) h y=false ∧
    (1217≤k → iter F 82 y >>> (k+82-1199) ∉ History.s1200)

set_option maxRecDepth 10000 in
theorem residual_of_miss {k h y : Nat} (rep : h∈reps) (row : Row k h y)
    (surv : SurvivesTo y 107) (miss : found (k-8) h y=false) :
    Residual k h y := by
  refine ⟨row,miss,?_⟩
  intro large band
  have phase : h∈s100 := of_decide_eq_true (List.all_eq_true.mp
    (by decide +kernel : reps.all (fun a => decide (a∈s100)) = true) _ rep)
  have hit := match82 (k := k-8) (y := y) (by omega) phase
    (by rw [Nat.sub_add_cancel (by omega : 8≤k)]; exact row) surv
    (by rw [show k-8+90=k+82 by omega]; exact band)
  rw [miss] at hit
  contradiction

/-- The absolute deadline T is preserved as each link drops the width
by eight and increases the required observation count by eight. -/
theorem chain {b T p : Nat} (base : ∀ k, 225≤k → k≤232 → k%2=p →
      ∀ h∈reps, ClearAt k h code 142)
    (large : 374≤T) (time : b+107≤T)
    (stop : ∀ k, 233≤k → k≤b → k%2=p → ∀ h∈reps, ∀ y,
      Residual k h y → ¬SurvivesTo y (T-k))
    (k : Nat) (lo : 225≤k) (hi : k≤b) (par : k%2=p)
    (h : Nat) (rep : h∈reps) : ClearAt k h code (T-k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y nz size head low live
    by_cases small : k≤232
    · exact base k lo small par h rep y nz size head low (survivesTo_mono (by omega) live)
    have row : Row k h y := ⟨(Nat.log2_lt nz).mp (by omega),nz,size,low,head⟩
    cases miss : found (k-8) h y with
    | false =>
      exact stop k (by omega) hi par h rep y
        (residual_of_miss rep row (survivesTo_mono (by omega) live) miss) live
    | true =>
      obtain ⟨x,⟨_,xn,xs,xl,xh⟩,ok,eq⟩ := (exact_search (by omega)).mp miss
      apply ih (k-8) (by omega) (by omega) (by omega) (by omega) x xn xs xh xl
      rw [show T-(k-8)=106+(T-k-98) by omega]
      exact inherit ok eq (survivesTo_mono (by omega) live)
#print axioms chain
#print axioms match82
end Frame80
