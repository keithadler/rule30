import FrameCut
import PhaseCounts
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier FiniteTransfer HeadBand
namespace Frame80

def Fits (k H : Nat) := ∃ z, z < 2^(k+1) ∧ z ≠ 0 ∧ z.log2=k ∧
    z % 2^80=code ∧ z >>> (k-99) ∈ s100 ∧ SurvivesTo z H

instance (k H : Nat) : Decidable (Fits k H) := by unfold Fits; infer_instance

theorem cutoff {k H : Nat} (long : 230 ≤ H) (f : Fits k H) : 211 ≤ k := by
  obtain ⟨z,_,_,_,low,hi,s⟩ := f
  exact Nat.le_of_not_gt (fun lt => bound (by omega) low hi (survivesTo_mono long s))

theorem marked {y k : Nat} (s : Immortal y) (big : y.log2+5173≤k)
    (par : k%2=y.log2%2) (bit : readBit y (2*k-y.log2-6) = true) :
    ForcedAt k ∧ ∀ H, Fits k H := by
  obtain ⟨_,_,_,_,all⟩ := realize s big par bit
  obtain ⟨x,p,low,_,hi,live⟩ := all code (by decide +kernel)
  have small := (add_two_pow_mod_and_bits p.2.1).1
  have nz := nonzero live
  refine ⟨⟨x,p,live⟩,fun H => ⟨_,small,nz,(Nat.log2_eq_iff nz).mpr ⟨by omega,small⟩,
    ?_,hi.symm ▸ member s (by omega : y.log2+324≤k),live H⟩⟩
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 80≤k)),
    (add_two_pow_mod_and_bits p.2.1).2.1,low]

def oddFlag (H k : Nat) := decide (k%2=1 ∧ Fits k H)
def oddCount (n H : Nat) := occupied (oddFlag H) n

theorem deficit {n H : Nat} (lo : 211≤n) (long : 230≤H) :
    2*oddCount n H + 210 + n%2 ≤ n := by
  have aux (m : Nat) : 2*occupied (oddFlag H) m + min m 211 ≤ m + (1-m%2) := by
    induction m with
    | zero => simp [occupied]
    | succ m ih =>
      rw [occupied]
      cases h : oddFlag H m with
      | false => rw [Bool.toNat_false]; omega
      | true =>
        obtain ⟨p,f⟩ : m%2=1 ∧ Fits m H := of_decide_eq_true h
        have := cutoff long f
        rw [Bool.toNat_true]; omega
  unfold oddCount
  have := aux n
  omega

def OddTest := ∀ N, ∃ n H, N<n ∧ n≤H ∧ 2*oddCount n H + N ≤ n
theorem odd_test_iff : OddTest ↔ OddDeficits := by
  rw [odd_iff,phase_iff]
  constructor
  · intro tests y odd s
    obtain ⟨n,H,lt,_,cap⟩ := tests (y.log2+5176)
    have aux (m : Nat) : m ≤ 2*occupied (oddFlag H) m + y.log2+5173+m%2 := by
      induction m with
      | zero => omega
      | succ m ih =>
        rw [occupied]
        by_cases far : y.log2+5173≤m ∧ m%2=1
        · have hit : oddFlag H m = true := decide_eq_true ⟨far.2,
            (marked s far.1 (by omega) (odd_read (by omega) (s _))).2 H⟩
          rw [hit,Bool.toNat_true]; omega
        · omega
    unfold oddCount at cap
    have := aux n
    omega
  · intro ex N
    obtain ⟨T,stab⟩ := stabilize (2^(N+1))
    let H := T+N+1
    have aux (m : Nat) (le : m≤N+1) : occupied (oddFlag H) m = 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have off : oddFlag H m=false := by
          apply decide_eq_false
          rintro ⟨par,z,small,_,size,_,_,s⟩
          exact ex z (by omega) (stab z (Nat.lt_of_lt_of_le small
            (Nat.pow_le_pow_right (by decide) le)) (survivesTo_mono (by unfold H; omega) s))
        rw [occupied,off,ih (by omega)]; rfl
    exact ⟨N+1,H,by omega,by unfold H; omega,by unfold oddCount; rw [aux _ (by omega)]; omega⟩
#print axioms odd_test_iff
#print axioms deficit
end Frame80

namespace Frame80
def EvenAt (n H : Nat) := ∀ j u, Entry n H j u → j%2=0 → Fits j H →
    ∃ y, Source n H j u y ∧ 3*SampleCap.count n H u y ≤ n

def EvenTest := ∀ N, ∃ n H, N<n ∧ n≤H ∧ EvenAt n H

theorem through1260 {n H : Nat} (hi : n≤1260) (long : n≤H) (time : 230≤H) :
    EvenAt n H := by
  intro j u e even f
  have big := cutoff time f
  have lt := e.1
  obtain ⟨y,src⟩ := source_exists e.2.2
  refine ⟨y,src,?_⟩
  by_cases near : n<j+8
  · let flag := SampleCap.sample n H u y
    have aux (m : Nat) : occupied flag m ≤ m-j := by
      induction m with
      | zero => simp [occupied]
      | succ m ih =>
        rw [occupied]
        cases h : flag m with
        | false => rw [Bool.toNat_false]; omega
        | true =>
          have l : y.log2 ≤ m := (of_decide_eq_true h).1
          have := src.2.1
          rw [Bool.toNat_true]; omega
    change 3*occupied flag n ≤ n
    have := aux n
    omega
  by_cases small : n+18 ≤ 6*j
  · have := SampleCap.upper long src even (by omega) 0 (by simp; omega)
    omega
  have := SampleCap.upper long src even (by omega) 2 (by simp; omega)
  omega

theorem even_test_iff : EvenTest ↔ EvenThird := by
  constructor
  · intro tests
    rw [even_iff,phase_iff]
    intro y even s
    let l := y.log2+5174
    have lo : y.log2+5174=l := rfl
    obtain ⟨k,par,⟨x,p,life⟩,fits⟩ : ∃ k, k%2=0 ∧ ForcedAt k ∧ ∀ H, Fits k H := by
      cases tick : readBit y (2*l-y.log2-6) with
      | true => exact ⟨l,by omega,marked s (by omega) (by omega) tick⟩
      | false =>
        have h := (after_zero s tick).1
        rw [show 2*l-y.log2-6+4=2*(l+2)-y.log2-6 by omega] at h
        exact ⟨l+2,by omega,marked s (by omega) (by omega) h⟩
    obtain ⟨n,H,lt,long,test⟩ := tests (2^(k+1927)*(k+1939)+k)
    have nz := nonzero life
    have size : (x+2^k).log2 = k :=
      (Nat.log2_eq_iff nz).mpr ⟨by omega,(add_two_pow_mod_and_bits p.2.1).1⟩
    have top := (Rule30PeriodTwoWidth13.iter_top _ nz (n+42-k)).1
    rw [size,show k+(n+42-k)=n+42 by omega] at top
    obtain ⟨big,small,a,c,low,_,prev,dead,_⟩ := p
    obtain ⟨z,src,cap⟩ := test k _ ⟨by omega,top,x,small,big,a,c,low,prev,dead,life _,rfl⟩ par (fits H)
    have := SampleCap.lower long src (k+1927) (by omega)
    omega
  · intro tests N
    obtain ⟨n,H,lt,long,test⟩ := tests N
    exact ⟨n,H,lt,long,fun j u e p _ => test j u e p⟩

theorem tests_iff : EvenTest ∧ OddTest ↔ MassDiverges := by
  rw [even_test_iff,odd_test_iff,split_counts]

#print axioms through1260
#print axioms tests_iff
end Frame80
