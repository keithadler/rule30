import SecondTen
import TenFrontier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 Endpoint SecondTen
namespace Paired
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096

def ticks (a : Bool) := if a then 182 else 176
def stem (a : Bool) := 2604-ticks a
def pad (a : Bool) := 420-2*ticks a
def tile84 (a : Bool) := if a then 17573322286255905340146557 else 18710701909845843435208973
def lead (a : Bool) : Nat := if a then 1129753606099178464780529628333015345589813070307823443255639474943744668324047275820471435403712973013665446152650097867658064585334542034819557545582081032667600861266827913703883912507988032668736430021173503479813493097157218845517258565280542287507591053020483412386143642745060479008119819155613546876047381845732776669625675664860279189704446432674766069545158836519096450613128186364533652511041955885612991819948069742820692331819862310391976551034979079349277115698526218526548243709459550777393912008294699525410402128175205642121349186626472203425063947519728867464107078597446479861450248948873163239243181107229506879143728973288050729763584604159608397179757255418559163777437411831568190305448901990284337024430358 else 76983901342147589784237998798499393148683851233873322658114812173648837922248314926272197012632010856681992960594042416541045962590447442940343904122204280510822081451655722139342461709306733236452912065010450689988106401139364150371972804429398550320128339331303686283581984164237044972462635600768877905260915128877494337731793263268203650353376631998847996964727112552097971014133962857459935645782469687755362057371044404105316809515856583557077902529596302789614374578011282850750174251976853727920255095765644510345778060418704056569422792050471437526259338310581483296682148964513945985171819069127261519124417495927420846713280636163451320790862580851567858588840593180715784695244294632048473667326700116511318751365132566
def family (a : Bool) (m x : Nat) := join (stem a) (lead a) (rep (tile84 a) (m+5) x)
def rim (a : Bool) (x : Nat) := iterR (ticks a) (rep (tile84 a) 5 x)
def small (a : Bool) (x : Nat) := rep wave 1 (rim a x)
def boundary (a : Bool) (m : Nat) := stem a+84*(m+5)
def follow (a : Bool) (y n : Nat) :=
  ∀ i, i<n-ticks a → readBit (iter F (ticks a) y) i=clock i

theorem bounds (a : Bool) : ticks a ≤ 182 ∧ ticks a + stem a=2604 ∧
    pad a+ticks a+ticks a=420 ∧ (pairWord a).length=ticks a ∧
    lead a<2^(stem a) ∧ tile84 a<2^84 := by cases a <;> decide +kernel

theorem flow (a : Bool) (m x : Nat) :
    iterR (ticks a) (rep (tile84 a) (m+5) x)=rep wave m (rim a x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have eq : rep (tile84 a) (m+1+5) x%2^(84+ticks a+ticks a)=
        rep (tile84 a) 6 0%2^(84+ticks a+ticks a) := by
      rw [show m+1+5=m+6 by omega,FirstTen.repAdd]
      have z := rep_congr (tile84 a) (rep (tile84 a) m x) 0 6 0 (by simp [Nat.mod_one])
      have dvd := Nat.pow_dvd_pow 2 (show 84+ticks a+ticks a≤84*6+0 by have := bounds a;omega)
      rw [← Nat.mod_mod_of_dvd _ dvd,z,Nat.mod_mod_of_dvd _ dvd]
    have low : iterR (ticks a) (rep (tile84 a) (m+1+5) x)%2^84=wave := by
      rw [localR eq]; cases a <;> decide +kernel
    conv => lhs; rw [Repeat84.split (iterR (ticks a) (rep (tile84 a) (m+1+5) x)) 84,low,iterR_shiftRight,rep,
      Repeat84.drop _ _ _ (bounds a).2.2.2.2.2,ih]
    rfl

theorem turn (a : Bool) (m x : Nat) :
    iter F (ticks a) (family a m x)=rep wave (m+31) (rim a x) := by
  have eq : family a m x%2^(2604+ticks a)=family a 0 0%2^(2604+ticks a) := by
    have z := rep_congr (tile84 a) (rep (tile84 a) m x) 0 5 0 (by simp [Nat.mod_one])
    have g := join_congr (lead a) _ _ (stem a) _ z
    have dvd := Nat.pow_dvd_pow 2 (show 2604+ticks a≤stem a+(84*5+0) by have := bounds a;omega)
    unfold family
    rw [FirstTen.repAdd (tile84 a) m 5,← Nat.mod_mod_of_dvd _ dvd,g,Nat.mod_mod_of_dvd _ dvd]
  have low : iter F (ticks a) (family a m x)%2^2604=rep wave 31 0 := by
    rw [localF eq]; cases a <;> decide +kernel
  have high := iter_F_shiftRight (family a m x) (stem a) (ticks a)
  rw [family,Repeat84.drop _ _ _ (bounds a).2.2.2.2.1,flow,
    show stem a+ticks a=2604 by have := bounds a;omega] at high
  rw [Repeat84.split (iter F (ticks a) (family a m x)) 2604,low,family,high,FirstTen.repAdd wave m 31]
  generalize rep wave m (rim a x)=u
  change join (84*31) (rep wave 31 0) u=rep wave 31 u
  suffices h : ∀ n, join (84*n) (rep wave n 0) u=rep wave n u from h 31
  intro n
  induction n with
  | zero => simp [rep,join]
  | succ n ih =>
    conv => rhs; rw [rep,← ih,compose]
    rw [show 84*(n+1)=84+84*n by omega,rep]

theorem initial (a : Bool) (m x : Nat) : trace (family a m x) (ticks a)=pairWord a := by
  have e : family a m x%2^(ticks a)=lead a%2^(ticks a) := by
    unfold family
    rw [clip _ _ _ 0 _ (by have := bounds a;omega),join,Nat.mul_zero,Nat.add_zero]
  rw [(trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr e]
  cases a <;> decide +kernel

theorem clock_run (a : Bool) (m x : Nat) : follow a (family a m x) (boundary a m) := by
  have e := rep_congr (tile84 a) x 0 5 0 (by simp [Nat.mod_one])
  rw [show 84*5+0=pad a+ticks a+ticks a by have := bounds a;omega] at e
  have low : rim a x%2^(pad a)=rep wave 1 0%2^(pad a) := by
    unfold rim
    rw [localR e]; cases a <;> decide +kernel
  intro i l
  unfold boundary at l
  have bd := bounds a
  rw [turn]
  apply Eq.trans (read_congr (rep_congr wave _ _ (m+31) _ low) i (by omega))
  rw [← FirstTen.repAdd wave 1 (m+31),Nat.add_comm 1]
  have hh : 176≤ticks a := by cases a <;> decide
  exact wave_read _ _ _ (by omega)

theorem identify {a : Bool} {m y : Nat} (tr : trace y (ticks a)=pairWord a)
    (post : follow a y (boundary a m)) : y=family a m (y >>> boundary a m) := by
  let z := family a m (y >>> boundary a m)
  have bd := bounds a
  have eq : y%2^(boundary a m)=z%2^(boundary a m) := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    generalize len : boundary a m=n
    have d : n=ticks a+(n-ticks a) := by unfold boundary at len;omega
    rw [d,trace_add,trace_add z,tr,initial]
    congr 1
    apply List.ext_getElem
    · simp [trace_length]
    intro i h _
    rw [trace_length] at h
    rw [trace_getElem _ _ _ h,trace_getElem _ _ _ h]
    rw [← len] at h
    exact (post i h).trans (clock_run a m _ i h).symm
  have top : z >>> boundary a m=y >>> boundary a m := by
    have g (x n : Nat) : rep (tile84 a) n x >>> (84*n)=x := by
      induction n with
      | zero => simp [rep]
      | succ n ih =>
        rw [show 84*(n+1)=84+84*n by omega,Nat.shiftRight_add,rep,
          Repeat84.drop _ _ _ bd.2.2.2.2.2,ih]
    unfold z family
    rw [boundary,Nat.shiftRight_add,Repeat84.drop _ _ _ bd.2.2.2.2.1,g]
  change y=z
  exact (Repeat84.split y (boundary a m)).trans (by
    rw [eq,← top]; exact (Repeat84.split z (boundary a m)).symm)

theorem start_ok (a : Bool) (m x H : Nat) (pos : 0<H) :
    SurvivesTo (family a m x) (ticks a+H) ↔ SurvivesTo (rep wave (m+31) (rim a x)) H := by
  have l : family a m x % 2^(ticks a)=lead a%2^(ticks a) := by
    unfold family
    rw [clip _ _ _ 0 _ (by have := bounds a;omega),join,Nat.mul_zero,Nat.add_zero]
  apply tail_swap l _ (turn a m x) _ H pos
  · intro w; cases a <;> rfl
  rw [show m+31=(m+30)+1 by omega,rep,join,Nat.testBit_zero,Nat.add_mod,Nat.mul_mod]
  simp [wave]

def span (a : Bool) := 84+pad a
theorem small_iff {a : Bool} {x z n : Nat} (eq : x%2^n=z%2^n) :
    SurvivesTo (small a x) (span a+n) ↔ SurvivesTo (small a z) (span a+n) := by
  have e := rep_congr (tile84 a) _ _ 5 n eq
  rw [show 84*5+n=(pad a+n)+ticks a+ticks a by have := bounds a;omega] at e
  have v : rim a x%2^(pad a+n)=rim a z%2^(pad a+n) := localR e
  rw [show span a+n=84*1+(pad a+n) by unfold span;omega]
  rw [← survivesTo_mod_pow2,small,rep_congr _ _ _ _ _ v,survivesTo_mod_pow2]
  rfl
#print axioms identify
end Paired
