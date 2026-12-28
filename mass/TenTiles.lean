import FirstTen
import WaveProbeTransfer
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84
namespace FirstTen
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
def lead : Nat := 3330304614252772366341446221898931028946896195017213183717532355389101040178231208099177272007267341936197711489981039033426594423689939590740098561267088036772074319074711964629522841881078253750082436441435124447724761202578306821181718685505209755821540155949928251543631676459504468670860134014284989586083223515966419146982999481423956314788597805328028570527103364480675872813565357622719176061385825327370179931603572677169215509848296103370081759326211998868920250166608702916046595834871430940260102490494783957663145930923076769762421182290944045469489466245607314999982328211410602389201861505065615210303063322511306733335430270021242407340568854
def unit84 : Nat := 5720487927625727933406857
def family (m x : Nat) := join 2186 lead (rep unit84 (m+4) x)
def rim (x : Nat) := iterR 166 (rep unit84 4 x)
def small (x : Nat) := rep wave 1 (rim x)

theorem repAdd (p m k x : Nat) : rep p (m+k) x=rep p k (rep p m x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,rep,ih];rfl

theorem flow (m x : Nat) :
    iterR 166 (rep unit84 (m+4) x)=rep wave m (rim x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have eq : rep unit84 (m+1+4) x%2^(84+166+166)=rep unit84 5 0%2^(84+166+166) := by
      rw [show m+1+4=m+5 by omega,repAdd]
      have z := rep_congr unit84 (rep unit84 m x) 0 5 0 (by simp [Nat.mod_one])
      have dvd := Nat.pow_dvd_pow 2 (show 84+166+166≤84*5+0 by decide)
      rw [← Nat.mod_mod_of_dvd _ dvd,z,Nat.mod_mod_of_dvd _ dvd]
    have low : iterR 166 (rep unit84 (m+1+4) x)%2^84=wave := by
      rw [localR eq]; decide +kernel
    conv => lhs; rw [Repeat84.split (iterR 166 (rep unit84 (m+1+4) x)) 84,low,iterR_shiftRight,rep,
      Repeat84.drop _ _ _ (by decide : unit84<2^84),ih]
    rfl

theorem turn (m x : Nat) :
    iter F 166 (family m x)=rep wave (m+28) (rim x) := by
  have eq : family m x%2^(2352+166)=family 0 0%2^(2352+166) := by
    have z := rep_congr unit84 (rep unit84 m x) 0 4 0 (by simp [Nat.mod_one])
    have a := join_congr lead _ _ 2186 _ z
    have dvd := Nat.pow_dvd_pow 2 (show 2352+166≤2186+(84*4+0) by decide)
    unfold family
    rw [repAdd unit84 m 4,← Nat.mod_mod_of_dvd _ dvd,a,Nat.mod_mod_of_dvd _ dvd]
  have low : iter F 166 (family m x)%2^2352=rep wave 28 0 := by
    rw [localF eq]; decide +kernel
  have high := iter_F_shiftRight (family m x) 2186 166
  rw [family,Repeat84.drop _ _ _ (by decide : lead<2^2186),flow] at high
  change iter F 166 (family m x) >>> 2352=rep wave m (rim x) at high
  rw [Repeat84.split (iter F 166 (family m x)) 2352,low,high,repAdd wave m 28]
  generalize rep wave m (rim x)=u
  change join (84*28) (rep wave 28 0) u=rep wave 28 u
  suffices h : ∀ n, join (84*n) (rep wave n 0) u=rep wave n u from h 28
  intro n
  induction n with
  | zero => simp [rep,join]
  | succ n ih =>
    conv => rhs; rw [rep,← ih,compose]
    rw [show 84*(n+1)=84+84*n by omega,rep]

theorem initial (m x : Nat) : trace (family m x) 166=introWord := by
  have e : family m x%2^166=lead%2^166 := by
    unfold family
    rw [clip 2186 _ _ 0 166 (by decide),join,Nat.mul_zero,Nat.add_zero]
  rw [(trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr e]
  decide +kernel

theorem low_clock (m x i : Nat) (l : i<84*(m+28)+4) :
    readBit (iter F 166 (family m x)) i=clock i := by
  have a : rim x%2^4=rep wave 1 0%2^4 := by
    have eq := rep_congr unit84 x 0 4 0 (by simp [Nat.mod_one])
    change rep unit84 4 x%2^(4+166+166)=rep unit84 4 0%2^(4+166+166) at eq
    unfold rim
    rw [localR eq]; decide +kernel
  rw [turn]
  apply Eq.trans (read_congr (rep_congr wave _ _ (m+28) 4 a) i l)
  rw [← repAdd wave 1 (m+28),Nat.add_comm 1]
  exact wave_read _ _ _ (by omega)
#print axioms turn
#print axioms low_clock
end FirstTen
