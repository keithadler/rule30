import GateHistory
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Adjacent Frame80
namespace Continuation
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- The fourth reachable age allows only a subset of age one's continuations. -/
theorem redundant (u : List Bool) (h : acceptRest false 3 u=true) :
    acceptRest false 1 u=true := by
  rcases u with _|⟨b,u⟩
  · rfl
  cases b
  · contradiction
  rcases u with _|⟨b,u⟩
  · rfl
  cases b
  · contradiction
  rcases u with _|⟨b,u⟩
  · rfl
  cases b
  · exact h
  contradiction

theorem compress (v : List Bool) (len : v.length=24) (u : List Bool)
    (ok : accept (v++u)=true) : ∃ a, a<3 ∧ acceptRest false a u=true := by
  rcases v with _|⟨b,v⟩
  · simp at len
  cases b
  case true => contradiction
  have small := accept_append_left _ _ ok
  have mem : v∈acceptRestWords true 0 23 := by
    apply (mem_acceptRestWords_iff 23 true 0 (by decide) _).mpr
    exact ⟨by rw [List.length_cons] at len;omega,small⟩
  have chk : (acceptRestWords true 0 23).all (fun w =>
      (List.range 4).any fun a => decide (acceptFinal true 0 w=some (false,a)))=true := by decide +kernel
  obtain ⟨a,ha,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp chk _ mem)
  rw [List.mem_range] at ha
  have h : acceptRest true 0 (v++u)=true := ok
  rw [← acceptFinal_isSome_eq_acceptRest,acceptFinal_append,of_decide_eq_true e] at h
  have s : acceptRest false a u=true := by rwa [← acceptFinal_isSome_eq_acceptRest]
  by_cases low : a<3
  · exact ⟨a,low,s⟩
  rw [show a=3 by omega] at s
  exact ⟨1,by decide,redundant _ s⟩

theorem expand {a : Nat} (ha : a<3) (u : List Bool) (ok : acceptRest false a u=true) :
    ∃ v : List Bool, v.length=24 ∧ accept (v++u)=true := by
  have chk : (List.range 3).all (fun a => (acceptRestWords true 0 23).any
      fun w => decide (acceptFinal true 0 w=some (false,a)))=true := by decide +kernel
  obtain ⟨v,m,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp chk a (List.mem_range.mpr ha))
  have len := ((mem_acceptRestWords_iff 23 true 0 (by decide) _).mp m).1
  refine ⟨false::v,by rw [List.length_cons,len],?_⟩
  change acceptRest true 0 (v++u)=true
  rw [← acceptFinal_isSome_eq_acceptRest,acceptFinal_append,of_decide_eq_true e]
  rwa [← acceptFinal_isSome_eq_acceptRest] at ok

def Closed (r b H : Nat) := ∀ Z, Z >>> r=marker b →
    ∀ a, a<3 → acceptRest false a (trace Z H)≠true

theorem exact_test {r b H : Nat} (wide : 264≤r) (tip : b∈tips) :
    Stops r b (24+H) ↔ Closed r b H := by
  constructor
  · intro stop Z head a ha ok
    obtain ⟨v,len,k⟩ := expand ha _ ok
    obtain ⟨V,h,t,m⟩ := prescribe wide tip head _ len
    apply stop V h
    unfold SurvivesTo
    rwa [trace_add,t,m]
  intro closed V g live
  unfold SurvivesTo at live
  rw [trace_add] at live
  obtain ⟨a,ha,ok⟩ := compress _ (trace_length _ _) _ live
  exact closed _ g a ha ok

theorem three_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ r H, M≤r ∧ r%16=p ∧ Closed r b H := by
  rw [Continuation.mass_iff]
  constructor
  · intro f b tip p hp M
    obtain ⟨r,H,l,eq,s⟩ := f b tip p hp (M+264)
    refine ⟨r,H,by omega,eq,(exact_test (by omega) tip).mp ?_⟩
    exact fun V h ok => s V h (survivesTo_mono (by omega) ok)
  intro f b tip p hp M
  obtain ⟨r,H,l,eq,s⟩ := f b tip p hp (M+264)
  exact ⟨r,24+H,by omega,eq,(exact_test (by omega) tip).mpr s⟩
#print axioms exact_test
#print axioms three_iff
end Continuation
