import ThreeStates
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Adjacent Frame80 Repeat84

namespace Continuation
/-- Enumerate only legal prefixes. H counts observations beyond the free bits. -/
def reject (r b H : Nat) : Bool :=
  (List.range 3).all fun a => (acceptRestWords false a r).all fun w =>
    !(acceptRest false a (trace (join r (seedOfTrace w) (marker b)) (r+H)))

theorem reject_iff (r b H : Nat) : reject r b H=true ↔ Closed r b (r+H) := by
  simp only [reject,List.all_eq_true,List.mem_range,Bool.not_eq_true']
  constructor
  · intro test Z head a ha ok
    have past := ok
    rw [trace_add] at past
    have mem := (mem_acceptRestWords_iff r false a (by omega) _).mpr
      ⟨trace_length Z r,acceptRest_append_left _ _ _ _ past⟩
    have no := test a ha _ mem
    obtain ⟨lt,tr⟩ := seedOfTrace_spec (trace Z r)
    rw [trace_length] at lt tr
    have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp tr
    rw [Nat.mod_eq_of_lt lt] at low
    have e := Repeat84.split Z r
    rw [← low,head] at e
    rw [← e,ok] at no
    contradiction
  intro dead a ha w mem
  have len := ((mem_acceptRestWords_iff r false a (by omega) _).mp mem).1
  have lt := (seedOfTrace_spec w).1
  rw [len] at lt
  exact Bool.eq_false_iff.mpr (dead _ (Repeat84.drop _ _ _ lt) a ha)

theorem check_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ r H, M≤r ∧ r%16=p ∧ reject r b H=true := by
  simp only [reject_iff]
  rw [three_iff]
  constructor
  · intro h b tip p hp M
    obtain ⟨r,H,l,e,dead⟩ := h b tip p hp M
    refine ⟨r,H,l,e,?_⟩
    intro Z head a ha ok
    rw [Nat.add_comm,trace_add] at ok
    exact dead Z head a ha (acceptRest_append_left _ _ _ _ ok)
  intro h b tip p hp M
  obtain ⟨r,H,l,e,dead⟩ := h b tip p hp M
  exact ⟨r,r+H,l,e,dead⟩
end Continuation
