import ResetPowers
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace MixedClock
set_option maxHeartbeats 2000000

theorem exp_growth {w : Nat → Word} (g : Expansion w) (n : Nat) :
    n+1≤(w (n+1)).length ∧ 0<(w n).length := by
  induction n with
  | zero => exact ⟨g.2.1,g.1⟩
  | succ n ih =>
    change n+2≤(w (n+2)).length ∧ 0<(w (n+1)).length
    have := (exp_longer g n).1
    omega

theorem first_large {w : Nat → Word} (g : Expansion w)
    {y t K : Nat} (nz : y≠0) (l : y.log2+t≤K) (tr : Tracks y t (62*K) w)
    (a : (w 0).length≤K) (b : (w 1).length≤K) :
    ∃ n, K<(w (n+1)).length ∧ (w (n+1)).length≤4*K ∧ (w (n+2)).length≤10*K := by
  have pos := g.1
  suffices aux : ∀ m, K<(w (m+1)).length →
      ∃ n, K<(w (n+1)).length ∧ (w (n+1)).length≤4*K ∧ (w (n+2)).length≤10*K from
    aux K (exp_growth g K).1
  intro m
  induction m with
  | zero => intro bad; exact False.elim (Nat.not_lt_of_ge b bad)
  | succ m ih =>
    intro big
    by_cases h : K<(w (m+1)).length
    · exact ih h
    have old : (w m).length≤K := by
      cases m with
      | zero => exact a
      | succ j =>
        change ¬K<(w (j+2)).length at h
        have := (exp_longer g j).1
        omega
    obtain ⟨_,e⟩ := g.2.2 m
    obtain ⟨_,f⟩ := g.2.2 (m+1)
    have small := (exp_growth g m).1
    have s := repeat_cap nz tr (by omega) (show 0<(w (m+1)).length by omega)
      (by omega) e
    change K<(w (m+2)).length at big
    have u := repeat_cap nz tr (by omega) (show 0<(w (m+2)).length by omega)
      (by omega) f
    change (w (m+3)).length≤2*(w (m+2)).length+(y.log2+t)+(w (m+1)).length at u
    exact ⟨m+1,big,show (w (m+2)).length≤4*K by omega,
      show (w (m+3)).length≤10*K by omega⟩

theorem expansion_bound {w : Nat → Word} (g : Expansion w)
    {y t K : Nat} (nz : y≠0) (l : y.log2+t≤K)
    (a : (w 0).length≤K) (b : (w 1).length≤K) : ¬Tracks y t (62*K) w := by
  intro tr
  obtain ⟨n,big,u,v⟩ := first_large g nz l tr a b
  have l2 := (exp_longer g n).1
  have e3 := exp_step g nz l tr n big (by omega)
  have m3 := congrArg List.length e3
  rw [List.length_append] at m3
  have e4 : w (n+4)=w (n+3)++w (n+2) := exp_step g nz l tr (n+1)
    (show K<(w (n+2)).length by omega)
    (show 2*(w (n+3)).length+(w (n+2)).length≤62*K by omega)
  have m4 := congrArg List.length e4
  rw [List.length_append] at m4
  have e5 : w (n+5)=w (n+4)++w (n+3) := exp_step g nz l tr (n+2)
    (show K<(w (n+3)).length by omega)
    (show 2*(w (n+4)).length+(w (n+3)).length≤62*K by omega)
  have e6 : Begins (w (n+5)++w (n+4)) (w (n+6)) := by
    obtain ⟨c,f⟩ := g.2.2 (n+4)
    change w (n+6)=copies (w (n+5)) (c+1)++w (n+4) at f
    cases c with
    | zero => exact ⟨[],by simp [f,copies]⟩
    | succ c =>
      exact ⟨w (n+3)++copies (w (n+5)) c++w (n+4),by simp [f,copies,e5,List.append_assoc]⟩
  have pre : Begins (w (n+1)) (w (n+4)) := by
    obtain ⟨u,hu⟩ := (exp_longer g n).2
    rw [e4,e3,hu]
    exact ⟨u++(w (n+1)++(w (n+1)++u)),by simp [List.append_assoc]⟩
  apply Nat.not_le_of_gt big
  refine Nat.le_trans (overlap nz (by omega) pre (tr (n+6) (by omega) _ ?_ ?_)) l
  · obtain ⟨v,hv⟩ := e6
    exact ⟨w (n+2)++v,by rw [hv,e5,e4,e3]; simp only [List.append_assoc]⟩
  simp only [List.length_append]; omega
#print axioms expansion_bound
end MixedClock
