import GapCost
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance FactorGrowth
namespace Weighted
set_option maxHeartbeats 5000000
variable {y t s a b L i j n m J R : Nat}

def tiny (y a n : Nat) := 2^n + (iter F a y)%2^n

theorem range_tiny (y a n : Nat) : 2^n≤tiny y a n ∧ tiny y a n<2^(n+1) := by
  have := Nat.mod_lt (iter F a y) (Nat.pow_pos (by decide : 0<2) (n:=n))
  unfold tiny;rw [Nat.pow_succ];omega

theorem small_tiny (y a n : Nat) (l : n<9) : tiny y a n<512 :=
  Nat.lt_of_lt_of_le (range_tiny y a n).2
    (Nat.pow_le_pow_right (by decide : 0<2) (show n+1≤9 by omega))

theorem tiny_order (e : tiny y a L=tiny y b m) : L≤m := by
  by_cases h : L≤m
  · exact h
  have r := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+1≤L)
  have := (range_tiny y b m).2
  have := (range_tiny y a L).1
  omega

theorem tiny_agree (e : tiny y a L=tiny y b m) : L=m ∧ Ident y a b L := by
  have z := Nat.le_antisymm (tiny_order e) (tiny_order e.symm)
  subst m
  have tr := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
    (Nat.add_left_cancel (show 2^L+(iter F a y)%2^L=2^L+(iter F b y)%2^L from e))
  refine ⟨rfl,?_⟩
  intro k hk
  have g := congrArg (fun w : List Bool => w[k]?) tr
  rw [List.getElem?_eq_getElem (by rw [trace_length];omega),
    List.getElem?_eq_getElem (by rw [trace_length];omega),
    trace_getElem _ _ _ hk,trace_getElem _ _ _ hk,Option.some.injEq] at g
  rw [← reading,← reading y b]
  exact g

def Tag (y t s J : Nat) (len idx : Nat → Nat) (a L c : Nat) : Prop :=
  (L<9 ∧ c=tiny y a L) ∨
  ∃ w, c=512+w ∧ Label y t s J ((51*s-51)) len idx a L w

theorem charge {len idx : Nat → Nat} (h : Run y t s)
    (tab : ∀ l, l<432*s → ∀ i, Split (tens y t) (1301*s) i l →
    EqAt (tens y t) i (J-l) l ∨ ∃ p, p<(51*s-51) ∧ len p=l ∧ EqAt (tens y t) i (idx p) l)
    (la : t≤a) (lb : t≤b) (ca : a≤t+5184*s+(y.log2+t)) (cb : b≤t+5184*s+(y.log2+t))
    (small : L<2592*s) (same : Ident y a b L) (ne : readBit y (a+L)≠readBit y (b+L)) :
    ∃ c, c<512+2592*s+10*(51*s-51) ∧ Tag y t s J len idx a L c := by
  by_cases short : L<9
  · have := small_tiny y a L short
    exact ⟨_,by omega,.inl ⟨short,rfl⟩⟩
  obtain ⟨i,n,p,l,d⟩ := make h la lb ca cb (by omega) small same ne
  rcases tab n l i d with e|⟨k,hk,eq,r⟩
  · exact ⟨512+L,by omega,.inr ⟨L,rfl,i,n,p,l,d.1,.inl ⟨rfl,e⟩⟩⟩
  have := p.bounds
  let v := L-(dur (tens y t) i n+2)
  exact ⟨512+(2592*s+10*k+v),by unfold v;omega,
    .inr ⟨_,rfl,i,n,p,l,d.1,.inr ⟨k,v,hk,by unfold v;omega,rfl,eq,by unfold v;omega,r⟩⟩⟩

theorem tag_eq {len idx c} (h : Run y t s) (high : 432*s≤J)
    (l : L<2592*s) (r : m<2592*s)
    (p : Tag y t s J len idx a L c) (q : Tag y t s J len idx b m c) :
    L=m ∧ Ident y a b L := by
  rcases p with ⟨x,e⟩|⟨w,a1,u⟩ <;> rcases q with ⟨z,g⟩|⟨v,a2,d⟩
  · exact tiny_agree (e.symm.trans g)
  · have := small_tiny y a L x;omega
  · have := small_tiny y b m z;omega
  rw [show v=w by omega] at d
  exact same_label h high l r u d
end Weighted
