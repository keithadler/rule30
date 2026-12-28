import Drop
open Ruliology.CellularAutomata
open Rule30ZeroCoastBridge Rule30ZeroBoundary.IntegerForm
namespace MassFrontier

/-- Start immediately before the free choice, six ticks after a reset. -/
def FreeLive (y : Nat) := ∀ h, acceptRest false 2 (trace y h) = true

def Returns : Nat → Nat → Prop
  | 0, _ => True
  | n+1, y => (y % 64 = 22 ∧ Returns n (iter F 6 y)) ∨
    (y % 1024 = 549 ∧ Returns n (iter F 10 y))

private theorem shortCode (y : Nat) :
    y % 64 = 22 ↔ trace y 6 = [false,true,true,true,true,true] :=
  (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection 6 y 22 []).1.symm

private theorem longCode (y : Nat) :
    y % 1024 = 549 ↔ trace y 10 =
      [true,true,true,true,false,true,true,true,true,true] :=
  (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection 10 y 549 []).1.symm

private theorem split_live {y : Nat} (live : FreeLive y) :
    (y % 64 = 22 ∧ FreeLive (iter F 6 y)) ∨
    (y % 1024 = 549 ∧ FreeLive (iter F 10 y)) := by
  cases e : y.testBit 0 with
  | false =>
    have a := live 6
    have w : trace y 6 = [false,true,true,true,true,true] := by
      have law : ∀ a b c d e : Bool, acceptRest false 2 [false,a,b,c,d,e] = true →
          [false,a,b,c,d,e] = [false,true,true,true,true,true] := by decide +kernel
      rw [trace,e] at a ⊢
      exact law (readBit y 1) (readBit y 2) (readBit y 3) (readBit y 4) (readBit y 5) a
    left
    refine ⟨(shortCode y).mpr w,fun h => ?_⟩
    have b := live (6+h)
    rw [trace_add,w] at b
    exact b
  | true =>
    have a := live 10
    have w : trace y 10 = [true,true,true,true,false,true,true,true,true,true] := by
      have law : ∀ a b c d e f g h j : Bool, acceptRest false 2 [true,a,b,c,d,e,f,g,h,j] = true →
          [true,a,b,c,d,e,f,g,h,j] = [true,true,true,true,false,true,true,true,true,true] := by decide +kernel
      rw [trace,e] at a ⊢
      exact law (readBit y 1) (readBit y 2) (readBit y 3) (readBit y 4) (readBit y 5) (readBit y 6) (readBit y 7) (readBit y 8) (readBit y 9) a
    right
    refine ⟨(longCode y).mpr w,fun h => ?_⟩
    have b := live (10+h)
    rw [trace_add,w] at b
    exact b

theorem returns_iff (y : Nat) : (∀ n, Returns n y) ↔ FreeLive y := by
  constructor
  · intro all h
    specialize all h
    induction h generalizing y with
    | zero => rfl
    | succ h ih =>
      rw [Returns] at all
      rcases all with ⟨code,tail⟩ | ⟨code,tail⟩
      · have ok : acceptRest false 2 (trace y (6+h)) = true := by
          rw [trace_add,(shortCode y).mp code]
          exact ih _ tail
        rw [show 6+h = h+1+5 by omega,trace_add] at ok
        exact acceptRest_append_left _ _ _ _ ok
      · have ok : acceptRest false 2 (trace y (10+h)) = true := by
          rw [trace_add,(longCode y).mp code]
          exact ih _ tail
        rw [show 10+h = h+1+9 by omega,trace_add] at ok
        exact acceptRest_append_left _ _ _ _ ok
  · intro live n
    induction n generalizing y with
    | zero => trivial
    | succ n ih =>
      rw [Returns]
      rcases split_live live with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inl ⟨a,ih _ b⟩
      · exact Or.inr ⟨a,ih _ b⟩

private theorem restart {y : Nat} (code : y % 64 = 22)
    (live : FreeLive (iter F 6 y)) : ∀ h, SurvivesTo y h := by
  intro h
  apply survivesTo_mono (show h ≤ 6+h by omega)
  unfold SurvivesTo
  rw [trace_add,(shortCode y).mp code]
  exact live h

theorem initial_free {y : Nat} (live : ∀ h, SurvivesTo y h) :
    FreeLive (iter F 6 y) := by
  have w : trace y 6 = [false,true,true,true,true,true] := by
    have law : ∀ a b c d e f : Bool, accept [a,b,c,d,e,f] = true →
        [a,b,c,d,e,f] = [false,true,true,true,true,true] := by decide
    exact law (readBit y 0) (readBit y 1) (readBit y 2) (readBit y 3)
      (readBit y 4) (readBit y 5) (live 6)
  intro h
  have ok := live (6+h)
  unfold SurvivesTo at ok
  rw [trace_add,w] at ok
  exact ok

theorem escape_iff_mass : (∀ y, ∃ n, ¬ Returns n y) ↔ MassDiverges := by
  rw [← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · intro escape y
    obtain ⟨n,ban⟩ := escape (iter F 6 y)
    apply Classical.byContradiction
    intro stuck
    have live (h : Nat) : SurvivesTo y h := Classical.byContradiction (fun bad => stuck ⟨_,bad⟩)
    exact ban ((returns_iff _).mpr (initial_free live) n)
  · intro term y
    apply Classical.byContradiction
    intro no
    have all (n : Nat) : Returns n y := Classical.byContradiction (fun bad => no ⟨_,bad⟩)
    rcases split_live ((returns_iff y).mp all) with ⟨a,b⟩ | ⟨a,b⟩
    · obtain ⟨h,dead⟩ := term y
      exact dead (restart a b h)
    · have w := (longCode y).mp a
      rw [show 10 = 4+6 from rfl,trace_add] at w
      have code : iter F 4 y % 64 = 22 := by
        apply (shortCode _).mpr
        have eq := congrArg (List.drop 4) w
        rw [List.drop_append_of_le_length] at eq
        · simpa [trace] using eq
        · simp [trace]
      rw [show 10 = 4+6 from rfl,iter_F_add] at b
      obtain ⟨h,dead⟩ := term (iter F 4 y)
      exact dead (restart code b h)

theorem escape_iff_signals : (∀ y, ∃ n, ¬ Returns n y) ↔ ∀ n, ∃ h, n ≤ h ∧ Signal h :=
  escape_iff_mass.trans signals_iff_mass.symm
#print axioms escape_iff_signals

/-- No nonempty class with one fixed block and a positive row can be
closed under the corresponding time step. -/
private theorem no_constant (P : Nat → Prop) (d : Nat) (pos : 0 < d)
    (same : ∀ x y, P x → P y → trace x d = trace y d)
    (closed : ∀ x, P x → P (iter F d x)) (x : Nat) (px : P x) (nz : 0 < x) : False := by
  have unique (h u v : Nat) (a : P u) (b : P v) : trace u h = trace v h := by
    induction h generalizing u v with
    | zero => rfl
    | succ h ih =>
      have eq : trace u (d+h) = trace v (d+h) := by
        rw [trace_add,trace_add,same u v a b,ih _ _ (closed u a) (closed v b)]
      rw [← trace_take u (h+1) (d+h) (by omega),← trace_take v (h+1) (d+h) (by omega),eq]
  obtain ⟨m,bit,top⟩ := exists_top_bit_of_pos x nz
  have e := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection (m+d+1) x
    (iter F d x) []).1.mp (unique _ _ _ px (closed x px))
  have bad := congrArg (fun y : Nat => y.testBit (m+d)) e
  simp [Nat.testBit_mod_two_pow,top (m+d) (by omega),(iter_F_top_bit_spec bit top d).1] at bad

private theorem switch_code {y : Nat} (a : y % 64 = 22)
    (b : iter F 6 y % 1024 = 549) : y % 65536 = 33110 := by
  have e : trace y (6+10) = trace 33110 (6+10) := by
    rw [trace_add,(shortCode y).mp a,(longCode _).mp b]
    decide +kernel
  exact (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp e

/-- Every infinite run would revisit this single residue arbitrarily late. -/
theorem late_switch {y : Nat} (live : FreeLive y) (N : Nat) :
    ∃ t, N ≤ t ∧ FreeLive (iter F t y) ∧ iter F t y % 65536 = 33110 := by
  let P := fun x => FreeLive x ∧ ∃ t, N ≤ t ∧ iter F t y = x
  have exists_late (n : Nat) : ∃ t, n ≤ t ∧ FreeLive (iter F t y) := by
    induction n with
    | zero => exact ⟨0,by decide,live⟩
    | succ n ih =>
      obtain ⟨t,le,ok⟩ := ih
      rcases split_live ok with ⟨_,s⟩ | ⟨_,s⟩
      · exact ⟨t+6,by omega,by rw [iter_F_add]; exact s⟩
      · exact ⟨t+10,by omega,by rw [iter_F_add]; exact s⟩
  have step (x d : Nat) (p : P x) (ok : FreeLive (iter F d x)) : P (iter F d x) := by
    obtain ⟨_,t,le,rfl⟩ := p
    exact ⟨ok,t+d,by omega,iter_F_add _ _ _⟩
  apply Classical.byContradiction
  intro ban
  have notShort (x : Nat) (p : P x) (a : x % 64 = 22) : False := by
    apply no_constant (fun u => P u ∧ u % 64 = 22) 6 (by decide)
      (fun u v h g => ((shortCode u).mp h.2).trans ((shortCode v).mp g.2).symm)
      _ x ⟨p,a⟩ (by omega)
    rintro u ⟨pu,c⟩
    rcases split_live pu.1 with ⟨_,s⟩ | ⟨l,_⟩
    · refine ⟨step u 6 pu s,?_⟩
      rcases split_live s with ⟨z,_⟩ | ⟨l,_⟩
      · exact z
      · obtain ⟨ok,t,le,rfl⟩ := pu
        exact False.elim (ban ⟨t,le,ok,switch_code c l⟩)
    · omega
  have always (u : Nat) (p : P u) : u % 1024 = 549 ∧ FreeLive (iter F 10 u) := by
    rcases split_live p.1 with ⟨a,_⟩ | h
    · exact False.elim (notShort u p a)
    · exact h
  obtain ⟨t,le,ok⟩ := exists_late N
  have pt : P (iter F t y) := ⟨ok,t,le,rfl⟩
  have nonzero := (always _ pt).1
  exact no_constant P 10 (by decide) (fun u v h g =>
    ((longCode u).mp (always u h).1).trans ((longCode v).mp (always v g).1).symm)
    (fun u p => step u 10 p (always u p).2) _ pt (by omega)

/-- A fixed amount of actual Rule 30 prehistory may be required. -/
def SwitchEscape (N : Nat) : Prop :=
  ∀ x, iter F N x % 65536 = 33110 → ∃ n, ¬ Returns n (iter F N x)

theorem switch_iff_mass (N : Nat) : SwitchEscape N ↔ MassDiverges := by
  rw [← escape_iff_mass]
  constructor
  · intro test y
    apply Classical.byContradiction
    intro no
    have all (n : Nat) : Returns n y := Classical.byContradiction (fun bad => no ⟨_,bad⟩)
    obtain ⟨t,le,s,c⟩ := late_switch ((returns_iff y).mp all) N
    have eq : iter F N (iter F (t-N) y) = iter F t y := by
      rw [← iter_F_add,Nat.sub_add_cancel le]
    obtain ⟨n,bad⟩ := test (iter F (t-N) y) (by rw [eq]; exact c)
    rw [eq] at bad
    exact bad ((returns_iff _).mpr s n)
  · exact fun all x _ => all _

theorem switch_iff_signals (N : Nat) :
    SwitchEscape N ↔ ∀ n, ∃ h, n ≤ h ∧ Signal h :=
  (switch_iff_mass N).trans signals_iff_mass.symm

#print axioms late_switch
#print axioms switch_iff_mass
#print axioms switch_iff_signals

private theorem suffix {x n : Nat} {p w : List Bool}
    (len : p.length = n) (eq : trace x (n+w.length) = p ++ w) :
    trace (iter F n x) w.length = w := by
  rw [trace_add] at eq
  exact List.append_inj_right eq ((trace_length x n).trans len.symm)

private def shorts : Nat → List Bool
  | 0 => []
  | n+1 => trace 22 6 ++ shorts n

private theorem realize_shorts (n x : Nat) (eq : trace x (shorts n).length = shorts n) :
    Returns n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [shorts,List.length_append,trace_length] at eq
    have w := trace_take x 6 (6+(shorts n).length) (by omega)
    rw [eq,List.take_append_of_le_length (by rw [trace_length]; decide),
      trace_take _ _ _ (by decide)] at w
    exact Or.inl ⟨(shortCode x).mpr w.symm, ih _ (suffix (trace_length 22 6) eq)⟩

/-- Even prescribing the past trace cannot give a uniform deadline
on the switch class. The finite witness may depend on n. -/
theorem unbounded_delays (p : List Bool) (n : Nat) :
    ∃ x, trace x p.length = p ∧ iter F p.length x % 65536 = 33110 ∧
      Returns (n+2) (iter F p.length x) := by
  let w := trace 22 6 ++ (trace 549 10 ++ shorts n)
  let x := seedOfTrace (p ++ w)
  have eq : trace x (p ++ w).length = p ++ w :=
    (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection 0 0 0 (p ++ w)).2.1.2
  rw [List.length_append] at eq
  have pre := trace_take x p.length (p.length+w.length) (by omega)
  rw [eq,List.take_left] at pre
  refine ⟨x,pre.symm,?_⟩
  let u := iter F p.length x
  have e : trace u w.length = w := suffix rfl eq
  unfold w at e
  rw [List.length_append,trace_length] at e
  have f := suffix (trace_length 22 6) e
  rw [List.length_append,trace_length] at f
  have a : u % 64 = 22 := by
    apply (shortCode u).mpr
    rw [trace_add] at e
    exact List.append_inj_left e (by rw [trace_length]; rfl)
  have b : iter F 6 u % 1024 = 549 := by
    apply (longCode _).mpr
    rw [trace_add] at f
    exact List.append_inj_left f (by rw [trace_length]; rfl)
  exact ⟨switch_code a b,Or.inl ⟨a,Or.inr ⟨b,
    realize_shorts n _ (suffix (trace_length 549 10) f)⟩⟩⟩

#print axioms unbounded_delays
end MassFrontier
