import ChainCut
import SparseChain
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent MixedClock
namespace Frame80
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def bit (w : List Bool) (i : Nat) := w[i]?.getD true

private theorem get {y t H i : Nat} (hi : i<H) :
    bit (trace (iter F t y) H) i = readBit y (t+i) := by
  rw [bit,List.getElem?_eq_getElem (by rw [trace_length]; exact hi),
    trace_getElem _ _ _ hi,← iter_F_add]
  rfl

private theorem accepted {y t H : Nat} (live : SurvivesTo y H)
    (z : readBit y t=false) (n : Nat) (pos : 0<n) (l : t+n≤H) :
    trace (iter F t y) n ∈ acceptedWords n := by
  have even : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have bad := odd_read (h:=t) (by omega) (survivesTo_mono (by omega) live)
    rw [z] at bad
    contradiction
  have h := survivesTo_shift_at_even_zero y (t/2) n (survivesTo_mono (by omega) live)
  rw [show 2*(t/2)=t by omega] at h
  exact (mem_acceptedWords_iff _ _).mpr ⟨trace_length _ _,(h z).1⟩

private theorem last_reset {x z r : Nat} (lo : 12≤r) (hx : SurvivesTo x (r+31))
    (hz : SurvivesTo z (r+23)) (split : SplitAt x z r) :
    readBit x (r-6)=false ∧ readBit z (r-6)=false ∧ readBit x r ≠ readBit z r := by
  have ne : readBit x r ≠ readBit z r := by
    have flip : readBit x r = (!readBit z r) :=
      (inward_distinction_wavefront_and_first_trace_diff x z r split.1 split.2).2.2
    rw [flip]; cases readBit z r <;> decide
  obtain ⟨t,l,h,u⟩ := nearby (r-10) (survivesTo_mono (by omega) hx)
  have v := (Repeat84.read_congr split.1 t (by omega)).symm.trans u
  have check : (acceptedWords 11).all (fun a => (acceptedWords 11).all fun b =>
    (List.range 11).all fun n => decide
      (a.take n=b.take n → bit a n ≠ bit b n → 6≤n ∧ bit a (n-6)=false)) = true := by decide +kernel
  have law := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check _ (accepted hx u 11 (by decide) (by omega))) _ (accepted hz v 11 (by decide) (by omega)))
    (r-t) (List.mem_range.mpr (by omega)))
  have eq : (trace (iter F t x) 11).take (r-t)=(trace (iter F t z) 11).take (r-t) := by
    rw [trace_take _ _ _ (by omega),trace_take _ _ _ (by omega)]
    apply List.ext_getElem
    · simp [trace_length]
    intro i hi _
    rw [trace_length] at hi
    rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi,← iter_F_add,← iter_F_add]
    exact Repeat84.read_congr split.1 _ (by omega)
  rw [get (by omega),get (by omega),get (by omega),Nat.add_sub_of_le (by omega)] at law
  obtain ⟨e,f⟩ := law eq ne
  rw [show t+(r-t-6)=r-6 by omega] at f
  exact ⟨f,(Repeat84.read_congr split.1 _ (by omega)).symm.trans f,ne⟩

private def has66 (w : List Bool) := (List.range (w.length-12)).any fun i =>
  !bit w i && !bit w (i+6) && !bit w (i+12)

def Without66 (y t n : Nat) := ∀ i, t≤i → i+12<t+n → readBit y i=false → ¬Double y 6 i

private theorem none66 {y t n : Nat} (no : Without66 y t n) :
    has66 (trace (iter F t y) n) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨i,h,p⟩ := List.any_eq_true.mp bad
  rw [List.mem_range,trace_length] at h
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at p
  obtain ⟨⟨u,v⟩,w⟩ := p
  rw [get (by omega)] at u v w
  apply no (t+i) (by omega) (by omega) u
  have g : gap y (t+i)=6 := by simp [gap,Nat.add_assoc,v]
  exact ⟨g,by rw [MixedClock.advance,g,gap,show t+i+6+6=t+(i+12) by omega,w]; rfl⟩

private theorem delay6 : (acceptedWords 37).all (fun a =>
    has66 a || (acceptedWords 29).all fun b => has66 b || decide
      (bit a 6 ≠ bit b 6 →
       (bit a 6=false → ¬(bit a 32=bit b 24 ∧ bit a 34=bit b 26 ∧ bit a 36=bit b 28)) ∧
       (bit a 6=true → bit a 24≠bit b 16))) = true := by decide +kernel

private theorem matching {x z d : Nat} (m : meet8 x z d) (t i : Nat) (l : d≤t+i) :
    readBit x (t+(i+8)) = readBit z (t+i) := by
  unfold readBit
  rw [← Nat.add_assoc,later8 m l]

/-- A split whose two sides both avoid 6,6 cannot use the earliest merge. -/
theorem delayed_merge {x z r d : Nat} (lo : 12≤r) (hx : SurvivesTo x (r+31)) (hz : SurvivesTo z (r+23))
    (split : SplitAt x z r) (m : meet8 x z d)
    (ax : Without66 x (r-6) 37) (az : Without66 z (r-6) 29) :
    r+11≤d ∧ (readBit x r=false → r+19≤d) := by
  obtain ⟨u,v,ne⟩ := last_reset lo hx hz split
  have f := List.all_eq_true.mp delay6 _ (accepted hx u 37 (by decide) (by omega))
  rw [none66 ax,Bool.false_or] at f
  have g := List.all_eq_true.mp f _ (accepted hz v 29 (by decide) (by omega))
  rw [none66 az,Bool.false_or,decide_eq_true_eq] at g
  simp only [get (by decide : 6<37),get (by decide : 6<29),
    show r-6+6=r by omega] at g
  obtain ⟨a,b⟩ := g ne
  have eq (i : Nat) (l : d≤r-6+i) (h : i<29) :
      bit (trace (iter F (r-6) x) 37) (i+8)=bit (trace (iter F (r-6) z) 29) i := by
    rw [get (by omega),get h,matching m _ _ l]
  cases e : readBit x r with
  | false =>
    have bound : r+19≤d := by
      apply Classical.byContradiction
      intro bad
      exact a e ⟨eq 24 (by omega) (by decide),eq 26 (by omega) (by decide),eq 28 (by omega) (by decide)⟩
    exact ⟨by omega,fun _ => bound⟩
  | true =>
    have bound : r+11≤d := by
      apply Classical.byContradiction
      intro bad
      exact b e (eq 16 (by omega) (by decide))
    exact ⟨bound,by simp⟩

private theorem faceCheck : (acceptedWords 19).all (fun a => (acceptedWords 11).all fun b =>
    decide (bit a 6 ≠ bit b 6 → bit a 14=bit b 6 → bit a 18=bit b 10 →
      bit a 6=false ∧ bit a 12=false ∧ bit a 18=false ∧ bit b 6=true)) = true := by decide +kernel

theorem forced_face {x z r d : Nat} (lo : 12≤r) (hx : SurvivesTo x (r+31)) (hz : SurvivesTo z (r+23))
    (split : SplitAt x z r) (m : meet8 x z d) (early : d≤r) :
    Three x 6 6 6 (r-6) ∧ gap z (r-6)=10 := by
  obtain ⟨u,v,ne⟩ := last_reset lo hx hz split
  have f := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp faceCheck _
    (accepted hx u 19 (by decide) (by omega))) _ (accepted hz v 11 (by decide) (by omega)))
  have eq (i : Nat) (l : d≤r-6+i) (h : i<11) :
      bit (trace (iter F (r-6) x) 19) (i+8)=bit (trace (iter F (r-6) z) 11) i := by
    rw [get (by omega),get h,matching m _ _ l]
  have diff : bit (trace (iter F (r-6) x) 19) 6 ≠ bit (trace (iter F (r-6) z) 11) 6 := by
    rw [get (by decide),get (by decide),show r-6+6=r by omega]; exact ne
  obtain ⟨a,b,c,e⟩ := f diff (eq 6 (by omega) (by decide)) (eq 10 (by omega) (by decide))
  rw [get (by decide)] at a b c e
  simp [Three,MixedClock.advance,gap,a,b,c,e,show r-6+6+6=r-6+12 by omega,
    show r-6+12+6=r-6+18 by omega]

#print axioms forced_face
#print axioms delayed_merge

private theorem tenCheck : (acceptedWords 25).all (fun a => (acceptedWords 17).all fun b =>
    decide (bit a 6=true → bit b 6=false → bit a 20=bit b 12 → bit a 24=bit b 16 →
      bit a 16=true)) = true := by decide +kernel

/-- For the reverse orientation, a merge before r+7 forces two tens. -/
theorem reverse_tens {x z r d : Nat} (lo : 12≤r) (hx : SurvivesTo x (r+31)) (hz : SurvivesTo z (r+23))
    (split : SplitAt x z r) (m : meet8 x z d) (early : d≤r+6) (side : readBit x r=true) :
    Double x 10 (r-6) := by
  obtain ⟨u,v,ne⟩ := last_reset lo hx hz split
  have f := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tenCheck _
    (accepted hx u 25 (by decide) (by omega))) _ (accepted hz v 17 (by decide) (by omega)))
  have eq (i : Nat) (l : d≤r-6+i) (h : i<17) :
      bit (trace (iter F (r-6) x) 25) (i+8)=bit (trace (iter F (r-6) z) 17) i := by
    rw [get (by omega),get h,matching m _ _ l]
  have other : readBit z r=false := by cases h : readBit z r <;> simp_all
  have a := f (by rw [get (by decide),show r-6+6=r by omega]; exact side)
    (by rw [get (by decide),show r-6+6=r by omega]; exact other)
    (eq 12 (by omega) (by decide)) (eq 16 (by omega) (by decide))
  rw [get (by decide)] at a
  simp [Double,MixedClock.advance,gap,show r-6+6=r by omega,side,
    show r-6+10+6=r-6+16 by omega,a]

theorem no_short_link {x z r d : Nat} (lo : 104≤r) (hx : SurvivesTo x (r+31)) (hz : SurvivesTo z (r+23))
    (split : SplitAt x z r) (m : meet8 x z d) (ax : After x 6 98) (az : After z 6 98) :
    r+11≤d := by
  exact (delayed_merge (by omega) hx hz split m
    (fun i h _ => ax i (by omega)) (fun i h _ => az i (by omega))).1

/-- The finite rejection test alone rules out an earlier link. -/
theorem finite_delay {x z r d H : Nat} (lo : 104≤r) (time : r+35≤H)
    (hx : ¬Reject x 6 H) (hz : ¬Reject z 6 H) (split : SplitAt x z r) (m : meet8 x z d) :
    r+11≤d ∧ (readBit x r=false → r+19≤d) := by
  have live {y : Nat} (ok : ¬Reject y 6 H) : SurvivesTo y H :=
    Classical.byContradiction (fun h => ok (Or.inl h))
  apply delayed_merge (by omega) (survivesTo_mono (by omega) (live hx))
      (survivesTo_mono (by omega) (live hz)) split m
  · exact fun i l h z e => hx (Or.inr ⟨i,by omega,by omega,z,e⟩)
  · exact fun i l h z e => hz (Or.inr ⟨i,by omega,by omega,z,e⟩)

/-- Even when the first reset precedes 98, the forced second and third
six-tick gaps begin at r and so are covered by the rejection test. -/
theorem all_final_positions {x z r d H : Nat} (lo : 98≤r) (time : r+31≤H)
    (hx : ¬Reject x 6 H) (hz : SurvivesTo z H) (split : SplitAt x z r) (m : meet8 x z d) :
    r+1≤d := by
  have live : SurvivesTo x H := Classical.byContradiction (fun h => hx (Or.inl h))
  apply Classical.byContradiction
  intro bad
  have l : 12≤r := by omega
  have u := survivesTo_mono (show r+31≤H from time) live
  have v := survivesTo_mono (show r+23≤H by omega) hz
  obtain ⟨⟨a,b,c⟩,_⟩ := forced_face l u v split m (by omega)
  have e : MixedClock.advance x (r-6)=r := by rw [MixedClock.advance,a]; omega
  have z₀ := (last_reset l u v split).1
  have z₁ := reset (survivesTo_mono (by omega) live) z₀
  change readBit x (MixedClock.advance x (r-6))=false at z₁
  rw [e] at z₁ b c
  exact hx (Or.inr ⟨r,lo,by omega,z₁,b,c⟩)

#print axioms all_final_positions
#print axioms finite_delay
#print axioms reverse_tens
#print axioms no_short_link
end Frame80
