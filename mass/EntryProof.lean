import HeadEntry
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 MassFrontier MixedClock
namespace HeadEntry
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem reduce (t i : Nat) : phase (phase t+i)=phase (t+i) := by
  unfold phase; split
  · rfl
  split <;> split <;> omega

theorem phase_bound (t : Nat) : phase t<120 := by unfold phase;split <;> omega

theorem length (z n : Nat) : (word z n).length=n := by simp [word]

theorem snoc (z n : Nat) : word z (n+1)=word z n++[obs z n] := by
  simp [word,List.range_succ]

theorem step_finish {w : List Bool} (n : w≠[]) (b : Bool) :
    finish (w++[b]) = (finish w).bind (fun p => acceptFinal p.1 p.2 [b]) := by
  cases w with
  | nil => contradiction
  | cons a w =>
    cases a
    · simp only [List.cons_append,finish,acceptFinal_append]
      cases acceptFinal true 0 w with
      | none => rfl
      | some p => cases p; rfl
    · rfl

theorem periodic {z : Nat} (ok : check z=true) (n : Nat) :
    finish (word z (105+n)) = finish (word z (121+n)) := by
  induction n with
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1.2
  | succ n ih =>
    have e : obs z (105+n)=obs z (121+n) := by
      unfold obs; congr 1; unfold phase; split <;> split <;> omega
    rw [← Nat.add_assoc,← Nat.add_assoc 121,snoc,snoc z (121+n),
      step_finish (by intro h; have := length z (105+n);rw [h] at this;simp at this; omega),
      step_finish (by intro h; have := length z (121+n);rw [h] at this;simp at this; omega),ih,e]

theorem safe {z : Nat} (ok : check z=true) (n : Nat) :
    accept (word z n)=true := by
  have loop (j : Nat) : (finish (word z (105+16*j))).isSome=true := by
    induction j with
    | zero =>
      simp only [check,Bool.and_eq_true] at ok
      exact ok.1.1.2
    | succ j ih =>
      rw [show 105+16*(j+1)=121+16*j by omega,← periodic ok]; exact ih
  have f (w : List Bool) (h : (finish w).isSome=true) : accept w=true := by
    cases w with
    | nil => rfl
    | cons a w =>
      cases a
      · exact (acceptFinal_isSome_eq_acceptRest _ _ _).symm.trans h
      · contradiction
  have down (j : Nat) : accept (word z (n+j))=true → accept (word z n)=true := by
    induction j with
    | zero => exact id
    | succ j ih =>
      rw [← Nat.add_assoc,snoc]
      exact fun h => ih (accept_append_left _ _ h)
  apply down (105+16*n-n)
  rw [show n+(105+16*n-n)=105+16*n by omega]
  exact f _ (loop n)

theorem observation {x z n : Nat} (e : trace x n=word z n) {i : Nat} (h : i<n) :
    readBit x i=obs z i := by
  have g := trace_getElem x n i h
  simp only [e,word,List.getElem_map,List.getElem_range] at g
  exact g.symm

theorem copy {z x n : Nat} (ok : check z=true) (e : trace x n=word z n) :
    ∀ j, 600≤j → Agree x (n-1) 325 j := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have cert := ok.1.1.1.1.2
  have tr := ok.1.1.1.1.1.2
  have pair (t : Nat) (h : t+927≤n) :
      (iter F t x).testBit 600 = (iter F t x).testBit 925 ∧
      (iter F t x).testBit 601 = (iter F t x).testBit 926 := by
    let r := phase t
    have hr : r<120 := phase_bound _
    have m : iter F t x % 2^927 = iter F r z % 2^927 := by
      apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
      apply List.ext_getElem
      · rw [trace_length,trace_length]
      intro i hi _
      rw [trace_length] at hi
      rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi,← iter_F_add,← iter_F_add]
      change readBit x (t+i)=readBit z (r+i)
      rw [observation e (by omega),observation tr (by omega)]
      unfold obs r
      rw [reduce]
    have eq (i : Nat) (hi : i<927) :
        (iter F t x).testBit i = (iter F r z).testBit i := by
      have f := congrArg (fun u : Nat => u.testBit i) m
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using f
    have a := List.all_eq_true.mp cert r (List.mem_range.mpr hr)
    simp only [Bool.and_eq_true,beq_iff_eq] at a
    rw [eq 600 (by decide),eq 925 (by decide),eq 601 (by decide),eq 926 (by decide)]
    exact a
  have go (i : Nat) : Agree x (n-1) 325 (600+i) ∧ Agree x (n-1) 325 (600+i+1) := by
    induction i with
    | zero => exact ⟨fun t h => (pair t (by omega)).1,fun t h => (pair t (by omega)).2⟩
    | succ i ih => exact ⟨ih.2,extend ih.1 ih.2⟩
  intro j hj
  have f := (go (j-600)).1
  rw [Nat.add_sub_of_le hj] at f
  exact f

theorem noPair {a z n x : Nat} (ok : check z=true) (e : trace x n=word z n)
    (side : a=6 ∨ a=10) : ¬Reject x a n := by
  rintro (bad|⟨t,l,h,r,f,g⟩)
  · apply bad; rw [SurvivesTo,e]; exact safe ok n
  have c : clean z a=true := by
    simp only [check,Bool.and_eq_true] at ok
    rcases side with rfl|rfl
    · exact ok.1.2
    exact ok.2
  have bit (i : Nat) (le : i+6<n) (s : gap x i=a) : obs z (i+6)=decide (a=10) := by
    rw [← observation e le]
    unfold gap at s
    split at s
    · rename_i eq; simp [eq,← s]
    rename_i eq; simp [eq,← s]
  rw [MixedClock.advance,f] at g
  have u := phase_bound t
  have v : 98≤phase t := by unfold phase; split <;> omega
  have test := of_decide_eq_true (List.all_eq_true.mp c (phase t-98) (List.mem_range.mpr (by omega)))
  have tr (i : Nat) : obs z (phase t+i)=obs z (t+i) := by unfold obs; rw [reduce]
  rw [Nat.add_sub_of_le v, Nat.add_assoc (phase t) a, tr 6,tr (a+6),← Nat.add_assoc] at test
  have b : obs z (phase t)=false := by
    simpa using (tr 0).trans (by simpa using (observation e (i:=t) (by omega)).symm.trans r)
  exact test b (bit t (by omega) f) (bit (t+a) (by omega) g)

theorem crop {z x n j : Nat} (e : trace x n=word z n) (l : j≤n) :
    trace x j=word z j := by
  apply List.ext_getElem
  · rw [trace_length,length]
  intro i h _
  rw [trace_length] at h
  rw [trace_getElem _ _ _ h]
  simpa only [word,List.getElem_map,List.getElem_range] using
    (show (iter F i x).testBit 0 = obs z i from observation e (by omega))

theorem periodicBit {z x n : Nat} (ok : check z=true) (e : trace x n=word z n)
    (j : Nat) (lo : 600≤j) (hi : j+1<n) :
    x.testBit j=z.testBit (600+(j-600)%325) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases small : j<925
    · rw [Nat.mod_eq_of_lt (show j-600<325 by omega),Nat.add_sub_of_le lo]
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      have a : trace x (j+1) = trace z (j+1) :=
        (crop e (by omega)).trans (crop ok.1.1.1.1.1.2 (by omega)).symm
      exact (antidiag_and_bits_eq_of_trace_eq _ _ _ a j (by omega)).2
    have g := copy ok e (j-325) (by omega) 0 (by omega)
    rw [Nat.sub_add_cancel (by omega : 325≤j)] at g
    have a := ih (j-325) (by omega) (by omega) (by omega)
    rw [show (j-325-600)%325=(j-600)%325 by omega] at a
    exact g.symm.trans a

private theorem choose (x q : Nat) (bit : x.testBit q=false) :
    ∃ h ∈ reps, (x >>> q)%4=h%4 := by
  have f : (x >>> q).testBit 0=false := by rw [Nat.testBit_shiftRight,Nat.add_zero,bit]
  rw [Nat.testBit_zero] at f
  simp only [decide_eq_false_iff_not] at f
  by_cases a : (x >>> q)%4=2
  · exact ⟨992145261121046494135603373358,by decide,a⟩
  exact ⟨1101337690433202424432760815348,by decide,
    by change (x >>> q)%4=0; omega⟩

/-- A template with zero at the first head bit can use one of the two
heads to preserve two additional observations. -/
theorem realize {q z : Nat} (large : 600≤q) (ok : check z=true)
    (bit : z.testBit (600+(q-600)%325)=false) :
    ∃ h ∈ reps, ∃ y, PhaseStep.Row (q+99) h y ∧
        ¬Reject y 6 (q+2) ∧ ¬Reject y 10 (q+2) := by
  obtain ⟨x,e⟩ : ∃ x, trace x (q+2) = word z (q+2) := by
    have f := (seedOfTrace_spec (word z (q+2))).2
    rw [length] at f
    exact ⟨_,f⟩
  have zero := (periodicBit ok e q large (by omega)).trans bit
  obtain ⟨h,mem,m⟩ := choose x q zero
  let y := Repeat84.join q (x%2^q) h
  have low : x%2^(q+2)=y%2^(q+2) := by
    have a := Repeat84.join_congr (x%2^q) (x >>> q) h q 2 m
    rw [← Repeat84.split] at a
    exact a
  have tr : trace y (q+2)=word z (q+2) :=
    ((trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr low.symm).trans e
  refine ⟨h,mem,y,?_,noPair ok tr (Or.inl rfl),noPair ok tr (Or.inr rfl)⟩
  have bounds : 2^99≤h ∧ h<2^100 := by
    simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide +kernel
  have l : 2^(q+99)≤y := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ bounds.1) (Nat.le_add_left _ _)
  have nz : y≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) l)
  have small : x%2^q<2^q := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hi : y<2^(q+99+1) := by
    rw [show q+99+1=q+100 by omega]
    exact Repeat84.join_lt small bounds.2
  refine ⟨hi,nz,(Nat.log2_eq_iff nz).mpr ⟨l,hi⟩,?_,?_⟩
  · simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have same : trace y 80=trace z 80 :=
      (crop tr (by omega)).trans (crop ok.1.1.1.1.1.2 (by decide)).symm
    exact ((trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp same).trans
      ok.1.1.1.1.1.1
  · rw [Nat.add_sub_cancel]
    exact Repeat84.drop _ _ _ small

theorem every_width {q : Nat} (lo : 600≤q) :
    ∃ h ∈ reps, ∃ y, PhaseStep.Row (q+99) h y ∧
        ¬Reject y 6 (q+2) ∧ ¬Reject y 10 (q+2) := by
  obtain ⟨z,h,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover ((q-600)%325)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  exact realize lo (valid h) (by simpa using e)

private theorem mono {x a H K : Nat} (le : H≤K) (r : Reject x a H) : Reject x a K := by
  rcases r with n|⟨t,l,i,p,d⟩
  · exact Or.inl (fun s => n (survivesTo_mono le s))
  exact Or.inr ⟨t,l,by omega,p,d⟩

/-- The last of the four indices has six additional free bits.
Even after two head bits the same row passes both avoidance tests. -/
theorem necessary {a n H : Nat} (side : a=6 ∨ a=10) (large : 693≤n)
    (test : ScreenAt a n H) : n+8 < H+99 := by
  obtain ⟨h,m,y,r,u,v⟩ := every_width (q:=n-93) (by omega)
  rw [show n-93+99=n+6 by omega] at r
  have bad := test 6 (by decide) (by decide) h m y r
  apply Nat.lt_of_not_ge
  intro b
  have f := mono (show H≤n-93+2 by omega) bad
  rcases side with rfl|rfl
  · exact u f
  exact v f

#print axioms every_width
#print axioms necessary
end HeadEntry
