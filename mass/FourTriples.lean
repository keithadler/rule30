import DirectedTriple
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent HeadBand
namespace MixedClock

def Often (y : Nat) (P : Nat → Prop) := ∀ s, ∃ t, s≤t ∧ readBit y t=false ∧ P t

def Double (y a t : Nat) := gap y t=a ∧ gap y (advance y t)=a

def Three (y a b c t : Nat) :=
  gap y t=a ∧ gap y (advance y t)=b ∧ gap y (advance y (advance y t))=c

def AllFour (y : Nat) :=
  Often y (Three y 6 6 10) ∧ Often y (Three y 10 6 6) ∧
  Often y (Three y 10 10 6) ∧ Often y (Three y 6 10 10)

def Avoid (y a : Nat) := ∀ t, readBit y t=false → ¬Double y a t

private theorem steps {y t : Nat} (live : Immortal y) (r : readBit y t=false) :
    t<advance y t ∧ readBit y (advance y t)=false := by
  refine ⟨?_,reset (live _) r⟩
  unfold advance gap
  split <;> omega

private theorem between {y : Nat} (live : Immortal y) (P : Nat → Prop)
    {u v : Nat} (m : u≤v) (r : readBit y u=false) (a : P u)
    (z : readBit y v=false) (b : ¬P v) :
    ∃ j, u≤j ∧ j<v ∧ readBit y j=false ∧ P j ∧ ¬P (advance y j) := by
  suffices go : ∀ n t, v=t+n → u≤t → readBit y t=false → P t →
      ∃ j, u≤j ∧ j<v ∧ readBit y j=false ∧ P j ∧ ¬P (advance y j) from
    go (v-u) u (by omega) (by omega) r a
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t eq lo h p
    by_cases e : P (advance y t)
    · obtain ⟨lt,next⟩ := steps live h
      have le : advance y t ≤ v := by
        by_cases w : t=v
        · exact False.elim (b (w ▸ p))
        apply Classical.byContradiction
        intro bad
        unfold advance at bad
        have k := gap_spec (live _) h (v-t) (by omega)
        rw [show t+(v-t)=v by omega,z,decide_eq_true (by omega : 0<v-t ∧ v-t<gap y t)] at k
        contradiction
      exact ih (v-advance y t) (by omega) _ (by omega) (by omega) next e
    · have ne : t≠v := by intro w; subst t; exact b p
      exact ⟨t,lo,by omega,h,p,e⟩

private theorem boundary {y : Nat} (live : Immortal y) (P : Nat → Prop)
    (on : Often y P) (off : Often y (fun t => ¬P t)) :
    Often y (fun t => P t ∧ ¬P (advance y t)) := by
  intro s
  obtain ⟨u,l,r,a⟩ := on s
  obtain ⟨v,m,z,b⟩ := off u
  obtain ⟨j,lo,_,h,p,e⟩ := between live P m r a z b
  exact ⟨j,by omega,h,p,e⟩

private theorem other {y : Nat} (live : Immortal y) (a : Nat) :
    Often y (fun t => ¬Double y a t) := by
  intro s
  obtain ⟨⟨j,l,_,r,n⟩,_⟩ := window (nonzero live) (s:=s+5163) (by omega) (live _)
  refine ⟨j,by omega,r,?_⟩
  rintro ⟨p,q⟩
  exact (of_decide_eq_false n) (q.trans p.symm)

theorem flanks {y a b : Nat} (live : Immortal y) (ab : (a=6 ∧ b=10) ∨ (a=10 ∧ b=6)) :
    Often y (Double y a) ↔ Often y (Three y a a b) ∧ Often y (Three y b a a) := by
  constructor
  · intro hit
    have vals (t : Nat) : gap y t=6 ∨ gap y t=10 := by unfold gap; split <;> simp
    constructor
    · intro s
      obtain ⟨t,l,r,⟨p,q⟩,n⟩ := boundary live _ hit (other live a) s
      have ne : gap y (advance y (advance y t)) ≠ a := fun e => n ⟨q,e⟩
      have g := vals (advance y (advance y t))
      exact ⟨t,l,r,p,q,by omega⟩
    · intro s
      have twice : Often y (fun t => ¬¬Double y a t) := by simpa using hit
      obtain ⟨t,l,r,n,h⟩ := boundary live _ (other live a) twice s
      obtain ⟨p,q⟩ := Classical.byContradiction h
      have ne : gap y t ≠ a := fun e => n ⟨e,p⟩
      have g := vals t
      exact ⟨t,l,r,by omega,p,q⟩
  · intro h s
    obtain ⟨t,l,r,p,q,_⟩ := h.1 s
    exact ⟨t,l,r,p,q⟩

theorem four_iff {y : Nat} (live : Immortal y) :
    AllFour y ↔ Often y (Double y 6) ∧ Often y (Double y 10) := by
  rw [flanks (b:=10) live (by decide),flanks (a:=10) (b:=6) live (by decide)]
  unfold AllFour
  simp only [and_assoc]

/-- Every infinite survivor has both flanks of at least one repeated gap. -/
theorem paired {y : Nat} (live : Immortal y) :
    (Often y (Three y 6 6 10) ∧ Often y (Three y 10 6 6)) ∨
    (Often y (Three y 10 10 6) ∧ Often y (Three y 6 10 10)) := by
  rw [← flanks live (by decide),← flanks live (by decide)]
  by_cases h : Often y (Double y 6)
  · exact Or.inl h
  right
  unfold Often at h
  obtain ⟨s,miss⟩ := Classical.not_forall.mp h
  intro n
  obtain ⟨_,⟨t,l,_,r,a⟩⟩ := window (nonzero live) (s:=s+n+5163) (by omega) (live _)
  have e : gap y (advance y t)=gap y t := of_decide_eq_true a
  have g : gap y t=6 ∨ gap y t=10 := by unfold gap; split <;> simp
  rcases g with g|g
  · exact False.elim (miss ⟨t,by omega,r,g,e.trans g⟩)
  exact ⟨t,by omega,r,g,e.trans g⟩

theorem transfer {y t : Nat} (live : Immortal y) (z : readBit y t=false) :
    Immortal (iter F t y) := by
  have even : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have bad := odd_read (h:=t) (by omega) (live _)
    rw [z] at bad
    contradiction
  intro h
  have ok := survivesTo_shift_at_even_zero y (t/2) h (live _)
  rw [show 2*(t/2)=t by omega] at ok
  exact (ok z).1

theorem shift_gap (y t i : Nat) : gap (iter F t y) i=gap y (t+i) := by
  unfold gap readBit
  rw [← iter_F_add,Nat.add_assoc]

theorem shift_double (y t a i : Nat) :
    Double (iter F t y) a i ↔ Double y a (t+i) := by
  simp only [Double,advance,shift_gap,Nat.add_assoc]

def SparseStart (x a b : Nat) :=
  Immortal x ∧ Avoid x a ∧ Three x b b a 0 ∧ gap x (b+b+a)=b

theorem sparse_windows {y a b : Nat} (live : Immortal y)
    (ab : (a=6 ∧ b=10) ∨ (a=10 ∧ b=6)) (miss : ¬Often y (Double y a)) :
    ∃ M, ∀ N, M≤N → ∃ x q, N≤q ∧ q<4*N+873 ∧ x >>> q ∈ History.s1200 ∧ SparseStart x a b := by
  unfold Often at miss
  obtain ⟨s,no⟩ := Classical.not_forall.mp miss
  refine ⟨s+y.log2+5163,?_⟩
  intro N big
  let start := N+1199-y.log2
  have size : start+y.log2=N+1199 := by unfold start; omega
  obtain ⟨_,⟨v,l₁,h₁,r,p⟩⟩ := window (nonzero live) (s:=start) (by omega) (live _)
  obtain ⟨⟨w,l₂,h₂,z₂,m⟩,_⟩ := window (nonzero live) (s:=v) (by omega) (live _)
  have vals (j : Nat) : gap y j=6 ∨ gap y j=10 := by unfold gap; split <;> simp
  have same : gap y (advance y v)=gap y v := of_decide_eq_true p
  have ne : gap y v ≠ a := fun e => no ⟨v,by omega,r,e,same.trans e⟩
  have vb : gap y v=b := by have f := vals v; omega
  have off : ¬Double y b w := fun d => of_decide_eq_false m (d.2.trans d.1.symm)
  obtain ⟨t,l,h,z,⟨first,second⟩,n⟩ := between live (Double y b) l₂ r
    ⟨vb,same.trans vb⟩ z₂ off
  have u : Three y b b a t := by
    have diff : gap y (advance y (advance y t)) ≠ b := fun e => n ⟨second,e⟩
    have f := vals (advance y (advance y t))
    exact ⟨first,second,by omega⟩
  let x := iter F t y
  have perm : Immortal x := transfer live z
  have avoid : Avoid x a := by
    intro i r d
    unfold x readBit at r
    rw [← iter_F_add] at r
    exact no ⟨t+i,by omega,r,(shift_double _ _ _ _).mp d⟩
  have tr : Three x b b a 0 := by
    simpa only [x,Three,advance,shift_gap,Nat.add_zero,Nat.zero_add,Nat.add_assoc] using u
  have first := tr.1
  have second : gap x b=b := by simpa [advance,first] using tr.2.1
  have third : gap x (b+b)=a := by simpa [advance,first,second] using tr.2.2
  have zero : readBit x 0=false := z
  have r := (steps perm (steps perm zero).2).2
  simp only [advance,first,Nat.zero_add,second] at r
  have ne : gap x (b+b+a) ≠ a := by
    intro h
    exact avoid _ r ⟨third,by rw [advance,third]; exact h⟩
  have g : gap x (b+b+a)=6 ∨ gap x (b+b+a)=10 := by unfold gap; split <;> simp
  exact ⟨x,y.log2+t-1199,by omega,by omega,History.g1200.2 y (nonzero live) t _ (by omega)
    (by omega),perm,avoid,tr,by omega⟩

def bits (a : Nat) := if a=6 then 37 else 29
def suffix (a : Nat) := if a=6 then 0x2b06c8156 else 0x1fb17116

abbrev marker (x a b : Nat) := readBit x b=false ∧ readBit x (b+b)=false ∧
  readBit x (b+b+a)=false ∧ readBit x (b+b+a+b)=false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem unique {a b : Nat} (ab : (a=6 ∧ b=10) ∨ (a=10 ∧ b=6)) :
    (survivingSeeds (bits a)).all (fun x => decide (marker x a b → x=suffix a)) = true := by
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem low {x a b : Nat} (ab : (a=6 ∧ b=10) ∨ (a=10 ∧ b=6))
    (s : SparseStart x a b) : x % 2^(bits a) = suffix a := by
  obtain ⟨perm,_,tr,last⟩ := s
  have zero : readBit x 0=false := by
    have h := perm 1
    change (!readBit x 0 && true) = true at h
    simpa using h
  have first := tr.1
  have second : gap x b=b := by simpa [advance,first] using tr.2.1
  have third : gap x (b+b)=a := by simpa [advance,first,second] using tr.2.2
  have z₁ := reset (perm _) zero
  rw [first,Nat.zero_add] at z₁
  have z₂ := reset (perm _) z₁
  rw [second] at z₂
  have z₃ := reset (perm _) z₂
  rw [third] at z₃
  have z₄ := reset (perm _) z₃
  rw [last] at z₄
  have size : bits a=b+b+a+b+1 := by rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have keep (i : Nat) (h : i<bits a) : readBit (x%2^(bits a)) i=readBit x i :=
    Repeat84.read_congr (Nat.mod_mod _ _) i h
  have mem := (mem_survivingSeeds_iff_and_survivesTo_iff (bits a) x).2.mp (perm _)
  apply of_decide_eq_true (List.all_eq_true.mp (unique ab) _ mem)
  exact ⟨(keep _ (by omega)).trans z₁,(keep _ (by omega)).trans z₂,
    (keep _ (by omega)).trans z₃,(keep _ (by omega)).trans z₄⟩

/-- A finite observation can refute either survival or avoidance. -/
def Reject (x a H : Nat) := ¬SurvivesTo x H ∨
  ∃ t, 98≤t ∧ t+16<H ∧ readBit x t=false ∧ Double x a t

def Pass (a N H : Nat) := ∀ q, N≤q → q<4*N+873 → ∀ x,
  x >>> q ∈ History.s1200 → x%2^(bits a)=suffix a → Reject x a H

def ArbitrarilyClear (a : Nat) := ∀ M, ∃ N H, M≤N ∧ Pass a N H

private theorem reject_mono {x a H K : Nat} (le : H≤K) (r : Reject x a H) :
    Reject x a K := by
  rcases r with n|⟨t,l,i,p,d⟩
  · exact Or.inl (fun s => n (survivesTo_mono le s))
  exact Or.inr ⟨t,l,by omega,p,d⟩

private theorem finite_clear {a : Nat}
    (all : ∀ y, Immortal y → Often y (Double y a)) (m : Nat) :
    ∃ H, ∀ x, x<m → Reject x a H := by
  induction m with
  | zero => exact ⟨0,fun x h => by omega⟩
  | succ m ih =>
    obtain ⟨h,prev⟩ := ih
    have next : ∃ H, Reject m a H := by
      by_cases live : Immortal m
      · obtain ⟨t,l,z,d⟩ := all m live 98
        exact ⟨t+17,Or.inr ⟨t,l,by omega,z,d⟩⟩
      obtain ⟨H,bad⟩ := Classical.not_forall.mp live
      exact ⟨H,Or.inl bad⟩
    obtain ⟨k,new⟩ := next
    refine ⟨max h k,?_⟩
    intro x lt
    by_cases e : x=m
    · subst x; exact reject_mono (Nat.le_max_right _ _) new
    exact reject_mono (Nat.le_max_left _ _) (prev x (by omega))

set_option exponentiation.threshold 2048 in
theorem clear_iff {a b : Nat} (ab : (a=6 ∧ b=10) ∨ (a=10 ∧ b=6)) :
    ArbitrarilyClear a ↔ ∀ y, Immortal y → Often y (Double y a) := by
  constructor
  · intro clear y live
    apply Classical.byContradiction
    intro miss
    obtain ⟨M,win⟩ := sparse_windows live ab miss
    obtain ⟨N,H,l,test⟩ := clear M
    obtain ⟨x,q,lo,hi,head,start⟩ := win N l
    rcases test q lo hi x head (low ab start) with bad|⟨t,_,_,r,d⟩
    · exact bad (start.1 H)
    exact start.2.1 t r d
  intro all N
  obtain ⟨H,f⟩ := finite_clear all (2^(4*N+2073))
  refine ⟨N,H,by omega,?_⟩
  intro q _ hi x head _
  have check : History.s1200.all (fun u => decide (u<2^1200)) = true := by decide +kernel
  have top : x >>> q < 2^1200 := of_decide_eq_true (List.all_eq_true.mp check _ head)
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<2)),
    ← Nat.pow_add] at top
  exact f x (Nat.lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) (by omega)))

theorem recurrence_iff :
    (∀ y, Immortal y → AllFour y) ↔ ArbitrarilyClear 6 ∧ ArbitrarilyClear 10 := by
  rw [clear_iff (a:=6) (b:=10) (by decide),clear_iff (a:=10) (b:=6) (by decide)]
  exact ⟨fun h => ⟨fun y s => ((four_iff s).mp (h y s)).1,
    fun y s => ((four_iff s).mp (h y s)).2⟩,
    fun h y s => (four_iff s).mpr ⟨h.1 y s,h.2 y s⟩⟩

#print axioms paired
#print axioms four_iff
#print axioms sparse_windows
#print axioms low
#print axioms recurrence_iff
end MixedClock

namespace MixedClock
open Frame80

/-- Recurrence alone still leaves a possible infinite survivor exhibiting all four
triples. Only the restricted rows from the two-head reduction need be checked
in that remaining case. -/
def NoRecurrentResidual := ∀ k h y, 257≤k → h∈reps → Residual k h y →
  ResetConditions k y → AllFour y → ¬Immortal y

theorem mass_split : MassDiverges ↔
    ArbitrarilyClear 6 ∧ ArbitrarilyClear 10 ∧ NoRecurrentResidual := by
  constructor
  · intro mass
    have dead (y : Nat) (live : Immortal y) : False := by
      obtain ⟨n,fail⟩ := finite_seeds_terminate_iff_mass_diverges.mpr mass y
      exact fail (live n)
    have h := recurrence_iff.mp (fun y s => False.elim (dead y s))
    exact ⟨h.1,h.2,fun _ _ y _ _ _ _ _ => dead y⟩
  · rintro ⟨short,long,remaining⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨k,h,y,wide,head,row,cond,live⟩ := combined_failure.mp bad
    exact remaining k h y wide head row cond (recurrence_iff.mpr ⟨short,long⟩ y live) live

#print axioms mass_split
end MixedClock

namespace MixedClock
open Frame80

/-- Use four nearby indices to meet a representative head. -/
def ScreenAt (a n H : Nat) :=
  ∀ d, d≤6 → d%2=0 → ∀ h ∈ reps, ∀ x, PhaseStep.Row (n+d) h x → Reject x a H

def Screens (a : Nat) := ∀ p, p≤1 → ∀ M, ∃ n H, M≤n ∧ n%2=p ∧ ScreenAt a n H

theorem screen_hit {y n a H : Nat} (live : Immortal y) (big : y.log2+5173≤n)
    (par : n%2=y.log2%2) (test : ScreenAt a n H) :
    ∃ t, n-y.log2+98≤t ∧ t<n-y.log2+H ∧ readBit y t=false ∧ Double y a t := by
  obtain ⟨d,l,e,m⟩ := Frame80.align (nonzero live) (show y.log2+324≤n by omega)
  obtain ⟨x,nz,k,head,low,surv,sync⟩ := Frame80.synchronized (nonzero live)
    (show y.log2+5173≤n+d by omega) (by omega) (show code ∈ Odd80.codes by decide +kernel)
    (live (n+d-y.log2+max 99 H))
  have row : PhaseStep.Row (n+d) (headAt y (n+d)) x :=
    ⟨by rw [← k]; exact Nat.lt_log2_self,nz,k,low,head⟩
  rcases test d l e _ m x row with bad|⟨t,lo,hi,r,w⟩
  · exact False.elim (bad surv)
  let j := n+d-y.log2+98
  have g : Double (iter F 98 x) a (t-98) :=
    (shift_double _ _ _ _).mpr (by rw [Nat.add_sub_of_le lo]; exact w)
  have z : readBit (iter F 98 x) (t-98)=false := by
    unfold readBit
    rw [← iter_F_add,Nat.add_sub_of_le lo]; exact r
  rw [sync] at g z
  refine ⟨j+(t-98),by unfold j; omega,by unfold j; omega,?_,(shift_double _ _ _ _).mp g⟩
  unfold readBit at z
  rw [← iter_F_add] at z
  exact z

theorem screens_iff (a : Nat) : Screens a ↔ ∀ y, Immortal y → Often y (Double y a) := by
  constructor
  · intro screens y live s
    obtain ⟨n,H,l,p,test⟩ := screens (y.log2%2) (by omega) (s+y.log2+5173)
    obtain ⟨t,b,_,r,w⟩ := screen_hit live (by omega) p test
    exact ⟨t,by omega,r,w⟩
  intro all p hp M
  let n := 2*M+p
  obtain ⟨H,f⟩ := finite_clear all (2^(n+7))
  refine ⟨n,H,by unfold n; omega,by unfold n; omega,?_⟩
  intro d h _ _ _ x row
  exact f x (Nat.lt_of_lt_of_le row.1 (Nat.pow_le_pow_right (by decide) (by omega)))

theorem four_screens :
    (∀ y, Immortal y → AllFour y) ↔ Screens 6 ∧ Screens 10 := by
  rw [screens_iff,screens_iff]
  exact ⟨fun h => ⟨fun y s => ((four_iff s).mp (h y s)).1,
    fun y s => ((four_iff s).mp (h y s)).2⟩,
    fun h y s => (four_iff s).mpr ⟨h.1 y s,h.2 y s⟩⟩

#print axioms screen_hit
#print axioms four_screens
end MixedClock
