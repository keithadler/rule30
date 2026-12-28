import GapMemory
namespace GapBalance
set_option maxHeartbeats 3000000

def count (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count f i n + f (i+n)

def Balanced (f : Nat → Nat) (B : Nat) :=
  ∀ i j n, i+n≤B → j+n≤B → count f i n ≤ count f j n + 1

def EqAt (f : Nat → Nat) (i j n : Nat) :=
  ∀ a, a<n → f (i+a)=f (j+a)

variable {f : Nat → Nat} {B i j n : Nat}

theorem add (f : Nat → Nat) (i n m : Nat) :
    count f i (n+m)=count f i n+count f (i+n) m := by
  induction m with
  | zero => simp [count]
  | succ m ih => rw [← Nat.add_assoc,count,ih,count,← Nat.add_assoc i,Nat.add_assoc]

def rank (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => rank f i k + count f i (k+1)

theorem width (b : Balanced f B) (l : i+n≤B) (h : j+n≤B) :
    rank f i n ≤ rank f j n+n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    have := ih (by omega) (by omega)
    have := b i j (n+1) l h
    rw [rank,rank];omega

theorem ordered (b : Balanced f B) (l : i+n≤B) (h : j+n≤B)
    {a : Nat} (le : a≤n) (lt : count f i a<count f j a) :
    rank f i n<rank f j n := by
  have mono (k : Nat) (hk : k≤n) : count f i k ≤ count f j k := by
    by_cases e : a≤k
    · have := b (i+a) (j+a) (k-a) (by omega) (by omega)
      rw [show k=a+(k-a) by omega,add,add]; omega
    have := b (j+k) (i+k) (a-k) (by omega) (by omega)
    have x := add f i k (a-k)
    have y := add f j k (a-k)
    rw [show k+(a-k)=a by omega] at x y
    omega
  suffices aux : ∀ k, k≤n → rank f i k ≤ rank f j k ∧
      (a≤k → rank f i k<rank f j k) from (aux n (by omega)).2 le
  intro k
  induction k with
  | zero =>
    have : a≠0 := by intro e;rw [e,count,count] at lt;omega
    simp [rank,this]
  | succ k ih =>
    intro hk
    obtain ⟨u,v⟩ := ih (by omega)
    have := mono _ hk
    rw [rank,rank]
    by_cases e : a=k+1
    · subst a;omega
    omega

theorem rank_eq (b : Balanced f B) (l : i+n≤B) (h : j+n≤B)
    (e : rank f i n=rank f j n) : EqAt f i j n := by
  have same (a : Nat) (ha : a≤n) : count f i a=count f j a := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt fun lt => by have := ordered b h l ha lt; omega
    · exact Nat.le_of_not_gt fun lt => by have := ordered b l h ha lt; omega
  intro a ha
  have := same (a+1) ha
  rw [count,count,same a (by omega)] at this
  omega

theorem collision (b : Balanced f B) (room : 2*n+1≤B) :
    ∃ i j, i<j ∧ j≤n+1 ∧ EqAt f i j n := by
  have minimum (m : Nat) : ∃ k, k≤m ∧ ∀ i, i≤m → rank f k n≤rank f i n := by
    induction m with
    | zero => exact ⟨0,by omega,by intro i hi;rw [show i=0 by omega];omega⟩
    | succ m ih =>
      obtain ⟨k,l,h⟩ := ih
      by_cases e : rank f k n ≤ rank f (m+1) n
      · exact ⟨k,by omega,fun i hi => by
          by_cases a : i=m+1
          · subst i;exact e
          exact h i (by omega)⟩
      exact ⟨m+1,by omega,fun i hi => by
        by_cases a : i=m+1
        · subst i;omega
        have := h i (by omega);omega⟩
  obtain ⟨k,l,h⟩ := minimum (n+1)
  obtain ⟨i,j,lt,le,e⟩ := MixedClock.collide (n+1) (fun i => rank f i n-rank f k n)
    (fun i hi => by have := width (i:=i) (j:=k) (n:=n) b (by omega) (by omega);omega)
  have := h i (by omega)
  have := h j le
  exact ⟨i,j,lt,le,rank_eq b (by omega) (by omega) (by omega)⟩

def Branch (f : Nat → Nat) (B i n : Nat) :=
  i+n<B ∧ ∀ c, c≤1 → ∃ j, j+n<B ∧ EqAt f i j n ∧ f (j+n)=c

theorem counts {i j n : Nat} (e : EqAt f i j n) : count f i n=count f j n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,count,ih (fun a ha => e a (by omega)),e n (by omega)]

theorem unique (b : Balanced f B) (x : Branch f B i n) (y : Branch f B j n) :
    EqAt f i j n := by
  induction n generalizing i j with
  | zero => intro a ha;omega
  | succ n ih =>
    have tail {u : Nat} (z : Branch f B u (n+1)) : Branch f B (u+1) n := by
      refine ⟨by have := z.1;omega,?_⟩
      intro c hc
      obtain ⟨v,l,e,w⟩ := z.2 c hc
      refine ⟨v+1,by omega,?_,by rw [Nat.add_assoc, Nat.add_comm 1];exact w⟩
      intro a ha
      rw [Nat.add_assoc,Nat.add_assoc v]
      exact e _ (by omega)
    have eq := ih (tail x) (tail y)
    have first {u v : Nat} (p : Branch f B u (n+1)) (q : Branch f B v (n+1))
        (same : EqAt f (u+1) (v+1) n) : f u≤f v := by
      obtain ⟨a,l,e,one⟩ := p.2 1 (by decide)
      obtain ⟨d,h,g,zero⟩ := q.2 0 (by decide)
      have z := b a d (n+1+1) (by omega) (by omega)
      rw [count,count.eq_2 f d (n+1),one,zero,← counts e,← counts g,
          Nat.add_comm n 1,add f u 1 n,add f v 1 n,counts same] at z
      simp only [count,Nat.add_zero,Nat.zero_add] at z
      omega
    rintro (_|a) ha
    · exact Nat.le_antisymm (first x y eq) (first y x (fun k hk => (eq k hk).symm))
    rw [show i+a.succ=i+1+a by omega,show j+a.succ=j+1+a by omega]
    exact eq a (by omega)
end GapBalance
