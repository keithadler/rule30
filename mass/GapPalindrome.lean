import UnbalancedGaps
namespace GapBalance
set_option maxHeartbeats 5000000

/-- The same palindromic interior occurs between two tens and between two sixes. -/
def Pair (f : Nat → Nat) (B : Nat) :=
  ∃ i j m, i+m+2≤B ∧ j+m+2≤B ∧ (i+m+2≤j ∨ j+m+2≤i) ∧
    f i=1 ∧ f (i+m+1)=1 ∧ f j=0 ∧ f (j+m+1)=0 ∧
    EqAt f (i+1) (j+1) m ∧ ∀ a, a<m → f (i+1+a)=f (i+1+(m-1-a))

def Bad (f : Nat → Nat) (B n : Nat) :=
  ∃ i j, i+n≤B ∧ j+n≤B ∧ count f j n+1<count f i n

theorem witness {f : Nat → Nat} {B : Nat} (bits : ∀ i, f i≤1)
    (no : ¬Balanced f B) : Pair f B := by
  have any : ∃ n, Bad f B n := by
    apply Classical.byContradiction
    intro none
    apply no
    intro i j n l h
    exact Nat.le_of_not_gt fun e => none ⟨n,i,j,l,h,e⟩
  obtain ⟨n,hn⟩ := any
  suffices go : ∀ n, Bad f B n → Pair f B from go n hn
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bad
    by_cases prev : ∃ k, k<n ∧ Bad f B k
    · obtain ⟨k,l,e⟩ := prev
      exact ih k l e
    have small (u v k : Nat) (l : u+k≤B) (h : v+k≤B) (lt : k<n) :
        count f u k≤count f v k+1 :=
      Nat.le_of_not_gt fun e => prev ⟨k,lt,u,v,l,h,e⟩
    obtain ⟨i,j,l,h,d⟩ := bad
    have bi := bits i
    have bj := bits j
    have big : 2≤n := by
      cases n with
      | zero => simp [count] at d
      | succ n =>
        cases n with
        | zero => simp [count] at d;omega
        | succ n => omega
    have diff (k : Nat) (p : 0<k) (q : k<n) : count f i k=count f j k+1 := by
      have a := small i j k (by omega) (by omega) q
      have c := small (i+k) (j+k) (n-k) (by omega) (by omega) (by omega)
      have x := add f i k (n-k)
      have y := add f j k (n-k)
      rw [show k+(n-k)=n by omega] at x y
      omega
    have first := diff 1 (by decide) (by omega)
    simp only [count,Nat.add_zero,Nat.zero_add] at first
    let m := n-2
    have len : n=m+1+1 := by unfold m;omega
    have last := diff (m+1) (by omega) (by omega)
    have e := d
    rw [len,count,count.eq_2 f i (m+1),← Nat.add_assoc i,← Nat.add_assoc j] at e
    have := bits (i+m+1)
    refine ⟨i,j,m,by omega,by omega,?_,by omega,by omega,by omega,by omega,?_,?_⟩
    · by_cases sep : i+m+2≤j ∨ j+m+2≤i
      · exact sep
      by_cases ord : i≤j
      · have u := add f i (j-i) (n-(j-i))
        have v := add f j (n-(j-i)) (j-i)
        rw [show i+(j-i)=j by omega,show j-i+(n-(j-i))=n by omega] at u
        rw [show n-(j-i)+(j-i)=n by omega] at v
        have := small i (j+(n-(j-i))) (j-i) (by omega) (by omega) (by omega)
        omega
      have u := add f j (i-j) (n-(i-j))
      have v := add f i (n-(i-j)) (i-j)
      rw [show j+(i-j)=i by omega,show i-j+(n-(i-j))=n by omega] at u
      rw [show n-(i-j)+(i-j)=n by omega] at v
      have := small (i+(n-(i-j))) j (i-j) (by omega) (by omega) (by omega)
      omega
    · intro a ha
      have x := diff (a+1) (by omega) (by omega)
      have y := diff (a+1+1) (by omega) (by omega)
      rw [count,count.eq_2 f j (a+1)] at y
      rw [show i+1+a=i+(a+1) by omega,show j+1+a=j+(a+1) by omega]
      omega
    have symm (k : Nat) (p : 0<k) (q : k<n) :
        count f i k=count f (i+(n-k)) k := by
      have a := small i (j+(n-k)) k (by omega) (by omega) q
      have c := small (i+(n-k)) j k (by omega) (by omega) q
      have x := add f i (n-k) k
      have y := add f j (n-k) k
      rw [Nat.sub_add_cancel (by omega : k≤n)] at x y
      have := diff k p q
      have := diff (n-k) (by omega) (by omega)
      omega
    intro a ha
    have x := symm (a+1) (by omega) (by omega)
    have y := symm (a+1+1) (by omega) (by omega)
    rw [count,Nat.add_comm (a+1) 1,add f (i+(n-(1+(a+1)))) 1 (a+1)] at y
    simp only [count.eq_2 _ _ 0,count.eq_1,Nat.add_zero,Nat.zero_add] at y
    rw [show i+(n-(1+(a+1)))+1=i+(n-(a+1)) by omega] at y
    rw [show i+1+a=i+(a+1) by omega,show i+1+(m-1-a)=i+(n-(1+(a+1))) by omega]
    omega
#print axioms witness
end GapBalance
