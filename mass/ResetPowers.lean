import GapPowers
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace MixedClock

def copies (p : Word) : Nat → Word
  | 0 => []
  | n+1 => p++copies p n

theorem rotate (p : Word) (n : Nat) : copies p (n+1)=copies p n++p := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    calc
      _ = p++copies p (n+1) := rfl
      _ = p++(copies p n++p) := congrArg (p++·) ih
      _ = (p++copies p n)++p := (List.append_assoc _ _ _).symm
      _ = _ := rfl

/-- One plus the directive value is the number of repetitions. -/
def Expansion (w : Nat → Word) := 0<(w 0).length ∧ 0<(w 1).length ∧
  ∀ n, ∃ a, w (n+2)=copies (w (n+1)) (a+1)++w n

def Tracks (y t L : Nat) (w : Nat → Word) :=
  ∀ m, 1≤m → ∀ u, Begins u (w m) → u.length≤L → Seen y t u

theorem track_read {y t L : Nat} {w : Nat → Word} (tr : Tracks y t L w)
    (m : Nat) (hm : 1≤m) (i : Nat) (hi : i<(w m).length) (li : i<L) :
    readBit y (t+i)=(w m)[i] := by
  have h := tr m hm ((w m).take L) ⟨(w m).drop L,(List.take_append_drop L _).symm⟩
    (by rw [List.length_take]; omega)
  have l : i<((w m).take L).length := by rw [List.length_take]; omega
  have e := trace_getElem (iter F t y) _ _ l
  unfold Seen at h
  simp only [h,List.getElem_take] at e
  exact (reading _ _ _).symm.trans e.symm

theorem repeat_cap {y t L : Nat} {w : Nat → Word} (nz : y≠0) (tr : Tracks y t L w)
    {m : Nat} (hm : 1≤m) {p v : Word} (pos : 0<p.length)
    (room : y.log2+t+2*p.length<L) {a : Nat} (f : w m=copies p (a+1)++v) :
    (w m).length≤2*p.length+(y.log2+t)+v.length := by
  obtain ⟨i,hi,ne⟩ := distinguish nz (show t<t+p.length by omega)
  have len : (w m).length=p.length+(copies p a).length+v.length := by
    rw [f,copies,List.length_append,List.length_append]
  by_cases small : (copies p a).length≤i
  · omega
  have l : i<(copies p a).length := by omega
  have e := track_read tr m hm i (by omega) (by omega)
  have b := track_read tr m hm (p.length+i) (by omega) (by omega)
  simp only [f,rotate p a] at e
  rw [List.getElem_append_left (by rw [List.length_append];omega),
      List.getElem_append_left l] at e
  simp only [f,copies] at b
  rw [List.getElem_append_left (by rw [List.length_append];omega),
      List.getElem_append_right (by omega)] at b
  simp only [Nat.add_sub_cancel_left] at b
  exact False.elim (ne (by rw [Nat.add_assoc,e,b]))

theorem exp_longer {w : Nat → Word} (g : Expansion w) (n : Nat) :
    (w (n+1)).length+(w n).length≤(w (n+2)).length ∧ Begins (w (n+1)) (w (n+2)) := by
  obtain ⟨a,h⟩ := g.2.2 n
  rw [h,copies,List.append_assoc]
  exact ⟨by simp only [List.length_append]; omega,_,rfl⟩

theorem exp_step {w : Nat → Word} (g : Expansion w)
    {y t K : Nat} (nz : y≠0) (l : y.log2+t≤K) (tr : Tracks y t (62*K) w)
    (n : Nat) (big : K<(w (n+1)).length)
    (room : 2*(w (n+2)).length+(w (n+1)).length≤62*K) :
    w (n+3)=w (n+2)++w (n+1) := by
  obtain ⟨a,h⟩ := g.2.2 (n+1)
  change w (n+3)=copies (w (n+2)) (a+1)++w (n+1) at h
  have pre := (exp_longer g n).2
  have b := (exp_longer g n).1
  cases a with
  | zero => simpa [copies] using h
  | succ a =>
    apply False.elim
    apply Nat.not_le_of_gt big
    refine Nat.le_trans (overlap nz (by omega) pre (tr (n+3) (by omega) _ ?_ ?_)) l
    · cases a with
      | zero => exact ⟨[],by simp [h,copies,List.append_assoc]⟩
      | succ a =>
        obtain ⟨u,e⟩ := pre
        exact ⟨u++copies (w (n+2)) a++w (n+1),by simp [h,copies,e,List.append_assoc]⟩
    · simp only [List.length_append]; omega
end MixedClock
