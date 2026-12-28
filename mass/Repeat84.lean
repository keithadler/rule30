import PhaseUnmatched
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Frame80 PhaseStep
namespace Repeat84
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
def base : Nat := 81833828697723688248846433059351473644255371739132949844571999486050277294533573325457839276478499910825314379243950799420113993208120603825100630634542505188976132152328979386780686586359806794132607026955607762403955369419800041476536034446272417557094881673054425850976644596054
def tile : Nat := 10900252448818387463298617
def wave : Nat := 9033412154058778556068118
def join (w a x : Nat) := a + 2^w*x
def rep (p : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => join 84 p (rep p n x)

theorem split (x w : Nat) : x = join w (x%2^w) (x >>> w) := by
  rw [join,Nat.shiftRight_eq_div_pow,Nat.mod_add_div]

theorem drop (w a x : Nat) (lt : a<2^w) : join w a x >>> w = x := by
  rw [join,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt lt,Nat.zero_add]

theorem crop (w a x : Nat) : join w a x % 2^w = a%2^w := by
  simp [join,Nat.add_mod]

theorem compose (w a v b x : Nat) :
    join w a (join v b x) = join (w+v) (join w a b) x := by
  simp only [join,Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem clip (w a x y n : Nat) (le : n ≤ w) :
    join w a x % 2^n = join w a y % 2^n := by
  have dvd := Nat.pow_dvd_pow 2 le
  rw [← Nat.mod_mod_of_dvd (join w a x) dvd,← Nat.mod_mod_of_dvd (join w a y) dvd,crop,crop]

theorem localF {x y t n : Nat} (e : x%2^(n+t)=y%2^(n+t)) :
    iter F t x % 2^n = iter F t y % 2^n := by
  rw [iter_F_mod_pow2,e,← iter_F_mod_pow2]

theorem localR {x y t n : Nat} (e : x%2^(n+t+t)=y%2^(n+t+t)) :
    iterR t x % 2^n = iterR t y % 2^n := by
  have a := localF (t:=t) (n:=n+t) e
  rw [Nat.add_comm n t,Nat.pow_add] at a
  have b := congrArg (fun z => z / 2^t) a
  simp only [Nat.mod_mul_right_div_self] at b
  have f (z : Nat) : iter F t z / 2^t = iterR t z := by
    simpa [Nat.shiftRight_eq_div_pow] using iter_F_shiftRight z 0 t
  rwa [f,f] at b

theorem stream {p t : Nat} (lt : p<2^84) (le : t ≤ 84)
    (cert : iterR t (rep p 3 0) % 2^84 = wave) (m x : Nat) :
    iterR t (rep p (m+2) x) = rep wave m (iterR t (rep p 2 x)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have a : rep p (m+1+2) x % 2^(84+t+t) = rep p 3 0 % 2^(84+t+t) := by
      change join 84 p (join 84 p (join 84 p (rep p m x))) % _ =
        join 84 p (join 84 p (join 84 p 0)) % _
      rw [compose,compose,compose,compose]
      apply clip; omega
    have b := (localR a).trans cert
    conv => lhs; rw [split (iterR t (rep p (m+1+2) x)) 84,b,iterR_shiftRight,rep,drop _ _ _ lt,ih]
    rfl

def next (x : Nat) := iterR 84 (rep wave 2 x)
def init (r : Nat) := iterR 74 (rep tile 2 (tile%2^r))
def seed (m r : Nat) := join 934 base (rep tile (m+2) (tile%2^r))

theorem step (m x : Nat) :
    iter F 84 (rep wave (m+2) x) = rep wave (m+1) (next x) := by
  have low : iter F 84 (rep wave (m+2) x) % 2^84 = wave := by
    have e : rep wave (m+2) x % 2^(84+84) = rep wave 2 0 % 2^(84+84) := by
      change join 84 wave (join 84 wave (rep wave m x)) % _ =
        join 84 wave (join 84 wave 0) % _
      rw [compose,compose]; exact clip _ _ _ _ _ (by omega)
    rw [localF e]; decide +kernel
  have hi := iter_F_shiftRight (rep wave (m+2) x) 0 84
  simp only [Nat.zero_add,Nat.shiftRight_zero] at hi
  conv => lhs; rw [split (iter F 84 (rep wave (m+2) x)) 84,low,hi,
    stream (by decide : wave<2^84) (by decide : 84≤84) (by decide +kernel)]
  rfl

theorem tile_shift (m r : Nat) :
    iter F 74 (seed m r) = rep wave (m+12) (init r) := by
  have small : seed m r % 2^(1008+74) = seed 0 0 % 2^(1008+74) := by
    change join 934 base (join 84 tile (join 84 tile (rep tile m (tile%2^r)))) % _ =
      join 934 base (join 84 tile (join 84 tile (tile%2^0))) % _
    rw [compose,compose,compose,compose]; apply clip; omega
  have low := localF (n:=1008) (t:=74) small
  have hi := iter_F_shiftRight (seed m r) 934 74
  rw [seed,drop _ _ _ (by decide : base < 2^934),
    stream (by decide : tile<2^84) (by decide : 74≤84) (by decide +kernel)] at hi
  change iter F 74 (seed m r) >>> 1008 = rep wave m (init r) at hi
  conv => lhs; rw [split (iter F 74 (seed m r)) 1008,low,hi]
  have fix (x : Nat) : join 1008 (iter F 74 (seed 0 0) % 2^1008) x = rep wave 12 x := by
    simp only [rep]
    repeat rw [compose]
    exact congrArg (fun a => join 1008 a x) (by decide +kernel)
  rw [fix]
  rfl

theorem tail_swap {x t a : Nat} (eq : x%2^t=a)
    (pass : ∀ w : List Bool, accept (trace a t ++ (false::w)) = accept (false::w))
    {z : Nat} (turn : iter F t x=z) (zero : z.testBit 0 = false)
    (n : Nat) (pos : 0<n) : SurvivesTo x (t+n) ↔ SurvivesTo z n := by
  have te := trace_mod_pow2 x t
  rw [eq] at te
  cases n with
  | zero => omega
  | succ n =>
    unfold SurvivesTo
    rw [trace_add,← te,turn,trace,zero,pass]

theorem start_ok (m r n : Nat) (pos : 0<n) :
    SurvivesTo (seed m r) (74+n) ↔ SurvivesTo (rep wave (m+12) (init r)) n := by
  have eq : seed m r%2^74 = base%2^74 := by
    rw [seed,← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 74≤934)),crop,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 74≤934))]
  apply tail_swap eq _ (tile_shift m r) _ n pos
  · intro w; rfl
  · rw [rep,join,Nat.testBit_zero,Nat.add_mod,Nat.mul_mod]; simp [wave]

theorem step_ok (m x n : Nat) (pos : 0<n) :
    SurvivesTo (rep wave (m+2) x) (84+n) ↔ SurvivesTo (rep wave (m+1) (next x)) n := by
  have eq : rep wave (m+2) x % 2^84 = wave := by
    rw [rep,crop,Nat.mod_eq_of_lt (by decide : wave<2^84)]
  apply tail_swap eq _ (step m x) _ n pos
  · intro w; rfl
  · rw [rep,join,Nat.testBit_zero,Nat.add_mod,Nat.mul_mod]; simp [wave]

theorem join_congr (p x y a b : Nat) (e : x%2^b=y%2^b) :
    join a p x % 2^(a+b) = join a p y % 2^(a+b) := by
  rw [join,join,Nat.pow_add,Nat.add_mod,Nat.add_mod p (2^a*y),
    Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,e]

theorem next_congr {x y b : Nat} (e : x%2^b = y%2^b) :
    next x % 2^b = next y % 2^b := by
  apply localR
  rw [show b+84+84=84+(84+b) by omega]
  exact join_congr _ _ _ _ _ (join_congr _ _ _ _ _ e)

def valid (l z : Nat) : Bool :=
  accept (trace (rep wave 1 z) (84+l)) && !(accept (trace (rep wave 1 z) (84+l+6)))

def safe (r : Nat) (s : List Nat) : Bool :=
  let l := 20+r
  decide (init r % 2^(l+6) ∈ s) && s.all (fun z =>
    valid l z && decide (next z % 2^(l+6) ∈ s))

theorem period (r : Nat) (s : List Nat) (cert : safe r s = true)
    (m x : Nat) (hx : x%2^(20+r+6) ∈ s) :
    SurvivesTo (rep wave (m+1) x) (84*(m+1)+(20+r)) ∧
      ¬ SurvivesTo (rep wave (m+1) x) (84*(m+1)+(20+r)+6) := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
  induction m generalizing x with
  | zero =>
    have h := (cert.2 _ hx).1
    have e := join_congr wave x (x%2^(20+r+6)) 84 (20+r+6) (by rw [Nat.mod_mod])
    have eq : rep wave 1 x % 2^(84*(0+1)+(20+r)+6) =
        rep wave 1 (x%2^(20+r+6)) % 2^(84*(0+1)+(20+r)+6) := by
      rw [show 84*(0+1)+(20+r)+6=84+(20+r+6) by omega]; exact e
    have eq' := congrArg (fun z => z%2^(84*(0+1)+(20+r))) eq
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega :
      84*(0+1)+(20+r)≤84*(0+1)+(20+r)+6))] at eq'
    rw [← survivesTo_mod_pow2,eq',survivesTo_mod_pow2,
      ← survivesTo_mod_pow2 _ (84*(0+1)+(20+r)+6),eq,survivesTo_mod_pow2]
    simp only [valid,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact ⟨h.1,fun a => Bool.false_ne_true (h.2.symm.trans a)⟩
  | succ m ih =>
    have c := (cert.2 _ hx).2
    rw [← next_congr (by rw [Nat.mod_mod] : x % 2^(20+r+6) =
      x%2^(20+r+6)%2^(20+r+6))] at c
    rw [show 84*(m+1+1)+(20+r)+6 = 84+(84*(m+1)+(20+r)+6) by omega,
        show 84*(m+1+1)+(20+r)=84+(84*(m+1)+(20+r)) by omega,
        step_ok _ _ _ (by omega),step_ok _ _ _ (by omega)]
    exact ih _ c

theorem bound (r : Nat) (s : List Nat) (cert : safe r s = true) (m : Nat) :
    SurvivesTo (seed m r) (1102+84*m+r) ∧ ¬ SurvivesTo (seed m r) (1102+84*m+r+6) := by
  have e := cert
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at e
  have h := period r s cert (m+11) (init r) e.1
  rw [show 1102+84*m+r+6=74+(84*(m+11+1)+(20+r)+6) by omega,
    show 1102+84*m+r=74+(84*(m+11+1)+(20+r)) by omega,
    start_ok _ _ _ (by omega),start_ok _ _ _ (by omega)]
  exact h
end Repeat84
