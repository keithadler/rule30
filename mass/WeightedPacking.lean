import WordCharge
import WordNodes
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance FactorGrowth Rule30RepeatRecurrence Rule30MaskedPacking
namespace Weighted
set_option maxHeartbeats 5000000
variable {y t s : Nat}

/-- With too few gap words, all observation words but the first have distinct
charges. There are 512 short-prefix slots, one baseline slot per length,
and ten slots for each additional gap branch. -/
theorem cap (h : Run y t s) (few : ¬Rich (tens y t) (1301*s) (600*s) (600*s+(51*s-51)+1))
    {N : Nat} (u : Nat → Nat) (lo : ∀ i, i≤N → t≤u i)
    (hi : ∀ i, i≤N → u i≤t+5184*s+(y.log2+t))
    (diff : ∀ i j, i<j → j≤N → ¬Ident y (u i) (u j) (2592*s)) :
    N≤512+2592*s+10*(51*s-51) := by
  obtain ⟨J,high,_,len,idx,tab⟩ := small_table h few
  have choose (i : Nat) (l : i<N) : ∃ c, c<512+2592*s+10*(51*s-51) ∧
      ∃ n, n<2592*s ∧ Node y u i n ∧ Tag y t s J len idx (u (i+1)) n c := by
    obtain ⟨n,sm,p⟩ := node (i:=i) (y:=y) (u:=u) (m:=2592*s)
      (fun j hj e => diff j (i+1) (by omega) l (fun k hk => (e k hk).symm))
    obtain ⟨j,lj,x⟩ := p.1
    obtain ⟨c,lc,tag⟩ := charge h tab (lo _ l) (lo _ (by omega : j≤N))
      (hi _ l) (hi _ (by omega)) sm x (p.last lj x)
    exact ⟨c,lc,n,sm,p,tag⟩
  let label (i : Nat) := if hi : i<N then Classical.choose (choose i hi) else 0
  have spec (i : Nat) (l : i<N) : label i<512+2592*s+10*(51*s-51) ∧
      ∃ n, n<2592*s ∧ Node y u i n ∧ Tag y t s J len idx (u (i+1)) n (label i) := by
    unfold label;rw [dite_eq_left l]
    exact Classical.choose_spec (choose i l)
  apply pigeon label (fun i l => (spec i l).1)
  intro i j lt hj eq
  obtain ⟨n,ln,p,x⟩ := (spec i (by omega)).2
  obtain ⟨m,lm,q,w⟩ := (spec j hj).2
  rw [eq] at x
  obtain ⟨e,same⟩ := tag_eq h high ln lm x w
  subst m
  exact separate lt p q same

/-- The oscillation alternative is unnecessary. The same variety threshold
holds at every eligible scale and reset. Uses PrizeKit's Rule30MaskedPacking. -/
theorem strong {y t s : Nat} (nz : y≠0) (z : readBit y t=false)
    (large : 4≤s) (size : y.log2+t≤2*s) (live : SurvivesTo y (t+19010*s+1)) :
    Rich (tens y t) (1301*s) (600*s) (600*s+(51*s-51)+1) := by
  have edge : Bound (fun i => readBit y (t+i)) (y.log2+t) := by
    intro i j d lt eq
    obtain ⟨r,hr,ne⟩ := distinguish nz (show t+i<t+j by omega)
    apply Nat.le_of_not_gt
    intro bad
    apply ne
    rw [Nat.add_assoc,Nat.add_assoc]
    exact eq r (by omega)
  obtain ⟨v,l,e⟩ := packing edge (2592*s)
  apply Classical.byContradiction
  intro few
  let N := 2592*s+(2592*s)/5-(y.log2+t)-1
  suffices N≤512+2592*s+10*(51*s-51) by unfold N at this;omega
  apply cap ⟨nz,z,large,size,live⟩ few (fun i => t+v i)
  · intro i hi;omega
  · intro i hi
    have := l i (by unfold N at hi;omega)
    omega
  intro i j lt hj same
  apply e i j lt (by unfold N at hj;omega)
  intro k hk
  exact (by simpa only [Nat.add_assoc] using same k hk :
    readBit y (t+(v i+k))=readBit y (t+(v j+k)))
theorem variety {y t s : Nat} (nz : y≠0) (z : readBit y t=false)
    (large : 4≤s) (size : y.log2+t≤2*s) (live : SurvivesTo y (t+19010*s+1)) :
    Variety (tens y t) s := by
  unfold Variety
  exact restrict (strong nz z large size live) (by omega)
#print axioms strong
#print axioms cap
#print axioms variety
end Weighted
