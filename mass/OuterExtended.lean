import OuterLate
import WaveProbeTransfer
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Adjacent Frame80 Endpoint Repeat84 WaveReturn
namespace CountLift.Header.Run.Extended
set_option maxRecDepth 50000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 8192

def slide (i : Nat) := (List.replicate (14+i) block6).flatten ++ block10 ++
  (List.replicate (34-i) block6).flatten ++ [false]

def casesAt (i : Nat) := (acceptRestWords true 0 37).map (fun w => slide i ++ w)

theorem part0 : ParallelTrace.passes 336 (PackedHeads.offsets 299 314) heads
    ((List.range 7).flatMap fun j => casesAt (0+j)) = true := by decide +kernel

theorem part1 : ParallelTrace.passes 336 (PackedHeads.offsets 299 314) heads
    ((List.range 7).flatMap fun j => casesAt (7+j)) = true := by decide +kernel

theorem part2 : ParallelTrace.passes 336 (PackedHeads.offsets 299 314) heads
    ((List.range 7).flatMap fun j => casesAt (14+j)) = true := by decide +kernel

theorem part3 : ParallelTrace.passes 336 (PackedHeads.offsets 299 314) heads
    ((List.range 7).flatMap fun j => casesAt (21+j)) = true := by decide +kernel

theorem part4 : ParallelTrace.passes 336 (PackedHeads.offsets 299 314) heads
    ((List.range 7).flatMap fun j => casesAt (28+j)) = true := by decide +kernel

theorem restSlide (i : Nat) (small : i<35) (w : List Bool) :
    accept (slide i ++ w) = acceptRest true 0 w := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem slide_dead {n Y i : Nat} (lo : 299≤n) (hi : n≤314) (small : i<35)
    (top : Y >>> n ∈ heads) (tr : trace Y 299=slide i) : ¬SurvivesTo Y 336 := by
  intro s
  have eq : trace Y 336=slide i++trace (iter F 299 Y) 37 := by rw [← tr,← trace_add]
  have rest : acceptRest true 0 (trace (iter F 299 Y) 37)=true := by
    unfold SurvivesTo at s
    rw [eq,restSlide _ small] at s
    exact s
  have mem := (mem_acceptRestWords_iff _ true 0 (by decide) _).mpr ⟨trace_length _ _,rest⟩
  have go (a : Nat) (l : a≤i) (u : i<a+7)
      (test : ParallelTrace.passes 336 (PackedHeads.offsets 299 314) heads
        ((List.range 7).flatMap fun j => casesAt (a+j)) = true) : False := by
    apply ParallelTrace.exclude test (q:=n)
      (List.mem_map.mpr ⟨n-299,List.mem_range.mpr (by omega),by omega⟩) top
    refine List.mem_flatMap.mpr ⟨i-a,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le l]
    exact List.mem_map.mpr ⟨_,mem,eq.symm⟩
  by_cases h0 : i<7
  · exact go 0 (by omega) h0 part0
  by_cases h1 : i<14
  · exact go 7 (by omega) h1 part1
  by_cases h2 : i<21
  · exact go 14 (by omega) h2 part2
  by_cases h3 : i<28
  · exact go 21 (by omega) h3 part3
  by_cases h4 : i<35
  · exact go 28 (by omega) h4 part4
  omega
def jump (m : Nat) := 84*(2^252*m)

theorem moving {q y m i : Nat} (small : i<35) (lo : jump m+299≤q) (hi : q≤jump m+314)
    (tip : y >>> q∈heads)
    (pre : ∀ t, t<jump m+84 → readBit y t=clock t)
    (switches : trace (iter F (jump m) y) 299=slide i) :
    ¬SurvivesTo y (jump m+336) := by
  have eq : jump m+84=84*(2^252*m+1) := by unfold jump;omega
  rw [eq] at pre
  obtain ⟨x,id⟩ : ∃ x, y=rep wave (2^252*m+1) x := ⟨_,identify (by omega) pre⟩
  rw [id] at tip switches ⊢
  have top := high (2^252*m+1) x (q-(jump m+84))
  rw [← eq,Nat.add_sub_of_le (by omega : jump m+84≤q)] at top
  rw [top] at tip
  have past : trace (rep wave 1 x) 299=slide i := by
    have a := congrArg (List.take 299) (tail_trace 252 m x)
    rw [trace_take _ _ _ (by decide),trace_take _ _ _ (by decide)] at a
    exact a.symm.trans switches
  intro ok
  apply slide_dead (n:=84*1+(q-(jump m+84))) (by omega) (by omega) small (by rw [high];exact tip) past
  exact (WaveReturn.transfer m x 252).mp ok
#print axioms moving

theorem moving_late {b c p : Nat} (tip : b∈tips) (fit : Fits b c) (hp : p<16) (M : Nat) :
    ∃ r A, M≤r ∧ r%16=p ∧ M≤A ∧ A+233≤r ∧ r≤A+248 ∧
    ∀ Y i : Nat, i<35 → Y >>> (r+50)=iterR 50 c → Y%2^22=0x364116 →
      (∀ t, t<A+84 → readBit Y (16+t)=clock t) →
      trace (iter F (16+A) Y) 299=slide i → ¬SurvivesTo Y (A+352) := by
  let r := jump M+233+(p+7)%16
  have size : M≤r ∧ r%16=p ∧ M≤jump M ∧ jump M+233≤r ∧ r≤jump M+248 := by
    unfold r jump
    simp only [show (2:Nat)^252=7237005577332262213973186563042994240829374041602535252466099000494570602496 by decide]
    omega
  refine ⟨r,jump M,size.1,size.2.1,size.2.2.1,size.2.2.2.1,size.2.2.2.2,?_⟩
  intro Y i small top low pre tr ok
  have z : readBit Y 16=false := by
    have e := congrArg (fun w : List Bool => w[16]?) ((bits Y).mpr low)
    simp only [List.getElem?_eq_getElem (by rw [trace_length];decide :
      16<(trace Y 22).length),trace_getElem _ _ _ (by decide : 16<22)] at e
    exact Option.some.inj e
  have h : iter F 16 Y >>> (r+50+16) ∈ heads := by
    rw [iter_F_shiftRight,top,← iterR_add]
    exact member tip fit
  rw [iter_F_add] at tr
  apply moving (m:=M) small (by omega) (by omega) h (fun t l => by rw [MixedClock.reading];exact pre t l) tr
  exact (survivesTo_shift_at_even_zero Y 8 (jump M+336)
    (by rwa [show 2*8+(jump M+336)=jump M+352 by omega]) z).1

#print axioms moving_late
end CountLift.Header.Run.Extended
