import OuterLate
import WaveProbeTransfer
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Adjacent Frame80 Endpoint Repeat84 WaveReturn
namespace CountLift.Header.Run
set_option maxRecDepth 50000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 8192

def slide (i : Nat) := (List.replicate (14+i) block6).flatten ++ block10 ++
  (List.replicate (18-i) block6).flatten ++ [false]

def casesAt (i : Nat) := (acceptRestWords true 0 37).map (fun w => slide i ++ w)

theorem slideScan : ParallelTrace.passes 240 (PackedHeads.offsets 203 218) heads
    ((List.range 19).flatMap casesAt) = true := by decide +kernel

theorem restSlide (i : Nat) (small : i<19) (w : List Bool) :
    accept (slide i ++ w) = acceptRest true 0 w := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨
    i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem slide_dead {n Y i : Nat} (lo : 203≤n) (hi : n≤218) (small : i<19)
    (top : Y >>> n ∈ heads) (tr : trace Y 203=slide i) : ¬SurvivesTo Y 240 := by
  intro s
  have eq : trace Y 240=slide i++trace (iter F 203 Y) 37 := by rw [← tr,← trace_add]
  have rest : acceptRest true 0 (trace (iter F 203 Y) 37)=true := by
    unfold SurvivesTo at s
    rw [eq,restSlide _ small] at s
    exact s
  have mem := (mem_acceptRestWords_iff _ true 0 (by decide) _).mpr ⟨trace_length _ _,rest⟩
  apply ParallelTrace.exclude slideScan (q:=n)
    (List.mem_map.mpr ⟨n-203,List.mem_range.mpr (by omega),by omega⟩) top
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr small,List.mem_map.mpr ⟨_,mem,eq.symm⟩⟩
def jump (m : Nat) := 84*(2^156*m)

theorem moving {q y m i : Nat} (small : i<19) (lo : jump m+203≤q) (hi : q≤jump m+218)
    (tip : y >>> q∈heads)
    (pre : ∀ t, t<jump m+84 → readBit y t=clock t)
    (switches : trace (iter F (jump m) y) 203=slide i) :
    ¬SurvivesTo y (jump m+240) := by
  have eq : jump m+84=84*(2^156*m+1) := by unfold jump;omega
  rw [eq] at pre
  obtain ⟨x,id⟩ : ∃ x, y=rep wave (2^156*m+1) x := ⟨_,identify (by omega) pre⟩
  rw [id] at tip switches ⊢
  have top := high (2^156*m+1) x (q-(jump m+84))
  rw [← eq,Nat.add_sub_of_le (by omega : jump m+84≤q)] at top
  rw [top] at tip
  have past : trace (rep wave 1 x) 203=slide i := by
    have a := congrArg (List.take 203) (tail_trace 156 m x)
    rw [trace_take _ _ _ (by decide),trace_take _ _ _ (by decide)] at a
    exact a.symm.trans switches
  intro ok
  apply slide_dead (n:=84*1+(q-(jump m+84))) (by omega) (by omega) small (by rw [high];exact tip) past
  exact (WaveReturn.transfer m x 156).mp ok
#print axioms moving

theorem moving_late {b c p : Nat} (tip : b∈tips) (fit : Fits b c) (hp : p<16) (M : Nat) :
    ∃ r A, M≤r ∧ r%16=p ∧ M≤A ∧ A+137≤r ∧ r≤A+152 ∧
    ∀ Y i : Nat, i<19 → Y >>> (r+50)=iterR 50 c → Y%2^22=0x364116 →
      (∀ t, t<A+84 → readBit Y (16+t)=clock t) →
      trace (iter F (16+A) Y) 203=slide i → ¬SurvivesTo Y (A+256) := by
  let r := jump M+137+(p+7)%16
  have size : M≤r ∧ r%16=p ∧ M≤jump M ∧ jump M+137≤r ∧ r≤jump M+152 := by
    unfold r jump
    simp only [show (2:Nat)^156=91343852333181432387730302044767688728495783936 by decide]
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
  exact (survivesTo_shift_at_even_zero Y 8 (jump M+240)
    (by rwa [show 2*8+(jump M+240)=jump M+256 by omega]) z).1

#print axioms moving_late
end CountLift.Header.Run
