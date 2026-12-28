import FullScreen
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent Rule30LateTwins FiniteRun History ChainBand
namespace ResetCount
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

theorem extendBand {i h Y : Nat} (wide : 1799≤i) (b : Nat) (mem : b∈band)
    (high : b >>> 1700=h) (target : Y >>> (i-1799+158)=iterR 158 b) :
    Lift i h 158 Y := by
  intro w len
  let q := i-1799
  let x := b*2^q
  have hb : x >>> q=b := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))
  have ag : Agree Y (iter F w.length x) (q+w.length) := by
    rw [len]
    have e : iter F 158 x >>> (q+158) = Y >>> (q+158) := by
      rw [iter_F_shiftRight,hb]; exact target.symm
    intro j hj
    have a := congrArg (fun n : Nat => n.testBit (j-(q+158))) e.symm
    simpa only [Nat.testBit_shiftRight,Nat.add_sub_of_le hj] using a
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨z,a,c,g⟩ := rewindTo p x q 1700 (by rw [hb]; exact law.2) w
    (len.trans law.1.symm) Y ag
  rw [len] at a c
  have same : z >>> (q+1700) = x >>> (q+1700) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact g _ (by omega)
  exact ⟨z,a,c,by rw [show i-99=q+1700 by unfold q; omega,same,Nat.shiftRight_add,hb,high]⟩

theorem pad {i h Y : Nat} (wide : 99≤i) (head : h∈reps) (all : Lift i h 158 Y)
    (u : Nat) (le : u≤3) : Lift (i+8*u) h (158-8*u) Y := by
  intro w len
  obtain ⟨x,tr,m,top⟩ := all (List.replicate (8*u) false++w)
    (by rw [List.length_append,List.length_replicate]; omega)
  rw [show 158=8*u+(158-8*u) by omega,trace_add] at tr
  rw [show 158=8*u+(158-8*u) by omega,iter_F_add] at m
  exact ⟨iter F (8*u) x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),
    m,by rw [show i+8*u-99=i-99+8*u by omega,iter_F_shiftRight,top,turn head]⟩

theorem construct {i h H : Nat} (head : h∈reps) (wide : 1799≤i)
    (time : 11≤H) (room : H+1641≤i) : Families i h H := by
  have check : reps.all (fun a => band.any (fun b => decide (b >>> 1700=a)))=true := by decide +kernel
  obtain ⟨b,hb,high⟩ := List.any_eq_true.mp (List.all_eq_true.mp check _ head)
  obtain ⟨v,hv,lv,_⟩ := fill_even (n:=2*H) (by omega) (by omega)
  let w := v++[false]
  let q := i-1799+158
  let Y := Repeat84.join q (seedOfTrace w%2^q) (iterR 158 b)
  have lift : Lift i h 158 Y := extendBand wide b hb (of_decide_eq_true high)
    (Repeat84.drop _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))))
  have low : Y%2^q=seedOfTrace w%2^q := by unfold Y; rw [Repeat84.crop,Nat.mod_mod]
  have ok : SurvivesTo (seedOfTrace w) w.length := by
    unfold SurvivesTo
    rw [(seedOfTrace_spec w).2]
    exact (OddDescent.glue v hv [false] (by decide) (by decide)).1
  have s : SurvivesTo Y H := by
    have l : H≤q := by unfold q; omega
    have e : Y%2^H=seedOfTrace w%2^H := by
      rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l),low,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)]
    rw [← survivesTo_mod_pow2,e,survivesTo_mod_pow2]
    exact survivesTo_mono (by unfold w;rw [List.length_append,lv];omega) ok
  exact ⟨158,Y,by decide,by decide,by decide,startZero (by omega) s,
    fun u hu => pack (by omega) head (pad (by omega) head lift u hu) (by omega) s (by omega)⟩

theorem floor {i h H : Nat} (head : h∈reps) (wide : 1799≤i)
    (time : 11≤H) (miss : ¬Large i h H) : i<H+1641 :=
  Nat.lt_of_not_ge (fun room => miss (large (construct head wide time room)))
#print axioms construct
#print axioms floor
#print axioms break_at
end ResetCount
