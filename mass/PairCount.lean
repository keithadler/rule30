import PairTest
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
namespace Endpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bump {n a b : Nat} (h : tally (n+4)=a) (g : tally n=b) :
    tally (n+10)=a+b := by
  simp only [recurrence (n+10),ite_eq_right (by omega : n+10≠0),ite_eq_left (by omega : 6≤n+10),
    ite_eq_left (by omega : 10≤n+10),show n+10-6=n+4 by omega,Nat.add_sub_cancel,h,g]

private theorem c308 : tally 308=185431544730 :=
  (counts 308 (by decide)).trans (by decide +kernel)
private theorem c310 : tally 310=221378866489 :=
  (counts 310 (by decide)).trans (by decide +kernel)
private theorem c312 : tally 312=264295580664 :=
  (counts 312 (by decide)).trans (by decide +kernel)
private theorem c314 : tally 314=315531401964 :=
  (counts 314 (by decide)).trans (by decide +kernel)
private theorem c316 : tally 316=376699990941 :=
  (counts 316 (by decide)).trans (by decide +kernel)
private theorem c318 : tally 318=449727125394 :=
  bump (n:=308) c312 c308
private theorem c320 : tally 320=536910268453 :=
  bump (n:=310) c314 c310
private theorem c322 : tally 322=640995571605 :=
  bump (n:=312) c316 c312
private theorem c324 : tally 324=765258527358 :=
  bump (n:=314) c318 c314
private theorem c326 : tally 326=913610259394 :=
  bump (n:=316) c320 c316
private theorem c328 : tally 328=1090722696999 :=
  bump (n:=318) c322 c318
private theorem c330 : tally 330=1302168795811 :=
  bump (n:=320) c324 c320
private theorem c332 : tally 332=1554605830999 :=
  bump (n:=322) c326 c322
private theorem c334 : tally 334=1855981224357 :=
  bump (n:=324) c328 c324
private theorem c336 : tally 336=2215779055205 :=
  bump (n:=326) c330 c326
private theorem c338 : tally 338=2645328527998 :=
  bump (n:=328) c332 c328
private theorem c340 : tally 340=3158150020168 :=
  bump (n:=330) c334 c330
theorem trillion {y : Nat} (live : Immortal y) :
    ∃ i, y.log2+16942≤i ∧ i≤y.log2+16956 ∧ ∀ n,
      ∃ D Z h, 332≤D ∧ D≤340 ∧ h∈reps ∧ Immortal Z ∧
        Z=iter F (i+16*n+D-y.log2) y ∧ 1554605830999≤tally D ∧
        Batch (Permanent (i+16*n) h D Z) (tally D) := by
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := phase (nonzero live)
  let i := y.log2+s-158
  refine ⟨i,by unfold i;omega,by unfold i;omega,?_⟩
  intro n
  let t := s+16*n
  let q := y.log2+t-1799
  obtain ⟨d,Z,l,u,e,z,eq,all⟩ := common (q:=q) live (by unfold t;omega)
    (by unfold t;omega) (by unfold q;omega) (a t (by unfold t;omega) (by unfold t;omega)) tip
  have mid : Middle q b d Z := by
    intro w len
    obtain ⟨Y,tr,m,k⟩ := all w len
    exact ⟨Y,tr,m,k.1⟩
  obtain ⟨h,head,f⟩ := combine (by unfold q t;omega) tip mid
  have cnt : 1554605830999≤tally (158+d) := by
    rcases (show d=174 ∨ d=176 ∨ d=178 ∨ d=180 ∨ d=182 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact (Nat.le_of_eq c332.symm)
    · exact Nat.le_trans (by decide : 1554605830999≤1855981224357) (Nat.le_of_eq c334.symm)
    · exact Nat.le_trans (by decide : 1554605830999≤2215779055205) (Nat.le_of_eq c336.symm)
    · exact Nat.le_trans (by decide : 1554605830999≤2645328527998) (Nat.le_of_eq c338.symm)
    · exact Nat.le_trans (by decide : 1554605830999≤3158150020168) (Nat.le_of_eq c340.symm)
  refine ⟨158+d,Z,h,by omega,by omega,head,z,?_,cnt,?_⟩
  · rw [eq,show i+16*n+(158+d)-y.log2=t+d by unfold i t;omega]
  rw [show i+16*n=q+1641 by unfold q t i;omega]
  exact all_live (by omega) head f z
#print axioms trillion
end Endpoint
