import EveryReset
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem filler {d : Nat} (l : 16≤d) (u : d≤24) (e : d%2=0) :
    ∃ w : ResetCount.Word, Blocks w ∧ w.length=d := by
  rcases (show d=16 ∨ d=18 ∨ d=20 ∨ d=22 ∨ d=24 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,.six (.ten .empty),rfl⟩
  · exact ⟨_,.six (.six (.six .empty)),rfl⟩
  · exact ⟨_,.ten (.ten .empty),rfl⟩
  · exact ⟨_,.six (.six (.ten .empty)),rfl⟩
  · exact ⟨_,.six (.six (.six (.six .empty))),rfl⟩

def Fork (b M : Nat) :=
  FullReset (b+16) M ∧
  ∃ X Y, X≠Y ∧ FullReset b X ∧ FullReset b Y ∧
    trace X 16=block6++block10 ∧ trace Y 16=block10++block6 ∧
    iter F 16 X=M ∧ iter F 16 Y=M ∧
    FullReset (b+6) (iter F 6 X) ∧ FullReset (b+10) (iter F 10 Y)

theorem fork_of_lift {i b h M : Nat} (wide : 99≤i) (lo : i≤b) (hi : b≤i+14)
    (head : h∈reps) (p : Lift i h (b-i+480) M) (a : Immortal M) :
    ∃ X Y, Immortal X ∧ Immortal Y ∧ FullReset b X ∧ FullReset b Y ∧ X≠Y ∧ Fork b M := by
  have m := saturated (b:=b+16) wide (by omega) (by omega) head
    (by rwa [show b+16-i+464=b-i+480 by omega]) a
  have l6 : Lift i h (b+6-i+464+10) M := by rwa [show b+6-i+464+10=b-i+480 by omega]
  have l10 : Lift i h (b+10-i+464+6) M := by rwa [show b+10-i+464+6=b-i+480 by omega]
  obtain ⟨U,tU,eU,u,qU⟩ := splice l6 a (.ten .empty) rfl
  obtain ⟨V,tV,eV,v,qV⟩ := splice l10 a (.six .empty) rfl
  have su := saturated (b:=b+6) wide (by omega) (by omega) head qU u
  have sv := saturated (b:=b+10) wide (by omega) (by omega) head qV v
  rw [show b+6-i+464=b-i+464+6 by omega] at qU
  rw [show b+10-i+464=b-i+464+10 by omega] at qV
  obtain ⟨X,tX,eX,x,qX⟩ := splice qU u (.six .empty) rfl
  obtain ⟨Y,tY,eY,y,qY⟩ := splice qV v (.ten .empty) rfl
  have sx := saturated (b:=b) wide lo (by omega) head qX x
  have sy := saturated (b:=b) wide lo (by omega) head qY y
  have tx : trace X 16=block6++block10 := by rw [show 16=6+10 by decide,trace_add,tX,eX,tU];rfl
  have ty : trace Y 16=block10++block6 := by rw [show 16=10+6 by decide,trace_add,tY,eY,tV];rfl
  have ne : X≠Y := by
    intro eq
    rw [eq,ty] at tx
    exact (by decide : block10++block6≠block6++block10) tx
  exact ⟨X,Y,x,y,sx,sy,ne,m,X,Y,ne,sx,sy,tx,ty,
    by rw [show 16=6+10 by decide,iter_F_add,eX,eU],
    by rw [show 16=10+6 by decide,iter_F_add,eY,eV],
    by rwa [eX],by rwa [eY]⟩

theorem fork_forced {y b : Nat} (live : Immortal y) (late : y.log2+28200≤b)
    (same : b%2=y.log2%2) : ∃ M, Immortal M ∧ Fork b M := by
  obtain ⟨i,h,d,Z,l,u,wide,head,lo,hi,e,z,_,p⟩ := aligned live late same
  obtain ⟨w,g,len⟩ := filler lo hi e
  obtain ⟨M,_,_,a,q⟩ := splice p z g len
  obtain ⟨_,_,_,_,_,_,_,f⟩ := fork_of_lift wide l u head q a
  exact ⟨M,a,f⟩
end CountLift.Basin
