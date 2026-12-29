import DeepWitness
namespace DiagonalLedger
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
def block (i : Nat) := (List.range 256).all fun j => search (64*(256*i+j)+22) 25
private theorem chunk0 : block 0=true := by decide +kernel
private theorem chunk1 : block 1=true := by decide +kernel
private theorem chunk2 : block 2=true := by decide +kernel
private theorem chunk3 : block 3=true := by decide +kernel
private theorem chunk4 : block 4=true := by decide +kernel
private theorem chunk5 : block 5=true := by decide +kernel
private theorem chunk6 : block 6=true := by decide +kernel
private theorem chunk7 : block 7=true := by decide +kernel
private theorem chunk8 : block 8=true := by decide +kernel
private theorem chunk9 : block 9=true := by decide +kernel
private theorem chunk10 : block 10=true := by decide +kernel
private theorem chunk11 : block 11=true := by decide +kernel
private theorem chunk12 : block 12=true := by decide +kernel
private theorem chunk13 : block 13=true := by decide +kernel
private theorem chunk14 : block 14=true := by decide +kernel
private theorem chunk15 : block 15=true := by decide +kernel
private theorem chunk16 : block 16=true := by decide +kernel
private theorem chunk17 : block 17=true := by decide +kernel
private theorem chunk18 : block 18=true := by decide +kernel
private theorem chunk19 : block 19=true := by decide +kernel
private theorem chunk20 : block 20=true := by decide +kernel
private theorem chunk21 : block 21=true := by decide +kernel
private theorem chunk22 : block 22=true := by decide +kernel
private theorem chunk23 : block 23=true := by decide +kernel
private theorem chunk24 : block 24=true := by decide +kernel
private theorem chunk25 : block 25=true := by decide +kernel
private theorem chunk26 : block 26=true := by decide +kernel
private theorem chunk27 : block 27=true := by decide +kernel
private theorem chunk28 : block 28=true := by decide +kernel
private theorem chunk29 : block 29=true := by decide +kernel
private theorem chunk30 : block 30=true := by decide +kernel
private theorem chunk31 : block 31=true := by decide +kernel
private theorem chunk32 : block 32=true := by decide +kernel
private theorem chunk33 : block 33=true := by decide +kernel
private theorem chunk34 : block 34=true := by decide +kernel
private theorem chunk35 : block 35=true := by decide +kernel
private theorem chunk36 : block 36=true := by decide +kernel
private theorem chunk37 : block 37=true := by decide +kernel
private theorem chunk38 : block 38=true := by decide +kernel
private theorem chunk39 : block 39=true := by decide +kernel
private theorem chunk40 : block 40=true := by decide +kernel
private theorem chunk41 : block 41=true := by decide +kernel
private theorem chunk42 : block 42=true := by decide +kernel
private theorem chunk43 : block 43=true := by decide +kernel
private theorem chunk44 : block 44=true := by decide +kernel
private theorem chunk45 : block 45=true := by decide +kernel
private theorem chunk46 : block 46=true := by decide +kernel
private theorem chunk47 : block 47=true := by decide +kernel
private theorem chunk48 : block 48=true := by decide +kernel
private theorem chunk49 : block 49=true := by decide +kernel
private theorem chunk50 : block 50=true := by decide +kernel
private theorem chunk51 : block 51=true := by decide +kernel
private theorem chunk52 : block 52=true := by decide +kernel
private theorem chunk53 : block 53=true := by decide +kernel
private theorem chunk54 : block 54=true := by decide +kernel
private theorem chunk55 : block 55=true := by decide +kernel
private theorem chunk56 : block 56=true := by decide +kernel
private theorem chunk57 : block 57=true := by decide +kernel
private theorem chunk58 : block 58=true := by decide +kernel
private theorem chunk59 : block 59=true := by decide +kernel
private theorem chunk60 : block 60=true := by decide +kernel
private theorem chunk61 : block 61=true := by decide +kernel
private theorem chunk62 : block 62=true := by decide +kernel
private theorem chunk63 : block 63=true := by decide +kernel
theorem allBlocks : ∀ i : Fin 64, block i.val=true := by
  intro i
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 ∨ i.val=32 ∨ i.val=33 ∨ i.val=34 ∨ i.val=35 ∨ i.val=36 ∨ i.val=37 ∨ i.val=38 ∨ i.val=39 ∨ i.val=40 ∨ i.val=41 ∨ i.val=42 ∨ i.val=43 ∨ i.val=44 ∨ i.val=45 ∨ i.val=46 ∨ i.val=47 ∨ i.val=48 ∨ i.val=49 ∨ i.val=50 ∨ i.val=51 ∨ i.val=52 ∨ i.val=53 ∨ i.val=54 ∨ i.val=55 ∨ i.val=56 ∨ i.val=57 ∨ i.val=58 ∨ i.val=59 ∨ i.val=60 ∨ i.val=61 ∨ i.val=62 ∨ i.val=63 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31
  · exact chunk32
  · exact chunk33
  · exact chunk34
  · exact chunk35
  · exact chunk36
  · exact chunk37
  · exact chunk38
  · exact chunk39
  · exact chunk40
  · exact chunk41
  · exact chunk42
  · exact chunk43
  · exact chunk44
  · exact chunk45
  · exact chunk46
  · exact chunk47
  · exact chunk48
  · exact chunk49
  · exact chunk50
  · exact chunk51
  · exact chunk52
  · exact chunk53
  · exact chunk54
  · exact chunk55
  · exact chunk56
  · exact chunk57
  · exact chunk58
  · exact chunk59
  · exact chunk60
  · exact chunk61
  · exact chunk62
  · exact chunk63
theorem twenty {Y : Nat} (small : Y<2^20) (res : Y%64=22) : search Y 25=true := by
  have h := List.all_eq_true.mp (allBlocks ⟨(Y/64)/256,by omega⟩)
    ((Y/64)%256) (List.mem_range.mpr (by omega))
  change search (64*(256*(Y/64/256)+Y/64%256)+22) 25=true at h
  rwa [show 64*(256*(Y/64/256)+Y/64%256)+22=Y by omega] at h

#print axioms twenty
end DiagonalLedger
