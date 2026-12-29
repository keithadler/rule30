import PartnerFast
namespace DiagonalLedger
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
private theorem part0 : slab 0=true := by decide +kernel
private theorem part1 : slab 1=true := by decide +kernel
private theorem part2 : slab 2=true := by decide +kernel
private theorem part3 : slab 3=true := by decide +kernel
private theorem part4 : slab 4=true := by decide +kernel
private theorem part5 : slab 5=true := by decide +kernel
private theorem part6 : slab 6=true := by decide +kernel
private theorem part7 : slab 7=true := by decide +kernel
private theorem part8 : slab 8=true := by decide +kernel
private theorem part9 : slab 9=true := by decide +kernel
private theorem part10 : slab 10=true := by decide +kernel
private theorem part11 : slab 11=true := by decide +kernel
private theorem part12 : slab 12=true := by decide +kernel
private theorem part13 : slab 13=true := by decide +kernel
private theorem part14 : slab 14=true := by decide +kernel
private theorem part15 : slab 15=true := by decide +kernel
private theorem part16 : slab 16=true := by decide +kernel
private theorem part17 : slab 17=true := by decide +kernel
private theorem part18 : slab 18=true := by decide +kernel
private theorem part19 : slab 19=true := by decide +kernel
private theorem part20 : slab 20=true := by decide +kernel
private theorem part21 : slab 21=true := by decide +kernel
private theorem part22 : slab 22=true := by decide +kernel
private theorem part23 : slab 23=true := by decide +kernel
private theorem part24 : slab 24=true := by decide +kernel
private theorem part25 : slab 25=true := by decide +kernel
private theorem part26 : slab 26=true := by decide +kernel
private theorem part27 : slab 27=true := by decide +kernel
private theorem part28 : slab 28=true := by decide +kernel
private theorem part29 : slab 29=true := by decide +kernel
private theorem part30 : slab 30=true := by decide +kernel
private theorem part31 : slab 31=true := by decide +kernel
private theorem part32 : slab 32=true := by decide +kernel
private theorem part33 : slab 33=true := by decide +kernel
private theorem part34 : slab 34=true := by decide +kernel
private theorem part35 : slab 35=true := by decide +kernel
private theorem part36 : slab 36=true := by decide +kernel
private theorem part37 : slab 37=true := by decide +kernel
private theorem part38 : slab 38=true := by decide +kernel
private theorem part39 : slab 39=true := by decide +kernel
private theorem part40 : slab 40=true := by decide +kernel
private theorem part41 : slab 41=true := by decide +kernel
private theorem part42 : slab 42=true := by decide +kernel
private theorem part43 : slab 43=true := by decide +kernel
private theorem part44 : slab 44=true := by decide +kernel
private theorem part45 : slab 45=true := by decide +kernel
private theorem part46 : slab 46=true := by decide +kernel
private theorem part47 : slab 47=true := by decide +kernel
private theorem part48 : slab 48=true := by decide +kernel
private theorem part49 : slab 49=true := by decide +kernel
private theorem part50 : slab 50=true := by decide +kernel
private theorem part51 : slab 51=true := by decide +kernel
private theorem part52 : slab 52=true := by decide +kernel
private theorem part53 : slab 53=true := by decide +kernel
private theorem part54 : slab 54=true := by decide +kernel
private theorem part55 : slab 55=true := by decide +kernel
private theorem part56 : slab 56=true := by decide +kernel
private theorem part57 : slab 57=true := by decide +kernel
private theorem part58 : slab 58=true := by decide +kernel
private theorem part59 : slab 59=true := by decide +kernel
private theorem part60 : slab 60=true := by decide +kernel
private theorem part61 : slab 61=true := by decide +kernel
private theorem part62 : slab 62=true := by decide +kernel
private theorem part63 : slab 63=true := by decide +kernel
theorem slabs : ∀ i : Fin 64, slab i.val=true := by
  intro i
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 ∨ i.val=32 ∨ i.val=33 ∨ i.val=34 ∨ i.val=35 ∨ i.val=36 ∨ i.val=37 ∨ i.val=38 ∨ i.val=39 ∨ i.val=40 ∨ i.val=41 ∨ i.val=42 ∨ i.val=43 ∨ i.val=44 ∨ i.val=45 ∨ i.val=46 ∨ i.val=47 ∨ i.val=48 ∨ i.val=49 ∨ i.val=50 ∨ i.val=51 ∨ i.val=52 ∨ i.val=53 ∨ i.val=54 ∨ i.val=55 ∨ i.val=56 ∨ i.val=57 ∨ i.val=58 ∨ i.val=59 ∨ i.val=60 ∨ i.val=61 ∨ i.val=62 ∨ i.val=63 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22
  · exact part23
  · exact part24
  · exact part25
  · exact part26
  · exact part27
  · exact part28
  · exact part29
  · exact part30
  · exact part31
  · exact part32
  · exact part33
  · exact part34
  · exact part35
  · exact part36
  · exact part37
  · exact part38
  · exact part39
  · exact part40
  · exact part41
  · exact part42
  · exact part43
  · exact part44
  · exact part45
  · exact part46
  · exact part47
  · exact part48
  · exact part49
  · exact part50
  · exact part51
  · exact part52
  · exact part53
  · exact part54
  · exact part55
  · exact part56
  · exact part57
  · exact part58
  · exact part59
  · exact part60
  · exact part61
  · exact part62
  · exact part63

theorem cover {Z : Nat} (small : Z<2^24) (low : Z%256=129) : miss Z 43=true := by
  have h := List.all_eq_true.mp (slabs ⟨Z/256/1024,by omega⟩) (Z/256%1024)
    (List.mem_range.mpr (by omega))
  change miss (256*(1024*(Z/256/1024)+Z/256%1024)+129) 43=true at h
  rwa [show 256*(1024*(Z/256/1024)+Z/256%1024)+129=Z by omega] at h

theorem exactDelay : miss 16006273 42=false ∧ miss 16006273 43=true := by decide +kernel
#print axioms cover
#print axioms exactDelay
end DiagonalLedger
