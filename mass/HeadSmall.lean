import HeadDispatch
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 MassFrontier Repeat84
namespace HeadOrbit
def small (q : Nat) := reps.all fun h =>
  !(accept (trace (join q (seed 0 0 % 2^q) h) (q+19)))
def chunk (a : Nat) := (List.range 16).all fun i => small (158+16*a+i)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048
theorem batch58 : chunk 58=true := by decide +kernel
theorem batch57 : chunk 57=true := by decide +kernel
theorem batch56 : chunk 56=true := by decide +kernel
theorem batch55 : chunk 55=true := by decide +kernel
theorem batch54 : chunk 54=true := by decide +kernel
theorem batch53 : chunk 53=true := by decide +kernel
theorem batch52 : chunk 52=true := by decide +kernel
theorem batch51 : chunk 51=true := by decide +kernel
theorem batch50 : chunk 50=true := by decide +kernel
theorem batch49 : chunk 49=true := by decide +kernel
theorem batch48 : chunk 48=true := by decide +kernel
theorem batch47 : chunk 47=true := by decide +kernel
theorem batch46 : chunk 46=true := by decide +kernel
theorem batch45 : chunk 45=true := by decide +kernel
theorem batch44 : chunk 44=true := by decide +kernel
theorem batch43 : chunk 43=true := by decide +kernel
theorem batch42 : chunk 42=true := by decide +kernel
theorem batch41 : chunk 41=true := by decide +kernel
theorem batch40 : chunk 40=true := by decide +kernel
theorem batch39 : chunk 39=true := by decide +kernel
theorem batch38 : chunk 38=true := by decide +kernel
theorem batch37 : chunk 37=true := by decide +kernel
theorem batch36 : chunk 36=true := by decide +kernel
theorem batch35 : chunk 35=true := by decide +kernel
theorem batch34 : chunk 34=true := by decide +kernel
theorem batch33 : chunk 33=true := by decide +kernel
theorem batch32 : chunk 32=true := by decide +kernel
theorem batch31 : chunk 31=true := by decide +kernel
theorem batch30 : chunk 30=true := by decide +kernel
theorem batch29 : chunk 29=true := by decide +kernel
theorem batch28 : chunk 28=true := by decide +kernel
theorem batch27 : chunk 27=true := by decide +kernel
theorem batch26 : chunk 26=true := by decide +kernel
theorem batch25 : chunk 25=true := by decide +kernel
theorem batch24 : chunk 24=true := by decide +kernel
theorem batch23 : chunk 23=true := by decide +kernel
theorem batch22 : chunk 22=true := by decide +kernel
theorem batch21 : chunk 21=true := by decide +kernel
theorem batch20 : chunk 20=true := by decide +kernel
theorem batch19 : chunk 19=true := by decide +kernel
theorem batch18 : chunk 18=true := by decide +kernel
theorem batch17 : chunk 17=true := by decide +kernel
theorem batch16 : chunk 16=true := by decide +kernel
theorem batch15 : chunk 15=true := by decide +kernel
theorem batch14 : chunk 14=true := by decide +kernel
theorem batch13 : chunk 13=true := by decide +kernel
theorem batch12 : chunk 12=true := by decide +kernel
theorem batch11 : chunk 11=true := by decide +kernel
theorem batch10 : chunk 10=true := by decide +kernel
theorem batch9 : chunk 9=true := by decide +kernel
theorem batch8 : chunk 8=true := by decide +kernel
theorem batch7 : chunk 7=true := by decide +kernel
theorem batch6 : chunk 6=true := by decide +kernel
theorem batch5 : chunk 5=true := by decide +kernel
theorem batch4 : chunk 4=true := by decide +kernel
theorem batch3 : chunk 3=true := by decide +kernel
theorem batch2 : chunk 2=true := by decide +kernel
theorem batch1 : chunk 1=true := by decide +kernel
theorem batch0 : chunk 0=true := by decide +kernel
theorem batches (a : Nat) (lt : a<59) : chunk a=true := by
  rcases a with _|a
  · exact batch0
  rcases a with _|a
  · exact batch1
  rcases a with _|a
  · exact batch2
  rcases a with _|a
  · exact batch3
  rcases a with _|a
  · exact batch4
  rcases a with _|a
  · exact batch5
  rcases a with _|a
  · exact batch6
  rcases a with _|a
  · exact batch7
  rcases a with _|a
  · exact batch8
  rcases a with _|a
  · exact batch9
  rcases a with _|a
  · exact batch10
  rcases a with _|a
  · exact batch11
  rcases a with _|a
  · exact batch12
  rcases a with _|a
  · exact batch13
  rcases a with _|a
  · exact batch14
  rcases a with _|a
  · exact batch15
  rcases a with _|a
  · exact batch16
  rcases a with _|a
  · exact batch17
  rcases a with _|a
  · exact batch18
  rcases a with _|a
  · exact batch19
  rcases a with _|a
  · exact batch20
  rcases a with _|a
  · exact batch21
  rcases a with _|a
  · exact batch22
  rcases a with _|a
  · exact batch23
  rcases a with _|a
  · exact batch24
  rcases a with _|a
  · exact batch25
  rcases a with _|a
  · exact batch26
  rcases a with _|a
  · exact batch27
  rcases a with _|a
  · exact batch28
  rcases a with _|a
  · exact batch29
  rcases a with _|a
  · exact batch30
  rcases a with _|a
  · exact batch31
  rcases a with _|a
  · exact batch32
  rcases a with _|a
  · exact batch33
  rcases a with _|a
  · exact batch34
  rcases a with _|a
  · exact batch35
  rcases a with _|a
  · exact batch36
  rcases a with _|a
  · exact batch37
  rcases a with _|a
  · exact batch38
  rcases a with _|a
  · exact batch39
  rcases a with _|a
  · exact batch40
  rcases a with _|a
  · exact batch41
  rcases a with _|a
  · exact batch42
  rcases a with _|a
  · exact batch43
  rcases a with _|a
  · exact batch44
  rcases a with _|a
  · exact batch45
  rcases a with _|a
  · exact batch46
  rcases a with _|a
  · exact batch47
  rcases a with _|a
  · exact batch48
  rcases a with _|a
  · exact batch49
  rcases a with _|a
  · exact batch50
  rcases a with _|a
  · exact batch51
  rcases a with _|a
  · exact batch52
  rcases a with _|a
  · exact batch53
  rcases a with _|a
  · exact batch54
  rcases a with _|a
  · exact batch55
  rcases a with _|a
  · exact batch56
  rcases a with _|a
  · exact batch57
  rcases a with _|a
  · exact batch58
  omega
#print axioms batches
end HeadOrbit
