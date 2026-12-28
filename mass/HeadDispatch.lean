import PhaseTransfer
import HeadCases
import HeadBoundary
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 MassFrontier Repeat84
namespace HeadOrbit
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem all_heads {r h : Nat} (hi : r<84) (head : h∈reps) : Kill r h := by
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at head
  rcases head with rfl|rfl
  · rcases r with _|r
    · exact c0_0
    rcases r with _|r
    · exact c0_1
    rcases r with _|r
    · exact c0_2
    rcases r with _|r
    · exact c0_3
    rcases r with _|r
    · exact c0_4
    rcases r with _|r
    · exact c0_5
    rcases r with _|r
    · exact c0_6
    rcases r with _|r
    · exact c0_7
    rcases r with _|r
    · exact c0_8
    rcases r with _|r
    · exact c0_9
    rcases r with _|r
    · exact c0_10
    rcases r with _|r
    · exact c0_11
    rcases r with _|r
    · exact c0_12
    rcases r with _|r
    · exact c0_13
    rcases r with _|r
    · exact c0_14
    rcases r with _|r
    · exact c0_15
    rcases r with _|r
    · exact c0_16
    rcases r with _|r
    · exact c0_17
    rcases r with _|r
    · exact c0_18
    rcases r with _|r
    · exact c0_19
    rcases r with _|r
    · exact c0_20
    rcases r with _|r
    · exact c0_21
    rcases r with _|r
    · exact c0_22
    rcases r with _|r
    · exact c0_23
    rcases r with _|r
    · exact c0_24
    rcases r with _|r
    · exact c0_25
    rcases r with _|r
    · exact c0_26
    rcases r with _|r
    · exact c0_27
    rcases r with _|r
    · exact c0_28
    rcases r with _|r
    · exact c0_29
    rcases r with _|r
    · exact c0_30
    rcases r with _|r
    · exact c0_31
    rcases r with _|r
    · exact c0_32
    rcases r with _|r
    · exact c0_33
    rcases r with _|r
    · exact c0_34
    rcases r with _|r
    · exact c0_35
    rcases r with _|r
    · exact c0_36
    rcases r with _|r
    · exact c0_37
    rcases r with _|r
    · exact c0_38
    rcases r with _|r
    · exact c0_39
    rcases r with _|r
    · exact c0_40
    rcases r with _|r
    · exact c0_41
    rcases r with _|r
    · exact c0_42
    rcases r with _|r
    · exact c0_43
    rcases r with _|r
    · exact c0_44
    rcases r with _|r
    · exact c0_45
    rcases r with _|r
    · exact c0_46
    rcases r with _|r
    · exact c0_47
    rcases r with _|r
    · exact c0_48
    rcases r with _|r
    · exact c0_49
    rcases r with _|r
    · exact c0_50
    rcases r with _|r
    · exact c0_51
    rcases r with _|r
    · exact c0_52
    rcases r with _|r
    · exact c0_53
    rcases r with _|r
    · exact c0_54
    rcases r with _|r
    · exact c0_55
    rcases r with _|r
    · exact c0_56
    rcases r with _|r
    · exact c0_57
    rcases r with _|r
    · exact c0_58
    rcases r with _|r
    · exact c0_59
    rcases r with _|r
    · exact c0_60
    rcases r with _|r
    · exact c0_61
    rcases r with _|r
    · exact c0_62
    rcases r with _|r
    · exact c0_63
    rcases r with _|r
    · exact c0_64
    rcases r with _|r
    · exact c0_65
    rcases r with _|r
    · exact c0_66
    rcases r with _|r
    · exact c0_67
    rcases r with _|r
    · exact c0_68
    rcases r with _|r
    · exact c0_69
    rcases r with _|r
    · exact c0_70
    rcases r with _|r
    · exact c0_71
    rcases r with _|r
    · exact c0_72
    rcases r with _|r
    · exact c0_73
    rcases r with _|r
    · exact c0_74
    rcases r with _|r
    · exact c0_75
    rcases r with _|r
    · exact c0_76
    rcases r with _|r
    · exact c0_77
    rcases r with _|r
    · exact c0_78
    rcases r with _|r
    · exact c0_79
    rcases r with _|r
    · exact c0_80
    rcases r with _|r
    · exact c0_81
    rcases r with _|r
    · exact c0_82
    rcases r with _|r
    · exact c0_83
    omega
  · rcases r with _|r
    · exact c1_0
    rcases r with _|r
    · exact c1_1
    rcases r with _|r
    · exact c1_2
    rcases r with _|r
    · exact c1_3
    rcases r with _|r
    · exact c1_4
    rcases r with _|r
    · exact c1_5
    rcases r with _|r
    · exact c1_6
    rcases r with _|r
    · exact c1_7
    rcases r with _|r
    · exact c1_8
    rcases r with _|r
    · exact c1_9
    rcases r with _|r
    · exact c1_10
    rcases r with _|r
    · exact c1_11
    rcases r with _|r
    · exact c1_12
    rcases r with _|r
    · exact c1_13
    rcases r with _|r
    · exact c1_14
    rcases r with _|r
    · exact c1_15
    rcases r with _|r
    · exact c1_16
    rcases r with _|r
    · exact c1_17
    rcases r with _|r
    · exact c1_18
    rcases r with _|r
    · exact c1_19
    rcases r with _|r
    · exact c1_20
    rcases r with _|r
    · exact c1_21
    rcases r with _|r
    · exact c1_22
    rcases r with _|r
    · exact c1_23
    rcases r with _|r
    · exact c1_24
    rcases r with _|r
    · exact c1_25
    rcases r with _|r
    · exact c1_26
    rcases r with _|r
    · exact c1_27
    rcases r with _|r
    · exact c1_28
    rcases r with _|r
    · exact c1_29
    rcases r with _|r
    · exact c1_30
    rcases r with _|r
    · exact c1_31
    rcases r with _|r
    · exact c1_32
    rcases r with _|r
    · exact c1_33
    rcases r with _|r
    · exact c1_34
    rcases r with _|r
    · exact c1_35
    rcases r with _|r
    · exact c1_36
    rcases r with _|r
    · exact c1_37
    rcases r with _|r
    · exact c1_38
    rcases r with _|r
    · exact c1_39
    rcases r with _|r
    · exact c1_40
    rcases r with _|r
    · exact c1_41
    rcases r with _|r
    · exact c1_42
    rcases r with _|r
    · exact c1_43
    rcases r with _|r
    · exact c1_44
    rcases r with _|r
    · exact c1_45
    rcases r with _|r
    · exact c1_46
    rcases r with _|r
    · exact c1_47
    rcases r with _|r
    · exact c1_48
    rcases r with _|r
    · exact c1_49
    rcases r with _|r
    · exact c1_50
    rcases r with _|r
    · exact c1_51
    rcases r with _|r
    · exact c1_52
    rcases r with _|r
    · exact c1_53
    rcases r with _|r
    · exact c1_54
    rcases r with _|r
    · exact c1_55
    rcases r with _|r
    · exact c1_56
    rcases r with _|r
    · exact c1_57
    rcases r with _|r
    · exact c1_58
    rcases r with _|r
    · exact c1_59
    rcases r with _|r
    · exact c1_60
    rcases r with _|r
    · exact c1_61
    rcases r with _|r
    · exact c1_62
    rcases r with _|r
    · exact c1_63
    rcases r with _|r
    · exact c1_64
    rcases r with _|r
    · exact c1_65
    rcases r with _|r
    · exact c1_66
    rcases r with _|r
    · exact c1_67
    rcases r with _|r
    · exact c1_68
    rcases r with _|r
    · exact c1_69
    rcases r with _|r
    · exact c1_70
    rcases r with _|r
    · exact c1_71
    rcases r with _|r
    · exact c1_72
    rcases r with _|r
    · exact c1_73
    rcases r with _|r
    · exact c1_74
    rcases r with _|r
    · exact c1_75
    rcases r with _|r
    · exact c1_76
    rcases r with _|r
    · exact c1_77
    rcases r with _|r
    · exact c1_78
    rcases r with _|r
    · exact c1_79
    rcases r with _|r
    · exact c1_80
    rcases r with _|r
    · exact c1_81
    rcases r with _|r
    · exact c1_82
    rcases r with _|r
    · exact c1_83
    omega
#print axioms all_heads


/-- The boundary q is the first bit of either selected head. -/
theorem deadline {q y : Nat} (wide : 1102≤q) (head : y >>> q ∈ reps)
    (p : Pattern y q) : ¬SurvivesTo y (q+19) := by
  let m := (q-1102)/84
  let r := (q-1102)%84
  have hi : r<84 := by unfold r; omega
  have e : q=1102+84*m+r := by unfold m r; omega
  generalize hx : y >>> q = h at head
  rw [e] at hx p ⊢
  rw [identify hi p hx]
  exact all_heads hi head m

theorem deviation {k h y : Nat} (wide : 1201≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : SurvivesTo y (k-80)) :
    ∃ i, i<k-173 ∧ readBit (iter F 74 y) i ≠ clock i := by
  apply Classical.byContradiction
  intro none
  apply deadline (q:=k-99) (y:=y) (by omega) (by rw [row.2.2.2.2]; exact head)
    ⟨row.2.2.2.1,fun i lt => Classical.byContradiction fun ne => none ⟨i,by omega,ne⟩⟩
  rwa [show k-99+19=k-80 by omega]
#print axioms deadline
#print axioms deviation
end HeadOrbit
