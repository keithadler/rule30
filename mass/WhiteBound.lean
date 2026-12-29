import WhiteTree
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace DiagonalLedger
set_option maxRecDepth 8000
set_option maxHeartbeats 48000000
private theorem node33110_7 : tree 54 13 13 33110=true := by decide +kernel
private theorem node4227414_7 : tree 54 13 13 4227414=true := by decide +kernel
private theorem node33110_6 : tree 54 14 12 33110=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node33110_7,node4227414_7⟩
private theorem node2130262_7 : tree 54 13 13 2130262=true := by decide +kernel
private theorem node6324566_7 : tree 54 13 13 6324566=true := by decide +kernel
private theorem node2130262_6 : tree 54 14 12 2130262=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node2130262_7,node6324566_7⟩
private theorem node33110_5 : tree 54 15 11 33110=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node33110_6,node2130262_6⟩
private theorem node1081686_7 : tree 54 13 13 1081686=true := by decide +kernel
private theorem node5275990_7 : tree 54 13 13 5275990=true := by decide +kernel
private theorem node1081686_6 : tree 54 14 12 1081686=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1081686_7,node5275990_7⟩
private theorem node3178838_6 : tree 54 14 12 3178838=true := by decide +kernel
private theorem node1081686_5 : tree 54 15 11 1081686=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1081686_6,node3178838_6⟩
private theorem node33110_4 : tree 54 16 10 33110=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node33110_5,node1081686_5⟩
private theorem node557398_4 : tree 54 16 10 557398=true := by decide +kernel
private theorem node33110_3 : tree 54 17 9 33110=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node33110_4,node557398_4⟩
private theorem node295254_7 : tree 54 13 13 295254=true := by decide +kernel
private theorem node4489558_7 : tree 54 13 13 4489558=true := by decide +kernel
private theorem node295254_6 : tree 54 14 12 295254=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node295254_7,node4489558_7⟩
private theorem node2392406_7 : tree 54 13 13 2392406=true := by decide +kernel
private theorem node6586710_7 : tree 54 13 13 6586710=true := by decide +kernel
private theorem node2392406_6 : tree 54 14 12 2392406=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node2392406_7,node6586710_7⟩
private theorem node295254_5 : tree 54 15 11 295254=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node295254_6,node2392406_6⟩
private theorem node1343830_5 : tree 54 15 11 1343830=true := by decide +kernel
private theorem node295254_4 : tree 54 16 10 295254=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node295254_5,node1343830_5⟩
private theorem node819542_6 : tree 54 14 12 819542=true := by decide +kernel
private theorem node2916694_7 : tree 54 13 13 2916694=true := by decide +kernel
private theorem node7110998_7 : tree 54 13 13 7110998=true := by decide +kernel
private theorem node2916694_6 : tree 54 14 12 2916694=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node2916694_7,node7110998_7⟩
private theorem node819542_5 : tree 54 15 11 819542=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node819542_6,node2916694_6⟩
private theorem node1868118_7 : tree 54 13 13 1868118=true := by decide +kernel
private theorem node6062422_7 : tree 54 13 13 6062422=true := by decide +kernel
private theorem node1868118_6 : tree 54 14 12 1868118=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1868118_7,node6062422_7⟩
private theorem node3965270_7 : tree 54 13 13 3965270=true := by decide +kernel
private theorem node8159574_7 : tree 54 13 13 8159574=true := by decide +kernel
private theorem node3965270_6 : tree 54 14 12 3965270=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node3965270_7,node8159574_7⟩
private theorem node1868118_5 : tree 54 15 11 1868118=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1868118_6,node3965270_6⟩
private theorem node819542_4 : tree 54 16 10 819542=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node819542_5,node1868118_5⟩
private theorem node295254_3 : tree 54 17 9 295254=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node295254_4,node819542_4⟩
private theorem node33110_2 : tree 54 18 8 33110=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node33110_3,node295254_3⟩
private theorem node164182_3 : tree 54 17 9 164182=true := by decide +kernel
private theorem node426326_5 : tree 54 15 11 426326=true := by decide +kernel
private theorem node1474902_7 : tree 54 13 13 1474902=true := by decide +kernel
private theorem node5669206_7 : tree 54 13 13 5669206=true := by decide +kernel
private theorem node1474902_6 : tree 54 14 12 1474902=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1474902_7,node5669206_7⟩
private theorem node3572054_7 : tree 54 13 13 3572054=true := by decide +kernel
private theorem node7766358_7 : tree 54 13 13 7766358=true := by decide +kernel
private theorem node3572054_6 : tree 54 14 12 3572054=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node3572054_7,node7766358_7⟩
private theorem node1474902_5 : tree 54 15 11 1474902=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1474902_6,node3572054_6⟩
private theorem node426326_4 : tree 54 16 10 426326=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node426326_5,node1474902_5⟩
private theorem node950614_6 : tree 54 14 12 950614=true := by decide +kernel
private theorem node3047766_7 : tree 54 13 13 3047766=true := by decide +kernel
private theorem node7242070_7 : tree 54 13 13 7242070=true := by decide +kernel
private theorem node3047766_6 : tree 54 14 12 3047766=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node3047766_7,node7242070_7⟩
private theorem node950614_5 : tree 54 15 11 950614=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node950614_6,node3047766_6⟩
private theorem node1999190_7 : tree 54 13 13 1999190=true := by decide +kernel
private theorem node6193494_7 : tree 54 13 13 6193494=true := by decide +kernel
private theorem node1999190_6 : tree 54 14 12 1999190=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1999190_7,node6193494_7⟩
private theorem node4096342_7 : tree 54 13 13 4096342=true := by decide +kernel
private theorem node8290646_7 : tree 54 13 13 8290646=true := by decide +kernel
private theorem node4096342_6 : tree 54 14 12 4096342=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node4096342_7,node8290646_7⟩
private theorem node1999190_5 : tree 54 15 11 1999190=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1999190_6,node4096342_6⟩
private theorem node950614_4 : tree 54 16 10 950614=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node950614_5,node1999190_5⟩
private theorem node426326_3 : tree 54 17 9 426326=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node426326_4,node950614_4⟩
private theorem node164182_2 : tree 54 18 8 164182=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node164182_3,node426326_3⟩
private theorem node33110_1 : tree 54 19 7 33110=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node33110_2,node164182_2⟩
private theorem node98646_2 : tree 54 18 8 98646=true := by decide +kernel
private theorem node229718_7 : tree 54 13 13 229718=true := by decide +kernel
private theorem node4424022_7 : tree 54 13 13 4424022=true := by decide +kernel
private theorem node229718_6 : tree 54 14 12 229718=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node229718_7,node4424022_7⟩
private theorem node2326870_7 : tree 54 13 13 2326870=true := by decide +kernel
private theorem node6521174_7 : tree 54 13 13 6521174=true := by decide +kernel
private theorem node2326870_6 : tree 54 14 12 2326870=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node2326870_7,node6521174_7⟩
private theorem node229718_5 : tree 54 15 11 229718=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node229718_6,node2326870_6⟩
private theorem node1278294_7 : tree 54 13 13 1278294=true := by decide +kernel
private theorem node5472598_7 : tree 54 13 13 5472598=true := by decide +kernel
private theorem node1278294_6 : tree 54 14 12 1278294=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1278294_7,node5472598_7⟩
private theorem node3375446_6 : tree 54 14 12 3375446=true := by decide +kernel
private theorem node1278294_5 : tree 54 15 11 1278294=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1278294_6,node3375446_6⟩
private theorem node229718_4 : tree 54 16 10 229718=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node229718_5,node1278294_5⟩
private theorem node754006_4 : tree 54 16 10 754006=true := by decide +kernel
private theorem node229718_3 : tree 54 17 9 229718=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node229718_4,node754006_4⟩
private theorem node491862_6 : tree 54 14 12 491862=true := by decide +kernel
private theorem node2589014_7 : tree 54 13 13 2589014=true := by decide +kernel
private theorem node6783318_7 : tree 54 13 13 6783318=true := by decide +kernel
private theorem node2589014_6 : tree 54 14 12 2589014=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node2589014_7,node6783318_7⟩
private theorem node491862_5 : tree 54 15 11 491862=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node491862_6,node2589014_6⟩
private theorem node1540438_5 : tree 54 15 11 1540438=true := by decide +kernel
private theorem node491862_4 : tree 54 16 10 491862=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node491862_5,node1540438_5⟩
private theorem node1016150_7 : tree 54 13 13 1016150=true := by decide +kernel
private theorem node5210454_7 : tree 54 13 13 5210454=true := by decide +kernel
private theorem node1016150_6 : tree 54 14 12 1016150=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1016150_7,node5210454_7⟩
private theorem node3113302_7 : tree 54 13 13 3113302=true := by decide +kernel
private theorem node7307606_7 : tree 54 13 13 7307606=true := by decide +kernel
private theorem node3113302_6 : tree 54 14 12 3113302=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node3113302_7,node7307606_7⟩
private theorem node1016150_5 : tree 54 15 11 1016150=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1016150_6,node3113302_6⟩
private theorem node2064726_7 : tree 54 13 13 2064726=true := by decide +kernel
private theorem node6259030_7 : tree 54 13 13 6259030=true := by decide +kernel
private theorem node2064726_6 : tree 54 14 12 2064726=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node2064726_7,node6259030_7⟩
private theorem node4161878_6 : tree 54 14 12 4161878=true := by decide +kernel
private theorem node2064726_5 : tree 54 15 11 2064726=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node2064726_6,node4161878_6⟩
private theorem node1016150_4 : tree 54 16 10 1016150=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node1016150_5,node2064726_5⟩
private theorem node491862_3 : tree 54 17 9 491862=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node491862_4,node1016150_4⟩
private theorem node229718_2 : tree 54 18 8 229718=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node229718_3,node491862_3⟩
private theorem node98646_1 : tree 54 19 7 98646=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node98646_2,node229718_2⟩
private theorem node33110_0 : tree 54 20 6 33110=true := by
  rw [tree, Bool.or_eq_true, Bool.and_eq_true]
  exact .inr ⟨node33110_1,node98646_1⟩
theorem verified : tree 54 20 6 33110=true := node33110_0
#print axioms verified
end DiagonalLedger
