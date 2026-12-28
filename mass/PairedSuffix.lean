import PairedSearch
open Ruliology.CellularAutomata Rule30ZeroCoastBridge Endpoint
namespace Paired
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
private theorem cfalse0 : Cover false 0 [0] := base false
private theorem cfalse1 : Cover false 1 [1] := grow false cfalse0 (by decide +kernel)
private theorem cfalse2 : Cover false 2 [1] := grow false cfalse1 (by decide +kernel)
private theorem cfalse3 : Cover false 3 [5] := grow false cfalse2 (by decide +kernel)
private theorem cfalse4 : Cover false 4 [13] := grow false cfalse3 (by decide +kernel)
private theorem cfalse5 : Cover false 5 [13, 29] := grow false cfalse4 (by decide +kernel)
private theorem cfalse6 : Cover false 6 [13, 61] := grow false cfalse5 (by decide +kernel)
private theorem cfalse7 : Cover false 7 [13, 125] := grow false cfalse6 (by decide +kernel)
private theorem cfalse8 : Cover false 8 [13, 125] := grow false cfalse7 (by decide +kernel)
private theorem cfalse9 : Cover false 9 [269, 125] := grow false cfalse8 (by decide +kernel)
private theorem cfalse10 : Cover false 10 [269, 125] := grow false cfalse9 (by decide +kernel)
private theorem cfalse11 : Cover false 11 [269, 1293, 125] := grow false cfalse10 (by decide +kernel)
private theorem cfalse12 : Cover false 12 [269, 1293, 125] := grow false cfalse11 (by decide +kernel)
private theorem dfalse12 : Dead false 12 := close false (by decide) cfalse12 (by decide +kernel)
private theorem cfalse13 : Cover false 13 [269, 5389, 4221] := grow false cfalse12 (by decide +kernel)
private theorem dfalse13 : Dead false 13 := close false (by decide) cfalse13 (by decide +kernel)
private theorem cfalse14 : Cover false 14 [269, 5389, 4221] := grow false cfalse13 (by decide +kernel)
private theorem dfalse14 : Dead false 14 := close false (by decide) cfalse14 (by decide +kernel)
private theorem cfalse15 : Cover false 15 [16653, 5389, 4221, 20605] := grow false cfalse14 (by decide +kernel)
private theorem dfalse15 : Dead false 15 := close false (by decide) cfalse15 (by decide +kernel)
private theorem cfalse16 : Cover false 16 [16653, 38157, 4221, 20605] := grow false cfalse15 (by decide +kernel)
private theorem dfalse16 : Dead false 16 := close false (by decide) cfalse16 (by decide +kernel)
private theorem cfalse17 : Cover false 17 [16653, 82189, 103693, 69757, 20605] := grow false cfalse16 (by decide +kernel)
private theorem dfalse17 : Dead false 17 := close false (by decide) cfalse17 (by decide +kernel)
private theorem cfalse18 : Cover false 18 [147725, 82189, 103693, 200829, 20605] := grow false cfalse17 (by decide +kernel)
private theorem dfalse18 : Dead false 18 := close false (by decide) cfalse18 (by decide +kernel)
private theorem cfalse19 : Cover false 19 [409869, 344333, 103693, 200829, 282749] := grow false cfalse18 (by decide +kernel)
private theorem dfalse19 : Dead false 19 := close false (by decide) cfalse19 (by decide +kernel)
private theorem cfalse20 : Cover false 20 [409869, 344333, 627981, 725117, 282749] := grow false cfalse19 (by decide +kernel)
private theorem dfalse20 : Dead false 20 := close false (by decide) cfalse20 (by decide +kernel)
private theorem cfalse21 : Cover false 21 [409869, 344333, 627981, 1676557, 725117, 282749, 1331325] := grow false cfalse20 (by decide +kernel)
private theorem dfalse21 : Dead false 21 := close false (by decide) cfalse21 (by decide +kernel)
private theorem cfalse22 : Cover false 22 [2507021, 344333, 627981, 1676557, 725117, 282749, 1331325] := grow false cfalse21 (by decide +kernel)
private theorem dfalse22 : Dead false 22 := close false (by decide) cfalse22 (by decide +kernel)
private theorem cfalse23 : Cover false 23 [2507021, 6701325, 4538637, 4822285, 1676557, 4919421, 4477053, 1331325] := grow false cfalse22 (by decide +kernel)
private theorem dfalse23 : Dead false 23 := close false (by decide) cfalse23 (by decide +kernel)
private theorem cfalse24 : Cover false 24 [2507021, 15089933, 4538637, 13210893, 1676557, 4919421, 12865661, 1331325] := grow false cfalse23 (by decide +kernel)
private theorem dfalse24 : Dead false 24 := close false (by decide) cfalse24 (by decide +kernel)
private theorem cfalse25 : Cover false 25 [2507021, 15089933, 21315853, 29988109, 18453773, 4919421, 21696637, 29642877, 18108541] := grow false cfalse24 (by decide +kernel)
private theorem dfalse25 : Dead false 25 := close false (by decide) cfalse25 (by decide +kernel)
private theorem cfalse26 : Cover false 26 [36061453, 15089933, 54870285, 63542541, 52008205, 38473853, 55251069, 29642877, 18108541] := grow false cfalse25 (by decide +kernel)
private theorem dfalse26 : Dead false 26 := close false (by decide) cfalse26 (by decide +kernel)
private theorem cfalse27 : Cover false 27 [36061453, 15089933, 54870285, 121979149, 63542541, 130651405, 52008205, 38473853, 122359933, 29642877, 96751741, 18108541] := grow false cfalse26 (by decide +kernel)
private theorem dfalse27 : Dead false 27 := close false (by decide) cfalse27 (by decide +kernel)
def witnessfalse := 4919421 + 2^24 * deepTips[0]!
theorem edgefalse : witnessfalse >>> 24 ∈ deepTips ∧ SurvivesTo (small false witnessfalse) 187 := by decide +kernel
theorem deadfalse (n : Nat) (l : 12≤n) (h : n≤27) : Dead false n := by
  rcases (show n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=24 ∨ n=25 ∨ n=26 ∨ n=27 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dfalse12
  · exact dfalse13
  · exact dfalse14
  · exact dfalse15
  · exact dfalse16
  · exact dfalse17
  · exact dfalse18
  · exact dfalse19
  · exact dfalse20
  · exact dfalse21
  · exact dfalse22
  · exact dfalse23
  · exact dfalse24
  · exact dfalse25
  · exact dfalse26
  · exact dfalse27
private theorem ctrue0 : Cover true 0 [0] := base true
private theorem ctrue1 : Cover true 1 [1] := grow true ctrue0 (by decide +kernel)
private theorem ctrue2 : Cover true 2 [1] := grow true ctrue1 (by decide +kernel)
private theorem ctrue3 : Cover true 3 [5] := grow true ctrue2 (by decide +kernel)
private theorem ctrue4 : Cover true 4 [13] := grow true ctrue3 (by decide +kernel)
private theorem ctrue5 : Cover true 5 [13, 29] := grow true ctrue4 (by decide +kernel)
private theorem ctrue6 : Cover true 6 [45, 61] := grow true ctrue5 (by decide +kernel)
private theorem ctrue7 : Cover true 7 [109, 125] := grow true ctrue6 (by decide +kernel)
private theorem ctrue8 : Cover true 8 [109, 125] := grow true ctrue7 (by decide +kernel)
private theorem ctrue9 : Cover true 9 [109, 381] := grow true ctrue8 (by decide +kernel)
private theorem ctrue10 : Cover true 10 [109, 893] := grow true ctrue9 (by decide +kernel)
private theorem ctrue11 : Cover true 11 [1133, 893, 1917] := grow true ctrue10 (by decide +kernel)
private theorem ctrue12 : Cover true 12 [3181, 893, 3965] := grow true ctrue11 (by decide +kernel)
private theorem ctrue13 : Cover true 13 [3181, 893, 8061] := grow true ctrue12 (by decide +kernel)
private theorem ctrue14 : Cover true 14 [11373, 893, 8061] := grow true ctrue13 (by decide +kernel)
private theorem ctrue15 : Cover true 15 [11373, 27757, 17277, 8061] := grow true ctrue14 (by decide +kernel)
private theorem ctrue16 : Cover true 16 [44141, 27757, 17277, 8061] := grow true ctrue15 (by decide +kernel)
private theorem ctrue17 : Cover true 17 [109677, 27757, 17277, 82813, 8061] := grow true ctrue16 (by decide +kernel)
private theorem ctrue18 : Cover true 18 [240749, 158829, 17277, 82813, 8061] := grow true ctrue17 (by decide +kernel)
private theorem dtrue18 : Dead true 18 := close true (by decide) ctrue18 (by decide +kernel)
private theorem ctrue19 : Cover true 19 [240749, 420973, 17277, 344957, 270205] := grow true ctrue18 (by decide +kernel)
private theorem dtrue19 : Dead true 19 := close true (by decide) ctrue19 (by decide +kernel)
private theorem ctrue20 : Cover true 20 [765037, 420973, 17277, 344957, 270205] := grow true ctrue19 (by decide +kernel)
private theorem dtrue20 : Dead true 20 := close true (by decide) ctrue20 (by decide +kernel)
private theorem ctrue21 : Cover true 21 [765037, 420973, 1469549, 1065853, 344957, 270205, 1318781] := grow true ctrue20 (by decide +kernel)
private theorem dtrue21 : Dead true 21 := close true (by decide) ctrue21 (by decide +kernel)
private theorem ctrue22 : Cover true 22 [765037, 420973, 1469549, 1065853, 2442109, 270205, 1318781] := grow true ctrue21 (by decide +kernel)
private theorem dtrue22 : Dead true 22 := close true (by decide) ctrue22 (by decide +kernel)
private theorem ctrue23 : Cover true 23 [765037, 420973, 1469549, 1065853, 5260157, 6636413, 4464509, 1318781] := grow true ctrue22 (by decide +kernel)
private theorem dtrue23 : Dead true 23 := close true (by decide) ctrue23 (by decide +kernel)
private theorem ctrue24 : Cover true 24 [9153645, 420973, 1469549, 9454461, 5260157, 6636413, 12853117, 1318781] := grow true ctrue23 (by decide +kernel)
private theorem dtrue24 : Dead true 24 := close true (by decide) ctrue24 (by decide +kernel)
private theorem ctrue25 : Cover true 25 [9153645, 25930861, 420973, 18246765, 26231677, 22037373, 6636413, 12853117, 18095997] := grow true ctrue24 (by decide +kernel)
private theorem dtrue25 : Dead true 25 := close true (by decide) ctrue25 (by decide +kernel)
private theorem ctrue26 : Cover true 26 [9153645, 25930861, 420973, 18246765, 26231677, 22037373, 40190845, 46407549, 18095997] := grow true ctrue25 (by decide +kernel)
private theorem dtrue26 : Dead true 26 := close true (by decide) ctrue26 (by decide +kernel)
private theorem ctrue27 : Cover true 27 [76262509, 93039725, 67529837, 18246765, 85355629, 26231677, 22037373, 40190845, 107299709, 46407549, 18095997, 85204861] := grow true ctrue26 (by decide +kernel)
private theorem dtrue27 : Dead true 27 := close true (by decide) ctrue27 (by decide +kernel)
private theorem ctrue28 : Cover true 28 [76262509, 93039725, 67529837, 152464493, 85355629, 160449405, 22037373, 40190845, 107299709, 46407549, 18095997, 85204861] := grow true ctrue27 (by decide +kernel)
private theorem dtrue28 : Dead true 28 := close true (by decide) ctrue28 (by decide +kernel)
private theorem ctrue29 : Cover true 29 [76262509, 361475181, 67529837, 420899949, 353791085, 160449405, 428884861, 290472829, 308626301, 107299709, 314843005, 286531453, 85204861] := grow true ctrue28 (by decide +kernel)
private theorem dtrue29 : Dead true 29 := close true (by decide) ctrue29 (by decide +kernel)
private theorem ctrue30 : Cover true 30 [76262509, 898346093, 604400749, 420899949, 353791085, 160449405, 965755773, 290472829, 845497213, 107299709, 314843005, 823402365, 85204861] := grow true ctrue29 (by decide +kernel)
private theorem dtrue30 : Dead true 30 := close true (by decide) ctrue30 (by decide +kernel)
private theorem ctrue31 : Cover true 31 [1150004333, 898346093, 1972087917, 604400749, 1678142573, 420899949, 1427532909, 160449405, 965755773, 1364214653, 1919239037, 1181041533, 314843005, 1388584829, 1897144189, 1158946685] := grow true ctrue30 (by decide +kernel)
private theorem dtrue31 : Dead true 31 := close true (by decide) ctrue31 (by decide +kernel)
private theorem ctrue32 : Cover true 32 [3297487981, 3045829741, 4119571565, 604400749, 1678142573, 420899949, 3575016557, 2307933053, 965755773, 3511698301, 4066722685, 3328525181, 2462326653, 3536068477, 1897144189, 1158946685] := grow true ctrue31 (by decide +kernel)
private theorem dtrue32 : Dead true 32 := close true (by decide) ctrue32 (by decide +kernel)
private theorem ctrue33 : Cover true 33 [3297487981, 3045829741, 4119571565, 4899368045, 5973109869, 420899949, 3575016557, 7869983853, 2307933053, 965755773, 3511698301, 7806665597, 4066722685, 8361689981, 3328525181, 2462326653, 7831035773, 1897144189, 6192111485, 1158946685] := grow true ctrue32 (by decide +kernel)
private theorem dtrue33 : Dead true 33 := close true (by decide) ctrue33 (by decide +kernel)
def witnesstrue := 314843005 + 2^30 * deepTips[0]!
theorem edgetrue : witnesstrue >>> 30 ∈ deepTips ∧ SurvivesTo (small true witnesstrue) 181 := by decide +kernel
theorem deadtrue (n : Nat) (l : 18≤n) (h : n≤33) : Dead true n := by
  rcases (show n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=29 ∨ n=30 ∨ n=31 ∨ n=32 ∨ n=33 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dtrue18
  · exact dtrue19
  · exact dtrue20
  · exact dtrue21
  · exact dtrue22
  · exact dtrue23
  · exact dtrue24
  · exact dtrue25
  · exact dtrue26
  · exact dtrue27
  · exact dtrue28
  · exact dtrue29
  · exact dtrue30
  · exact dtrue31
  · exact dtrue32
  · exact dtrue33
end Paired
