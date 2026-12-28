import WaveCycle
import TenTiles
open Ruliology.CellularAutomata Rule30ZeroCoastBridge Endpoint Repeat84 WaveReturn
namespace FirstTen
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 4096
def endBits (r b : Nat) := join r (unit84%2^r) b
def ceiling (r b : Nat) := if r=5 ∧ b=EndpointBand.band[14]! >>> 1865 then 27 else 17
def Dies (r b : Nat) := ∀ m, ¬SurvivesTo (rep wave (m+1) (rim (endBits r b))) (84*m+(88+r+ceiling r b))
theorem dies {r b d n : Nat} (le : d≤ceiling r b)
    (ok : safeCycle (4+r+d) n (rim (endBits r b))=true) : Dies r b := by
  intro m live
  exact kills ok m (survivesTo_mono (by omega) live)

private theorem s6_0_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c6_0 : Dies 0 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_0_0)
private theorem s6_1_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c6_1 : Dies 1 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_1_0)
private theorem s6_2_0 : Checked 11 4 2006 2006 :=
  chunk (as:=[1110, 726, 1366, 2006]) (by decide +kernel)
private theorem c6_2 : Dies 2 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=5) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_2_0)
private theorem s6_3_0 : Checked 9 1 22 22 :=
  chunk (as:=[22]) (by decide +kernel)
private theorem c6_3 : Dies 3 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_3_0)
private theorem s6_4_0 : Checked 9 1 22 22 :=
  chunk (as:=[22]) (by decide +kernel)
private theorem c6_4 : Dies 4 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_4_0)
private theorem s6_5_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c6_5 : Dies 5 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_5_0)
private theorem s6_6_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c6_6 : Dies 6 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_6_0)
private theorem s6_7_0 : Checked 22 32 860438 860438 :=
  chunk (as:=[2113814, 2253078, 1507606, 1515798, 2507030, 3694870, 3211542, 1122582, 1327382, 3039510, 1769750, 205078, 1720598, 2908438, 2425110, 4006166, 1065238, 1204502, 459030, 2564374, 1458454, 2646294, 2162966, 2171158, 278806, 1990934, 721174, 1253654, 2769174, 1859862, 1376534, 860438]) (by decide +kernel)
private theorem c6_7 : Dies 7 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=11) (n:=32) (by decide +kernel) (close (by decide) (by decide +kernel) s6_7_0)
private theorem s6_8_0 : Checked 16 4 41238 41238 :=
  chunk (as:=[49430, 57622, 33046, 41238]) (by decide +kernel)
private theorem c6_8 : Dies 8 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=4) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_8_0)
private theorem s6_9_0 : Checked 23 4 94486 94486 :=
  chunk (as:=[5861654, 7434518, 2715926, 94486]) (by decide +kernel)
private theorem c6_9 : Dies 9 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=10) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_9_0)
private theorem s6_10_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c6_10 : Dies 10 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_10_0)
private theorem s6_11_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c6_11 : Dies 11 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_11_0)
private theorem s6_12_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c6_12 : Dies 12 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_12_0)
private theorem s6_13_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c6_13 : Dies 13 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_13_0)
private theorem s6_14_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c6_14 : Dies 14 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=5) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_14_0)
private theorem s6_15_0 : Checked 28 4 233664790 233664790 :=
  chunk (as:=[267219222, 32338198, 65892630, 233664790]) (by decide +kernel)
private theorem c6_15 : Dies 15 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=9) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_15_0)
private theorem s6_16_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c6_16 : Dies 16 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_16_0)
private theorem s6_17_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c6_17 : Dies 17 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_17_0)
private theorem s6_18_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c6_18 : Dies 18 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_18_0)
private theorem s6_19_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c6_19 : Dies 19 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_19_0)
private theorem s6_20_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c6_20 : Dies 20 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_20_0)
private theorem s6_21_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c6_21 : Dies 21 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_21_0)
private theorem s6_22_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c6_22 : Dies 22 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_22_0)
private theorem s6_23_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c6_23 : Dies 23 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_23_0)
private theorem s6_24_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c6_24 : Dies 24 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_24_0)
private theorem s6_25_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c6_25 : Dies 25 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_25_0)
private theorem s6_26_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c6_26 : Dies 26 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_26_0)
private theorem s6_27_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c6_27 : Dies 27 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_27_0)
private theorem s6_28_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c6_28 : Dies 28 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_28_0)
private theorem s6_29_0 : Checked 34 1 1391292694 1391292694 :=
  chunk (as:=[1391292694]) (by decide +kernel)
private theorem c6_29 : Dies 29 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_29_0)
private theorem s6_30_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c6_30 : Dies 30 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_30_0)
private theorem s6_31_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c6_31 : Dies 31 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_31_0)
private theorem s6_32_0 : Checked 38 1 9981227286 9981227286 :=
  chunk (as:=[9981227286]) (by decide +kernel)
private theorem c6_32 : Dies 32 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_32_0)
private theorem s6_33_0 : Checked 38 1 9981227286 9981227286 :=
  chunk (as:=[9981227286]) (by decide +kernel)
private theorem c6_33 : Dies 33 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_33_0)
private theorem s6_34_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c6_34 : Dies 34 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_34_0)
private theorem s6_35_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c6_35 : Dies 35 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_35_0)
private theorem s6_36_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c6_36 : Dies 36 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_36_0)
private theorem s6_37_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c6_37 : Dies 37 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_37_0)
private theorem s6_38_0 : Checked 47 4 12791803900182 12791803900182 :=
  chunk (as:=[91956641100054, 30383989944598, 74364455055638, 12791803900182]) (by decide +kernel)
private theorem c6_38 : Dies 38 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=5) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_38_0)
private theorem s6_39_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c6_39 : Dies 39 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_39_0)
private theorem s6_40_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c6_40 : Dies 40 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_40_0)
private theorem s6_41_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c6_41 : Dies 41 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_41_0)
private theorem s6_42_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c6_42 : Dies 42 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_42_0)
private theorem s6_43_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c6_43 : Dies 43 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_43_0)
private theorem s6_44_0 : Checked 53 4 835226501476630 835226501476630 :=
  chunk (as:=[2524076361740566, 1961126408319254, 3649976268583190, 835226501476630]) (by decide +kernel)
private theorem c6_44 : Dies 44 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=5) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_44_0)
private theorem s6_45_0 : Checked 58 4 274147428887523606 274147428887523606 :=
  chunk (as:=[166061037830631702, 202089834849595670, 238118631868559638, 274147428887523606]) (by decide +kernel)
private theorem c6_45 : Dies 45 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=9) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_45_0)
private theorem s6_46_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c6_46 : Dies 46 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_46_0)
private theorem s6_47_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c6_47 : Dies 47 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_47_0)
private theorem s6_48_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c6_48 : Dies 48 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_48_0)
private theorem s6_49_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c6_49 : Dies 49 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_49_0)
private theorem s6_50_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c6_50 : Dies 50 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_50_0)
private theorem s6_51_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c6_51 : Dies 51 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_51_0)
private theorem s6_52_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c6_52 : Dies 52 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_52_0)
private theorem s6_53_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c6_53 : Dies 53 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_53_0)
private theorem s6_54_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c6_54 : Dies 54 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_54_0)
private theorem s6_55_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c6_55 : Dies 55 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_55_0)
private theorem s6_56_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c6_56 : Dies 56 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_56_0)
private theorem s6_57_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c6_57 : Dies 57 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_57_0)
private theorem s6_58_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c6_58 : Dies 58 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_58_0)
private theorem s6_59_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c6_59 : Dies 59 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_59_0)
private theorem s6_60_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c6_60 : Dies 60 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_60_0)
private theorem s6_61_0 : Checked 66 1 4687675063710609686 4687675063710609686 :=
  chunk (as:=[4687675063710609686]) (by decide +kernel)
private theorem c6_61 : Dies 61 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_61_0)
private theorem s6_62_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c6_62 : Dies 62 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_62_0)
private theorem s6_63_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c6_63 : Dies 63 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_63_0)
private theorem s6_64_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c6_64 : Dies 64 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_64_0)
private theorem s6_65_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c6_65 : Dies 65 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_65_0)
private theorem s6_66_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c6_66 : Dies 66 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_66_0)
private theorem s6_67_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c6_67 : Dies 67 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_67_0)
private theorem s6_68_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c6_68 : Dies 68 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_68_0)
private theorem s6_69_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c6_69 : Dies 69 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_69_0)
private theorem s6_70_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c6_70 : Dies 70 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_70_0)
private theorem s6_71_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c6_71 : Dies 71 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_71_0)
private theorem s6_72_0 : Checked 82 4 2082088691274660801507606 2082088691274660801507606 :=
  chunk (as:=[268699961852717039448342, 873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606]) (by decide +kernel)
private theorem c6_72 : Dies 72 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=6) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_72_0)
private theorem s6_73_0 : Checked 83 4 8126717789347806675038486 8126717789347806675038486 :=
  chunk (as:=[3895477420696604563566870, 9335643608962435849744662, 7522254879540492087685398, 8126717789347806675038486]) (by decide +kernel)
private theorem c6_73 : Dies 73 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=6) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_73_0)
private theorem s6_74_0 : Checked 82 4 873162871660031626801430 873162871660031626801430 :=
  chunk (as:=[1477625781467346214154518, 2082088691274660801507606, 268699961852717039448342, 873162871660031626801430]) (by decide +kernel)
private theorem c6_74 : Dies 74 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=4) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_74_0)
private theorem s6_75_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c6_75 : Dies 75 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_75_0)
private theorem s6_76_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c6_76 : Dies 76 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_76_0)
private theorem s6_77_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c6_77 : Dies 77 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_77_0)
private theorem s6_78_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c6_78 : Dies 78 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_78_0)
private theorem s6_79_0 : Checked 88 4 299175608861569780485550358 299175608861569780485550358 :=
  chunk (as:=[260489982633901646894952726, 67061851495560978941964566, 28376225267892845351366934, 299175608861569780485550358]) (by decide +kernel)
private theorem c6_79 : Dies 79 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=5) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s6_79_0)
private theorem s6_80_0 : Checked 100 32 487583323572569380487653323030 1141215664315250165634390913302 :=
  chunk (as:=[450096951757958959038364217622, 316515484393820893750030594326, 985583390001341264199416639766, 823684044238550125122765549846, 397484500088330297355151438102, 192102510445640176122668609814, 89933771578368635309900263702, 842872114847473519383701975318, 50242319068781130245947093270, 332608704904530837323719209238, 682288080376423096849131204886, 592189256892184013716629319958, 782483852306083562848779071766, 81925846949241331656646553878, 492264284346117224652115636502, 76587230529823129221144080662, 960128247943535632296803397910, 1202880552522153170577803538710, 525069695387179801936942428438, 1195066056024164207592502817046, 36006008616999257084607164694, 1187406302031085917141564485910, 629675628706794435165918425366, 1164736525061672390857474273558, 827668663739999942882597105942, 763411838575843172988614439190, 1043766571847754137119675478294, 32640359135192129462225170710, 500233523349016860171778748694, 591957143134818004915085734166, 804225174246033053926694940950, 1141215664315250165634390913302]) (by decide +kernel)
private theorem s6_80_1 : Checked 100 32 1141215664315250165634390913302 566811486086833718081197273366 :=
  chunk (as:=[1103729292500639744185101807894, 613621093822312159725820408086, 609249618058585660630082875670, 1120789653667041391098555363606, 694590109516821563330941251862, 449594038616999273301686448406, 149354893464066888505058226454, 268467936619057071830508335382, 703874659811461915392684683542, 827784720618682947283368898838, 860551446033517856434605093142, 255469566206560578944067531030, 604220486648988803263305183510, 101732887577807416055032541462, 115930512403361621082781872406, 928289977558164758351741546774, 1059163451086366054288733335830, 1064231268122190579789101625622, 29893679673027691977292738838, 1135644934138465954397344854294, 55813049245565341482993152278, 811072530088330313572230721814, 1045623481906682207532024164630, 194191534261934255336560881942, 530563054311508676906807292182, 505920310404484075809596600598, 33607499790883832801990111510, 844729024906401589796050661654, 638882807748979450960480661782, 17552964906401557361892094230, 467505483560409619154133152022, 566811486086833718081197273366]) (by decide +kernel)
private theorem s6_80_2 : Checked 100 32 566811486086833718081197273366 1220443826829514503227934863638 :=
  chunk (as:=[1163150414386337997380259770646, 237287321879556556156486643990, 430986252401490901044608987414, 110630581610171086780869996822, 159800012545537284574519587094, 271330672959904513716212560150, 169161934092632972903444214038, 763643952333209181790158024982, 921752106725688843774930546966, 570293192447323850104351060246, 603059917862158759255587254550, 37592119292333650561821667606, 861712014820347900442323022102, 953435634606149045185630007574, 888405096917438912619835388182, 314271718072616142001775931670, 563987435372213944329083646230, 1123652390007888832984259588374, 604297857901444139530486378774, 957381568481371194811870966038, 590603146216849620239414817046, 632809164431235553986756833558, 1025816441278116123133638177046, 927052037518879378076842422550, 431527851168678254914877354262, 842640001090107510582158389526, 647625759276432449151955726614, 111868521649456467055769121046, 896374335920338548139498500374, 671185305649082342508629684502, 249628036646182690771887288598, 1220443826829514503227934863638]) (by decide +kernel)
private theorem s6_80_3 : Checked 100 32 1220443826829514503227934863638 804495973629626730861829124374 :=
  chunk (as:=[1024501129986375406591557857558, 1009761906393633847693540159766, 54652480458735297475275223318, 566192516067191027943747711254, 456905621974028550550309400854, 1162647501245378311643582001430, 862408356092445926846953779478, 506152424161850084611140186390, 1258471797411312278547492335894, 907012883132947284876912849174, 147497983405138818092709540118, 968523028834939617285963084054, 524992324134724465669761233174, 497873700149129104022752293142, 670527650003211984237589524758, 1007518140072429095945285497110, 29197338400929665572661981462, 34265155436754191073030271254, 584490817272878055132100391190, 1056416771624201616803800903958, 610410186845415704637800804630, 414931717517008625604510970134, 332570019278303169190128611606, 748788671861784618491368534294, 1085160191911359040061614944534, 1060517448004334438964404252950, 112835662305148170395534061846, 607044537363608577015418810646, 718110970263243788554024612118, 255237452449194570142523945238, 863646296131731307121852903702, 804495973629626730861829124374]) (by decide +kernel)
private theorem s6_80_4 : Checked 100 32 804495973629626730861829124374 190477714144078114511863509270 :=
  chunk (as:=[767009601815016309412540018966, 1267253434564992944872557998358, 668670739944283913825240838422, 1140596694295607475496941351190, 80571850031272946980975636758, 509015160502697526496844411158, 1040671721749540686432427667734, 525959464790416169009526173974, 367154969125838480620122894614, 649521354961588187697895010582, 365375430319365746474955403542, 909101906949241364090805121302, 1099396502363140913222954873110, 1032663797120413382779173957910, 809176934403174575026291437846, 393499880586880479595319882006, 643215597886478281922627596566, 252142602350981119455276134678, 208157045330122451562766627094, 244328105852992156469975413014, 352918658674056607458782966038, 870493651974028566767388684566, 312762978649737084791742624022, 847823875004615040483298472214, 1144581313797057293256772907286, 446499188518785822614438637846, 726853921790696786745499676950, 349553009192249479836400972054, 817146173406074210545954550038, 908869793191875355289261535510, 487312524188975703552519139606, 190477714144078114511863509270]) (by decide +kernel)
private theorem s6_80_5 : Checked 100 32 190477714144078114511863509270 249898836029776367707021472022 :=
  chunk (as:=[786816642443582393810926006550, 296708443765254809351644606742, 926162268115643011004258677014, 803877003609984040724379562262, 1011502759573878913705117053206, 766506688674056623675862249750, 466267543521124238879234027798, 1219205886790229122953035739414, 386962009754404565018508882198, 510872070561625596909193097494, 1177464096090575206808780894486, 572382216263617929318243332374, 287307836591931452889129382166, 1052470837748979467177559945494, 1066668462574533672205309276438, 1245202627615222108725917348118, 742250801029308703914557534486, 113493317951018528666574221590, 346806329730085042351468540182, 818732284081408604023169052950, 1006550999416737392605520556310, 1127985180145387663946406523158, 94885531735510156409496760598, 511104184318991605710736683286, 847475704368566027280983093526, 822832960461541426183772401942, 984345449962055883924517515542, 527816374849344239421874860310, 321970157691922100586304860438, 968290915077573608484419498262, 784418133617466969528308953366, 249898836029776367707021472022]) (by decide +kernel)
private theorem s6_80_6 : Checked 100 32 249898836029776367707021472022 269705876658342452105407459606 :=
  chunk (as:=[212412464215165946257732366614, 1188025272050728607279014048022, 114073602344433550670433186070, 1061368531781343137903397400854, 1110537962716709335697046991126, 1222068623131076564838739964182, 1119899884263805024025971618070, 446731302276151831415982223638, 1238664756782746194149106348310, 887205842504381200478526861590, 286147267805101408881411453206, 988330069463505701684349071638, 1178624664877405250816498823446, 2697684434976994063102603542, 1205317746974496262994011189526, 1265009668243788193124303335702, 880900085429271294703259447574, 806739739950831482610083787030, 921210507958501489904662180118, 6643618310199143689343562006, 907515796273906970613590618390, 315896514374178203612581032214, 75078491106944072011110773014, 1243964687575936728451018223894, 748440501225735605289053155606, 1159552651147164860956334190870, 330713109219375098777779925270, 428781171706513817429944922390, 579461685863281197765322699030, 354272655592024992134453883158, 1200365986817354741894414692630, 269705876658342452105407459606]) (by decide +kernel)
private theorem s6_80_7 : Checked 100 32 269705876658342452105407459606 487583323572569380487653323030 :=
  chunk (as:=[707588479929318056217382056214, 59023956222461796571012755734, 371565130515792647849451024662, 249279866010133677569571909910, 773818272031085900924485202198, 845734851188320961269406200086, 1179321006149503277221129580822, 823065074218907434985315987734, 941559147354254928173316534550, 1223925533190004635251088650518, 464410633462196168466885341462, 17785078663767566163435680022, 208079674077667115295585431830, 180961050092071753648576491798, 353614999946154633863413723414, 690605490015371745571109695766, 979935288572101716695189385494, 351177805493811541447206072598, 901403467329935405506276192534, 739504121567144266429625102614, 293497536788358354263625003286, 98019067459951275230335168790, 15657369221245818815952810262, 1065701321918841968865544335638, 134422241740186988939087540502, 109779497833162387841876848918, 429748312362205520769709863190, 290131887306551226641243009302, 401198320206186438179848810774, 572150102506251920516699746582, 1180558946188788657496028705046, 487583323572569380487653323030]) (by decide +kernel)
private theorem c6_80 : Dies 80 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=16) (n:=256) (by decide +kernel) (close (by decide) (by decide +kernel) (link (link (link s6_80_0 s6_80_1) (link s6_80_2 s6_80_3)) (link (link s6_80_4 s6_80_5) (link s6_80_6 s6_80_7))))
private theorem s6_81_0 : Checked 86 1 9033412154058778556068118 9033412154058778556068118 :=
  chunk (as:=[9033412154058778556068118]) (by decide +kernel)
private theorem c6_81 : Dies 81 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_81_0)
private theorem s6_82_0 : Checked 88 1 279832795747735713690251542 279832795747735713690251542 :=
  chunk (as:=[279832795747735713690251542]) (by decide +kernel)
private theorem c6_82 : Dies 82 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_82_0)
private theorem s6_83_0 : Checked 88 1 279832795747735713690251542 279832795747735713690251542 :=
  chunk (as:=[279832795747735713690251542]) (by decide +kernel)
private theorem c6_83 : Dies 83 (EndpointBand.band[6]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s6_83_0)
private theorem s14_0_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c14_0 : Dies 0 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_0_0)
private theorem s14_1_0 : Checked 9 1 22 22 :=
  chunk (as:=[22]) (by decide +kernel)
private theorem c14_1 : Dies 1 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_1_0)
private theorem s14_2_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c14_2 : Dies 2 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_2_0)
private theorem s14_3_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c14_3 : Dies 3 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_3_0)
private theorem s14_4_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c14_4 : Dies 4 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_4_0)
private theorem s14_5_0 : Checked 36 32 1608720662 5371011350 :=
  chunk (as:=[27329708310, 60633669910, 5108990230, 3760005398, 27987558678, 47482822934, 17983537430, 54975209750, 49584423190, 32569319702, 29771235606, 37035778326, 9359868182, 45629726998, 10446635286, 11474772246, 33244725526, 60859113750, 14805172502, 56378597654, 54773432598, 62210072854, 30148067606, 34518540566, 54132097302, 26329243926, 16170156310, 56857010454, 63861702934, 35786744086, 9009037590, 5371011350]) (by decide +kernel)
private theorem s14_5_1 : Checked 36 32 5371011350 43602092310 :=
  chunk (as:=[45696565526, 10608206102, 48012525846, 57434513686, 3287302422, 1391616278, 54234906902, 9144049942, 24171135254, 31189393686, 33055375638, 22108250390, 21485601046, 42127483158, 9410642198, 54252478742, 67440886038, 41645007126, 54755918102, 20781539606, 67729637654, 8837554454, 1949761814, 7125541142, 63615418646, 4036518166, 46574666006, 3308331286, 66206318870, 51511189782, 21478703382, 43602092310]) (by decide +kernel)
private theorem s14_5_2 : Checked 36 32 43602092310 44881355030 :=
  chunk (as:=[42680860950, 21593088278, 30190928150, 20788879638, 27836563734, 13173416214, 47125561622, 26739155222, 31683133718, 877158678, 18345951510, 19772023062, 21322023190, 22863044886, 66499313942, 55615627542, 55776526614, 52285956374, 2541027606, 9486278934, 2915057942, 12230746390, 31137923350, 42185728278, 33949106454, 4669858070, 2496725270, 31909290262, 11030249750, 65264312598, 5603262742, 44881355030]) (by decide +kernel)
private theorem s14_5_3 : Checked 36 32 44881355030 55966900502 :=
  chunk (as:=[45948223766, 8712380694, 33634451734, 12186362134, 62393434390, 66671763734, 61163897110, 22079283478, 66533605654, 10234650902, 39380386070, 33936187670, 68243702038, 5972582678, 53585051926, 25882206486, 47492776214, 8442896662, 27392278806, 36468236566, 20971536662, 58011574550, 48942743830, 35529367830, 16354001174, 68008042774, 38773260566, 44966158614, 17099407638, 55252508950, 57600049430, 55966900502]) (by decide +kernel)
private theorem s14_5_4 : Checked 36 32 55966900502 13021421846 :=
  chunk (as:=[3036299542, 29360939286, 47387574550, 37985526038, 16310616342, 7888593174, 27244560662, 23434043670, 32538771734, 19550200086, 48964370710, 60792316182, 31774228758, 13551690006, 24002625814, 8924635414, 21299347734, 7306240278, 21650276630, 35306414358, 62423843094, 19663053078, 35650994454, 31968403734, 63124685078, 66460344598, 65428062486, 41690407190, 38494552342, 21157011734, 53703541014, 13021421846]) (by decide +kernel)
private theorem s14_5_5 : Checked 36 32 13021421846 61721485590 :=
  chunk (as:=[49052008726, 5005590, 54052323606, 16498106646, 2347778326, 44475506966, 37726126358, 30216233238, 47390802198, 54677496086, 11983192342, 64386834710, 31283495190, 18102509846, 35314663702, 45796761878, 24893866262, 55200997654, 66701295894, 246227222, 18740166934, 8166465814, 31075008790, 22560579862, 18652479766, 59736875286, 12886016278, 38876029206, 32786104598, 16211927318, 22955098390, 61721485590]) (by decide +kernel)
private theorem s14_5_6 : Checked 36 32 61721485590 26225090838 :=
  chunk (as:=[9797517590, 46691803414, 48310321430, 20923097366, 59914600726, 21092262166, 25248071958, 68212433174, 32622657814, 68120240406, 4789960982, 30375223574, 3202629910, 50914550038, 12141134102, 1257447702, 29067198742, 1417437462, 18781372694, 47469895958, 42240852246, 43503477014, 61068476694, 21381980438, 24956518678, 17688977686, 45849051414, 33385685270, 59751285014, 41239339286, 63719538966, 26225090838]) (by decide +kernel)
private theorem s14_5_7 : Checked 36 32 26225090838 34357846294 :=
  chunk (as:=[21117944086, 41058853142, 61685956886, 65739235606, 13403963670, 34056855830, 9490071830, 15502614806, 27744682262, 50097316118, 16429154582, 53934629142, 64351387926, 23823540502, 49424302358, 63865823510, 63733121302, 56090190102, 58933444886, 54587629846, 5536497942, 19759522070, 6127288598, 51501277462, 46284554518, 22508232982, 55818912022, 63353987350, 26091995414, 14852972822, 65518895382, 34357846294]) (by decide +kernel)
private theorem s14_5_8 : Checked 36 32 34357846294 39193878806 :=
  chunk (as:=[7465484566, 34326995222, 40005599510, 23624229142, 63957909782, 19028664598, 47511437590, 11488665878, 32941424918, 42769867030, 42119266582, 61194969366, 14191706390, 40797888790, 15278473494, 36707705110, 39150305558, 6635151638, 30374428950, 31145664790, 6991921430, 52009525526, 12431327510, 695673110, 3129360662, 44045984022, 5969608982, 14444208406, 13932708118, 62093418774, 4177199382, 39193878806]) (by decide +kernel)
private theorem s14_5_9 : Checked 36 32 39193878806 4410515734 :=
  chunk (as:=[15094923542, 19735011606, 9894691094, 50455191830, 8119140630, 35214483734, 56919261462, 41893175574, 11823104278, 68233486614, 31444762902, 66668536086, 33833632022, 57696739606, 27127382294, 36535738646, 48650404118, 65804198166, 61735239958, 59973116182, 23169351958, 59840291094, 5707858198, 8736153878, 26571325718, 49670545686, 53553987862, 15656362262, 31309709590, 19835805974, 67112730902, 4410515734]) (by decide +kernel)
private theorem s14_5_10 : Checked 36 32 4410515734 41123258646 :=
  chunk (as:=[22816637206, 3876348182, 23211606294, 64275423510, 5824856342, 65249894678, 40146239766, 38013444374, 23630070038, 23962607894, 67201204502, 26751344918, 18637668630, 40579784982, 34823930134, 21792760086, 33764819222, 21684314390, 43880087830, 37940437270, 62507729174, 4177682710, 1610023190, 846668054, 59182039318, 36345241878, 32024625430, 28151193878, 36263182614, 66874925334, 46942322966, 41123258646]) (by decide +kernel)
private theorem s14_5_11 : Checked 36 32 41123258646 44692611350 :=
  chunk (as:=[62591222038, 51125182742, 54572417302, 18091942166, 11390697750, 30701412630, 64921993494, 67576086, 5867192598, 7550296342, 63539577110, 21588156694, 37642060054, 3288228118, 10098508054, 61852557590, 17964876054, 56224407830, 27929149718, 56332460310, 63384338710, 23114965270, 33373487382, 3853984022, 32996999446, 52438786326, 44678840598, 29396902166, 68102144278, 22503383318, 24850923798, 44692611350]) (by decide +kernel)
private theorem s14_5_12 : Checked 36 32 44692611350 61876674838 :=
  chunk (as:=[2499428630, 53520130326, 33965801750, 10605109526, 54428451094, 13794173206, 8454078742, 4643561750, 50255511830, 34045714710, 44132532502, 23748223254, 41974776086, 24825979158, 61046718742, 51337437462, 28278669590, 66898911510, 46883209494, 6852256022, 4978655510, 59928371478, 25450447126, 57201336598, 45407944982, 53038571798, 45563838742, 41153536278, 15409103126, 219046166, 26323124502, 61876674838]) (by decide +kernel)
private theorem s14_5_13 : Checked 36 32 61876674838 65479581974 :=
  chunk (as:=[46367654166, 26311680278, 902103318, 28846137622, 9327100182, 49307345174, 1755775254, 55449166102, 43632705814, 62730559766, 14667546902, 48817578262, 4976820502, 29376798998, 32630309142, 162734358, 2882158870, 64327803158, 8182366486, 9373032726, 39678132502, 64537911574, 16579494166, 12360032534, 56770314518, 7660396822, 8054178070, 64108962070, 35470459158, 43592343830, 66441642262, 65479581974]) (by decide +kernel)
private theorem s14_5_14 : Checked 36 32 65479581974 10655834390 :=
  chunk (as:=[37177934102, 25753837846, 9118744854, 42934804758, 60451471638, 29145325846, 52628488470, 63380594966, 51413139734, 60067176726, 24654184726, 7289774358, 5886984470, 29976584470, 53480194326, 26490380566, 33899036950, 9470501142, 45088047382, 32974381334, 6270501142, 64441442582, 49794187542, 56278589718, 2944811286, 25742041366, 41017213206, 57544876310, 8748548374, 2047762710, 19159253270, 10655834390]) (by decide +kernel)
private theorem s14_5_15 : Checked 36 32 10655834390 41337168150 :=
  chunk (as:=[45277135126, 24415854870, 68665278742, 7220306198, 67627925782, 20635083030, 40091713814, 45030514966, 27207811350, 21643157782, 52399505686, 10448085270, 20864844054, 39392796950, 44592464150, 67623919894, 53532573974, 1866227990, 5783224598, 30428438806, 60834201878, 67541033238, 67867443478, 25194602774, 48968909078, 54183616790, 61724492054, 9130025238, 28776349974, 52970807574, 31696027926, 41337168150]) (by decide +kernel)
private theorem s14_5_16 : Checked 36 32 41337168150 60131844374 :=
  chunk (as:=[47730802966, 35937607958, 14772666646, 15571165462, 16176398614, 50704048406, 49122050326, 56048951574, 35625779478, 50822930710, 32992461078, 33814552854, 12581093654, 31671083286, 782958870, 6106063126, 34318467350, 44752986390, 846528790, 35977502998, 53699690774, 37514010902, 9746972950, 22707380502, 55205839126, 16665567510, 43013701910, 64373203222, 2658418966, 11090682134, 46590001430, 60131844374]) (by decide +kernel)
private theorem s14_5_17 : Checked 36 32 60131844374 31790932246 :=
  chunk (as:=[68245143830, 944529686, 31906398486, 64950706454, 36573298966, 21792710934, 68193550614, 46725013782, 33834811670, 12935782678, 31981633814, 27476959510, 52624113942, 26021355798, 64171475222, 25261449494, 53482242326, 53456167190, 30059856150, 43330117910, 23706222870, 1321361686, 26645823766, 68328825110, 66836644118, 9405227286, 54090858774, 32299360534, 708067606, 65469833494, 54764699926, 31790932246]) (by decide +kernel)
private theorem s14_5_18 : Checked 36 32 31790932246 54545031446 :=
  chunk (as:=[63081955606, 16224379158, 7642349846, 64812294422, 5287985430, 65786765590, 3102146838, 68615086358, 41346810134, 32015671574, 12977242390, 20845764886, 65345437974, 19641819414, 43950735638, 54541885718, 24638013718, 3967574294, 7909736726, 23444922646, 36201054486, 39074291990, 32211665174, 26079600918, 7105560854, 14333534486, 18602852630, 26540581142, 33578828054, 47010701590, 234553622, 54545031446]) (by decide +kernel)
private theorem s14_5_19 : Checked 36 32 54545031446 37713289494 :=
  chunk (as:=[16957194518, 44145860886, 54035546390, 32587456790, 5485117718, 9763447062, 38615318806, 29595476246, 13920256278, 39225680150, 6094389526, 45747347734, 34957705494, 28521160982, 26741506326, 9776079126, 61451419926, 18106573078, 67120726294, 35394494742, 34930180374, 67675250966, 67196354838, 8685822230, 10985292054, 30427078934, 29109584150, 50334867734, 33205534998, 52031283478, 24314052886, 37713289494]) (by decide +kernel)
private theorem s14_5_20 : Checked 36 32 37713289494 3357745430 :=
  chunk (as:=[44912230678, 47614550294, 57051250966, 51944169750, 60334031126, 26142204182, 54088106262, 9475399958, 52939866390, 18476458262, 11383406870, 51128639766, 52175323414, 55427621142, 10043982102, 48653082902, 43847926038, 68509524246, 63526207766, 49265058070, 16252944662, 20736794902, 53904605462, 24452210966, 44871074070, 33174348054, 2077294870, 27731763478, 67485581590, 67327910166, 41892380950, 3357745430]) (by decide +kernel)
private theorem s14_5_21 : Checked 36 32 3357745430 49910325526 :=
  chunk (as:=[67305619734, 13963649302, 10028908822, 45489135894, 59256094998, 11189510422, 32357417238, 1225203990, 48464544022, 57898721558, 21646868758, 63313092886, 19472335126, 62125924630, 36388405526, 1773347094, 45294960918, 24062484758, 20530397462, 65744478486, 28403843350, 19977625878, 23558816022, 19339354390, 21873705238, 20008427798, 18254725398, 14179967254, 16679977238, 40907989270, 4701487382, 49910325526]) (by decide +kernel)
private theorem s14_5_22 : Checked 36 32 49910325526 12266447126 :=
  chunk (as:=[19461194006, 52060512534, 21466775830, 9111937302, 22333636886, 691167510, 24174330134, 43516371222, 42286334230, 62751531286, 12306153750, 46481350934, 47226044694, 30513455382, 329974038, 13068607766, 15108555030, 60473237782, 54214852886, 37806219542, 66936914198, 3775029526, 49257316630, 26750689558, 58242515222, 3730333974, 61955178774, 25869492502, 15727870230, 42313081110, 368771350, 12266447126]) (by decide +kernel)
private theorem s14_5_23 : Checked 36 32 12266447126 31136620822 :=
  chunk (as:=[9306784022, 50722529558, 52022280470, 66812977430, 46689960214, 22245695766, 66398388502, 63820996886, 20228489494, 38286156054, 32535281942, 55008370966, 43950293270, 50667086102, 52645527830, 30579826966, 13267255574, 52868964630, 42827317526, 36334018838, 6610239766, 63782936854, 63035605270, 65459921174, 2261139734, 2107138326, 67630072086, 51542827286, 59377991958, 9484263702, 2168127766, 31136620822]) (by decide +kernel)
private theorem s14_5_24 : Checked 36 32 31136620822 31677686038 :=
  chunk (as:=[12834193686, 16073384214, 26046955798, 3223134486, 58589200662, 41577242902, 5635506454, 40479695126, 66227421462, 45991092502, 6685786390, 45088842006, 2380546326, 59051499798, 55006920982, 65698734358, 53108949270, 16298828054, 14268301590, 38661857558, 12360630550, 63820685590, 15652552982, 49014055190, 68627611926, 58004627734, 54287991062, 36992786710, 6416515350, 24512454934, 48200614166, 31677686038]) (by decide +kernel)
private theorem s14_5_25 : Checked 36 32 31677686038 1189290262 :=
  chunk (as:=[3283763478, 29398688022, 26000818454, 21464162582, 49995071766, 19108356374, 47255585046, 25787048214, 57994002710, 32800006422, 62583275798, 67742277910, 37054857494, 50180546838, 36791058710, 11839676694, 66904015126, 28223234326, 43481628950, 917315862, 26390577430, 50176614678, 13224050966, 22694797590, 27645067542, 57186738454, 31005409558, 63974744342, 51710804246, 1582194966, 53154087190, 1189290262]) (by decide +kernel)
private theorem s14_5_26 : Checked 36 32 1189290262 44344484118 :=
  chunk (as:=[17447928086, 30719893782, 28580315414, 9514590486, 4751114518, 27668930838, 30482563350, 56267055382, 22556328214, 25036349718, 38210175254, 23530119446, 19711410454, 24473657622, 35897671958, 27161469206, 45575979286, 50675343638, 62133698838, 62636499222, 18484314390, 56791032086, 52075888918, 42722599190, 23748559126, 5206728982, 7328563478, 7750099222, 5124669718, 40031379734, 32983679254, 44344484118]) (by decide +kernel)
private theorem s14_5_27 : Checked 36 32 44344484118 19996549398 :=
  chunk (as:=[59369996566, 58641375510, 68531061014, 44935487766, 31791792406, 12447801622, 16603611414, 7583768854, 60628025622, 45131260182, 10926227734, 44136734998, 25830899990, 67002646, 43384504598, 60778815766, 10448683286, 50855698710, 65510113558, 18751496470, 30098342166, 566386966, 4382458134, 7075209494, 16890872086, 42775109910, 54342517014, 17585742102, 67028402454, 30019576086, 25924665622, 19996549398]) (by decide +kernel)
private theorem s14_5_28 : Checked 36 32 19996549398 58655449366 :=
  chunk (as:=[10015621398, 33119035670, 2827288854, 3088916758, 66239611158, 64260038934, 18117755158, 52961943830, 23411966230, 17939587350, 66681110806, 26969448726, 23721165078, 60259459350, 55678009622, 63148597526, 40089829654, 3548143894, 30777082134, 63760572694, 23232266518, 50264695062, 47999025430, 6735470870, 52924137750, 15457607958, 50932547862, 44374761750, 63727485206, 44242460950, 57461637398, 58655449366]) (by decide +kernel)
private theorem s14_5_29 : Checked 36 32 58655449366 17161199894 :=
  chunk (as:=[56031330582, 53155225878, 51367969046, 68574585110, 49055547670, 41791152406, 26451837206, 7130784022, 14641676566, 10117210390, 15741288726, 21974032662, 33967849750, 15418155286, 12229214486, 11973894422, 25430737174, 54664126742, 54353264918, 40511545622, 47194325270, 31251915030, 28390654230, 17728741654, 2009481494, 49536327958, 11275403542, 28675481878, 36978966, 6011379990, 65367900438, 17161199894]) (by decide +kernel)
private theorem s14_5_30 : Checked 36 32 17161199894 24614478102 :=
  chunk (as:=[31809224982, 5352743190, 25224872214, 65483383062, 50787795222, 154296598, 25784942870, 8619761942, 3094757654, 20338729238, 57940181270, 49165705494, 34878013718, 61115097366, 41669034262, 10384253206, 67185033494, 57788883222, 24686952726, 49080508694, 9491726614, 29007962390, 37983027478, 42319946006, 38378291478, 1045979414, 44238438678, 19963912470, 52771963158, 43923693846, 41707831574, 24614478102]) (by decide +kernel)
private theorem s14_5_31 : Checked 36 32 24614478102 57443295510 :=
  chunk (as:=[65678229782, 16899662102, 37526765846, 61981139222, 32194445590, 233988374, 21838102806, 35366838550, 49756389654, 18421932310, 19113509142, 43734081814, 39118455062, 49056473366, 24191369494, 27895472406, 11656642838, 792486166, 34774253846, 37944631574, 29695688982, 29960069398, 64646218006, 4793508118, 17830396182, 46667424022, 56355782934, 38121054486, 49177444630, 13242360086, 62834540822, 57443295510]) (by decide +kernel)
private theorem s14_5_32 : Checked 36 32 57443295510 18255913238 :=
  chunk (as:=[65984413974, 56338702614, 60943565078, 25234841878, 58052329750, 51777790230, 13688570134, 33500373270, 2339782934, 19684417814, 16886333718, 6971007254, 5064900886, 67104563478, 31921471766, 41539543318, 20359823638, 30794342678, 36280008982, 544022806, 24708661526, 23555367190, 51622904086, 30223573270, 67016999190, 30624211222, 63414796566, 35382173974, 33796931862, 40081711382, 56253677846, 18255913238]) (by decide +kernel)
private theorem s14_5_33 : Checked 36 32 18255913238 13537321238 :=
  chunk (as:=[24221729046, 32083042582, 17947754774, 18779808022, 16172204310, 31456387350, 41350005014, 47798755606, 54235906326, 26894426390, 63120146710, 34993152278, 42960437526, 63602319638, 5115674902, 58547446038, 3016376598, 2990301462, 7511277846, 25076506902, 20484997398, 13132521750, 49194402070, 54370181398, 50730516758, 8331485462, 7919960342, 41963036950, 61911351574, 12856484118, 34363605270, 13537321238]) (by decide +kernel)
private theorem s14_5_34 : Checked 36 32 13537321238 6226649366 :=
  chunk (as:=[46975828246, 51657859350, 126157078, 68033519894, 32131531030, 17468383510, 51420528918, 65393860886, 61747904790, 5172125974, 39820787990, 6887121174, 17027055894, 52927815958, 36434542870, 25550856470, 42891624726, 56580923670, 66965537046, 65320853782, 41569763606, 68065321238, 35432890646, 12120957206, 38244073750, 34734629142, 41151430934, 44794192150, 15325217046, 9429737750, 35668033814, 6226649366]) (by decide +kernel)
private theorem s14_5_35 : Checked 36 32 6226649366 17312194838 :=
  chunk (as:=[7293518102, 47367086358, 37929419030, 16481329430, 40918597910, 62376796438, 65458864406, 52144054550, 10699030806, 57479291158, 17905549590, 46821089558, 20999061782, 18857484566, 40700150038, 64536912150, 8838070550, 4147929366, 40277180694, 40763203862, 42446373142, 36536738070, 44647776534, 22644465942, 46418772246, 3583533334, 51658162454, 40671191318, 12804440342, 16597803286, 36125212950, 17312194838]) (by decide +kernel)
private theorem s14_5_36 : Checked 36 32 17312194838 34496258326 :=
  chunk (as:=[50280939798, 7886102806, 25912738070, 59460362518, 37785452822, 63723168022, 14359658774, 19139076374, 62603542806, 6665298198, 53259338006, 56497348886, 44659130646, 43616461078, 2527789334, 38989406486, 17004380438, 20191142166, 51715047702, 65371185430, 32359072022, 41137889558, 14176157974, 27673436438, 15880044822, 36395573526, 61133095190, 54575309078, 42789519638, 68401651990, 57998508310, 34496258326]) (by decide +kernel)
private theorem s14_5_37 : Checked 36 32 34496258326 23066779926 :=
  chunk (as:=[18987237654, 38659711254, 66937225494, 55152812310, 23822614806, 5820801302, 7661355286, 8741396758, 51685769494, 33202659606, 42047963414, 8552259862, 1218724118, 56757215510, 13839827222, 15731990806, 3419029782, 42316095766, 53816394006, 64670736662, 40215003414, 21051367702, 52549845270, 44035416342, 31537381654, 29672104214, 42950787350, 17401192726, 2721333526, 63456567574, 44429934870, 23066779926]) (by decide +kernel)
private theorem s14_5_38 : Checked 36 32 23066779926 13340188950 :=
  chunk (as:=[57042157846, 33806901526, 35425419542, 50987868438, 29849829654, 42567098646, 29543039254, 55327531286, 36917625110, 20875600150, 43444666646, 51850060054, 50447270166, 12259844374, 59385774358, 57092022550, 59131969814, 14302339350, 66026012950, 34584994070, 63715688726, 4848771350, 56773509398, 34266882326, 37841420566, 56343683350, 50144018710, 20500783382, 64046252310, 2584633622, 50834637078, 13340188950]) (by decide +kernel)
private theorem s14_5_39 : Checked 36 32 13340188950 38652813590 :=
  chunk (as:=[59772649750, 28173951254, 14441316630, 52854333718, 52058669334, 38351823126, 56734712086, 54157320470, 6269845782, 20032545046, 12134187286, 6689988886, 8516813078, 36708442390, 62309204246, 8031248662, 25078415638, 255615254, 46048542998, 7342989590, 61371072790, 41234358550, 1832321302, 30026440982, 33399652630, 52573004054, 51523944726, 24699281686, 30386962710, 1968070934, 1094385942, 38652813590]) (by decide +kernel)
private theorem s14_5_40 : Checked 36 32 38652813590 17719042326 :=
  chunk (as:=[3170517270, 64391766294, 61480435990, 19329261846, 16713269526, 40503501078, 17446666518, 58733306134, 45826326806, 4115161366, 12054495510, 48310067478, 52846412054, 10733117718, 53933179158, 66772476182, 17675469078, 36699922710, 8899592470, 18260762902, 19876823318, 39124623638, 25316229398, 30760444182, 7424327958, 22571147542, 18854510870, 53098914070, 61177348374, 49208516886, 68601708822, 17719042326]) (by decide +kernel)
private theorem s14_5_41 : Checked 36 32 17719042326 115548438 :=
  chunk (as:=[2210021654, 24029978902, 31369527574, 20390420758, 38183911702, 65279254806, 44034359574, 20418339094, 41887875350, 29578780950, 1379991830, 62373568790, 29538664726, 53401772310, 57192153366, 23650836758, 1405763862, 61509230870, 5900665110, 29908345110, 1694515478, 21185585430, 52952498454, 55980794134, 22276358422, 11015840022, 6309347606, 62901002518, 61374480662, 41310642454, 45637894422, 115548438]) (by decide +kernel)
private theorem s14_5_42 : Checked 36 32 115548438 28238356758 :=
  chunk (as:=[52881408278, 51120988438, 10326704406, 59980456214, 35889627414, 52364992790, 18671403286, 42308411670, 2155233558, 54027378966, 37136433430, 31046312214, 65882308886, 44874752278, 30528962838, 60447465750, 29469851926, 17389347094, 65354924310, 33645469974, 23853023510, 60012257558, 48854663446, 65271177494, 46297137430, 32050274582, 44909527318, 23856226582, 49148084502, 28220219670, 34057421078, 28238356758]) (by decide +kernel)
private theorem s14_5_43 : Checked 36 32 28238356758 57577513238 :=
  chunk (as:=[66886189334, 55420150038, 67457319190, 5207040278, 24275599638, 17816510742, 17677353238, 4362543382, 61701767446, 63384871190, 50654675222, 8703254806, 50526961942, 33352999190, 22983409942, 48967655702, 5079974166, 17569702166, 32224117014, 26267689238, 67679306006, 61769670934, 11898650902, 68278493462, 45881901334, 56733753622, 66153677078, 25101934870, 63807176982, 26798350614, 37735825686, 57577513238]) (by decide +kernel)
private theorem s14_5_44 : Checked 36 32 57577513238 66171642134 :=
  chunk (as:=[41154134294, 49225163030, 64030572822, 66439684374, 50133483798, 18089140502, 38518849814, 43298267414, 20190740758, 55520551190, 22657696022, 2273386774, 54859677974, 63480684822, 39571882262, 21272666390, 32573636886, 28244205846, 68358045974, 36917027094, 52223295766, 29863600406, 21155479830, 27136565526, 41112977686, 65923473686, 24089002262, 62628372758, 36883939606, 30283817238, 13438222614, 66171642134]) (by decide +kernel)
private theorem s14_5_45 : Checked 36 32 66171642134 35414810902 :=
  chunk (as:=[59252556054, 22016712982, 48146743574, 33141104918, 5032132886, 45012377878, 14640677142, 42564264214, 56517607702, 6895984918, 18962514198, 27342741782, 681853206, 68031504662, 28335341846, 38817440022, 58716733718, 42852966678, 55427006742, 48027738390, 18203296022, 25883205910, 63824134422, 51014738198, 26705543446, 11955364118, 20939079958, 68403929366, 31175491862, 30707441942, 19197002006, 35414810902]) (by decide +kernel)
private theorem s14_5_46 : Checked 36 32 35414810902 23540736278 :=
  chunk (as:=[41472901398, 30048805142, 4823777558, 30049902870, 21796765974, 42030227734, 13973782806, 41905758486, 21348368662, 64362144022, 54718955798, 2994807062, 35951755542, 17091682582, 6235554070, 39375282454, 29604069654, 13765468438, 23613210902, 63039152406, 53515141398, 34376671510, 19729416470, 51983622422, 7239778582, 4267204886, 62492049686, 1710301462, 47403254038, 57882337558, 40634089750, 23540736278]) (by decide +kernel)
private theorem s14_5_47 : Checked 36 32 23540736278 19862331670 :=
  chunk (as:=[32392233238, 20120887574, 4240769302, 2925338902, 28973220118, 24930050326, 18616877334, 66505351446, 22912844054, 34528059670, 30924669206, 14743052566, 25159811350, 9328025878, 23117627670, 20379279638, 32057737494, 23341064470, 53027864854, 60493209878, 13589561622, 28886327574, 37802672406, 20899635478, 10314203414, 6938976534, 31659720982, 13424992534, 33071317270, 65855709462, 27401060630, 19862331670]) (by decide +kernel)
private theorem s14_5_48 : Checked 36 32 19862331670 4297269526 :=
  chunk (as:=[9076097302, 40232575254, 36247503126, 45635936534, 29061300502, 12049342742, 1877410070, 34574115094, 5561008406, 37938028822, 37287428374, 38109520150, 16876060950, 1606312214, 5077926166, 27580899606, 47203369238, 40458019094, 30911299862, 14502666518, 6455050518, 50398912790, 56991613206, 52772151574, 59500806422, 3780665622, 12948930838, 8538628374, 32723190038, 15385649430, 7935295766, 4297269526]) (by decide +kernel)
private theorem s14_5_49 : Checked 36 32 4297269526 27495964950 :=
  chunk (as:=[38180372758, 5239496982, 53381234966, 9116131606, 6508527894, 26087678230, 38128779542, 68199850262, 63899582742, 17230749974, 62046404886, 31771926806, 48329146646, 21726388502, 34106704150, 29556416790, 23417471254, 57751134486, 25764888854, 64804954390, 53770993942, 14206263574, 13760921878, 64033857814, 11002069270, 39469998358, 58385826070, 19414458646, 56542642454, 61174866198, 67649601814, 27495964950]) (by decide +kernel)
private theorem s14_5_50 : Checked 36 32 27495964950 33070194966 :=
  chunk (as:=[24427249942, 46289150230, 37707120918, 26157588758, 18172887318, 35721994518, 24576983318, 47140249878, 62821646614, 10540835094, 25862144278, 50910535958, 9510863126, 66886459670, 56835637526, 24477114646, 20343046422, 42622279958, 55154376982, 36329824534, 6136283414, 43369259286, 19326763286, 38964502806, 28580397334, 61578174742, 31487754518, 5065744662, 20693926166, 42715734294, 4529520918, 33070194966]) (by decide +kernel)
private theorem s14_5_51 : Checked 36 32 33070194966 33418322198 :=
  chunk (as:=[47021965590, 31260958998, 6790906134, 2522685718, 26959954198, 65598021910, 60090155286, 8120639766, 26805158166, 570974486, 18979291414, 41452380438, 22072803606, 32816128278, 48216342806, 57020719382, 57156452630, 65351213334, 2696216854, 48279396630, 47815082262, 54790349078, 11361779990, 64520397078, 15280259350, 26132111638, 59174355222, 28860031254, 37500502294, 47736316182, 37198954774, 33418322198]) (by decide +kernel)
private theorem s14_5_52 : Checked 36 32 33418322198 24832581910 :=
  chunk (as:=[49207197974, 34729648406, 26986479894, 56239137046, 64628998422, 13257302294, 32613269782, 13770367254, 40054964502, 31361360150, 24268308758, 55423607062, 39290421526, 59722588438, 40108753174, 9998377238, 48142893334, 4085014806, 50641305878, 10610352406, 63497584918, 50801565974, 15249899798, 28747178262, 14806302998, 20289446166, 23552131350, 32026730774, 11651006742, 45853073686, 3237675286, 24832581910]) (by decide +kernel)
private theorem s14_5_53 : Checked 36 32 24832581910 28435489046 :=
  chunk (as:=[45830783254, 52618354966, 57273549078, 32604234006, 3421520150, 15484477718, 53832253718, 22700040470, 26989707542, 2064146710, 34531770646, 41838256406, 23767302422, 6291349782, 66453176598, 40428052758, 15230189846, 36947386646, 16235430166, 52859576598, 15518941462, 50042396950, 19263848726, 15044387094, 398868758, 7123525910, 5369823510, 52834672918, 38154813718, 62382825750, 34766258454, 28435489046]) (by decide +kernel)
private theorem s14_5_54 : Checked 36 32 28435489046 25151349014 :=
  chunk (as:=[66705834262, 4815872278, 42941612310, 39176708374, 858800406, 13576069398, 11289428246, 47811338518, 20811497750, 32686760214, 16601121046, 25006514454, 17161273622, 51988291862, 56164548886, 25953509654, 45173326102, 4638662934, 24150081814, 16331383062, 36872143126, 42429735190, 36372414742, 31045656854, 36767678742, 50974974230, 6120603926, 30164459798, 11432902934, 55197982998, 21843607830, 25151349014]) (by decide +kernel)
private theorem s14_5_55 : Checked 36 32 25151349014 35431588118 :=
  chunk (as:=[47961489686, 20657758486, 4777640214, 36748206358, 25215123734, 35130597654, 53513486614, 33756225814, 7343587606, 25401254166, 45420183830, 42123469078, 56835195158, 20602315030, 48350560534, 26284859670, 34742092054, 65753866518, 64302154006, 23449116950, 10905207062, 16538296598, 15790965014, 18215280918, 49505779990, 40761843990, 37565301014, 21478056214, 55083024662, 30959100182, 58002702614, 35431588118]) (by decide +kernel)
private theorem s14_5_56 : Checked 36 32 35431588118 35972653334 :=
  chunk (as:=[34309030166, 54728089878, 56111726870, 59057709334, 11344560406, 28692341014, 61470081302, 19004858646, 18982781206, 15926321430, 53930426646, 23614005526, 6675513622, 54756532502, 33532084502, 18454094102, 48813981974, 20593795350, 44333072662, 34366890262, 68195205398, 50935783702, 54307258646, 61898957078, 21382971670, 36529791254, 7043350806, 24107884822, 45071221014, 54577226006, 18135843094, 35972653334]) (by decide +kernel)
private theorem s14_5_57 : Checked 36 32 35972653334 39843995926 :=
  chunk (as:=[16168665366, 33693655318, 30295785750, 17169195286, 37110169878, 49173127446, 25780748566, 12902146326, 62288970006, 37094973718, 23928570134, 63447310614, 6990086422, 11525841174, 6726287638, 24724578582, 62609047830, 32518201622, 30596727062, 30982086934, 4915740950, 54471581974, 34698887446, 9809895702, 6170231062, 9942098198, 18120507670, 8140169494, 38825902358, 23057031446, 31679250710, 39843995926]) (by decide +kernel)
private theorem s14_5_58 : Checked 36 32 39843995926 22869647638 :=
  chunk (as:=[56102633750, 52194730262, 67235021078, 65349165334, 17636016406, 23373963542, 43367465238, 51972088086, 26851295510, 3561513238, 33915207958, 62184825110, 58366116118, 2998821142, 14422835478, 22866501910, 49870946582, 12020637974, 57838731542, 58341531926, 48549085462, 61085999382, 47780921622, 12657828118, 28043526422, 43861434646, 45983269142, 37814870294, 829702422, 61506216214, 28688711958, 22869647638]) (by decide +kernel)
private theorem s14_5_59 : Checked 36 32 22869647638 41471385878 :=
  chunk (as:=[63664963862, 62936342806, 12696486166, 57820389654, 1727021334, 8152834326, 38078447894, 63418343702, 56333058326, 15066489110, 66760802582, 48431702294, 12945998102, 47311642902, 39089537302, 4944240918, 40513454358, 3611058454, 9675538710, 40226332950, 17213440278, 4861354262, 87490838, 45729915158, 12595904790, 47070077206, 67227418902, 21880709398, 36963631382, 60084347158, 13039763734, 41471385878]) (by decide +kernel)
private theorem s14_5_60 : Checked 36 32 41471385878 28590678294 :=
  chunk (as:=[57260261654, 20234133782, 50071929110, 58923491606, 27584905494, 68555006230, 48182526230, 48666976534, 44886802710, 5054685462, 2256601366, 65624154390, 19426197782, 21604753686, 59972976918, 67443564822, 44384796950, 33612914966, 26482114838, 7925997846, 53297037590, 11609989398, 43704058134, 36800241942, 65809039638, 36932444438, 3687907606, 22899925270, 42252648726, 31357559062, 35986800918, 28590678294]) (by decide +kernel)
private theorem s14_5_61 : Checked 36 32 28590678294 47225970966 :=
  chunk (as:=[196755734, 40270323990, 21303197974, 38509814038, 36170645782, 28906250518, 47926673686, 2835816726, 27526578454, 14412177686, 28626190614, 499196182, 55442686230, 54072860950, 68063789334, 16268861718, 3955900694, 16009421078, 41468363030, 19036709142, 17129554198, 35546882326, 6915817750, 39203578134, 57844056342, 45241360662, 32750240022, 41560383766, 30101750038, 27486216470, 26713194774, 47225970966]) (by decide +kernel)
private theorem s14_5_62 : Checked 36 32 47225970966 37499379990 :=
  chunk (as:=[44694126870, 26827579670, 38109774102, 52598481174, 29312958742, 55988871446, 21489975574, 64454336790, 41749463318, 58993434902, 27875410198, 27690869014, 13403177238, 22460391702, 28784132374, 6089285910, 19940393238, 1954308374, 20391985430, 27605672214, 30966563094, 16123060502, 33688060182, 46614913302, 8313520406, 65470488854, 14173667606, 32848814358, 31297126678, 65398530326, 37412864278, 37499379990]) (by decide +kernel)
private theorem s14_5_63 : Checked 36 32 37499379990 18788589846 :=
  chunk (as:=[27023524118, 29784563990, 16051929366, 49096237334, 45079347478, 47478628630, 51902873878, 13892002070, 45461422358, 65666572566, 66358149398, 48029049110, 52003356950, 27581636886, 37076271382, 15010570518, 24541544726, 48037126422, 56249090326, 7879860502, 51170525462, 51434905878, 51761316118, 60628082966, 13535428886, 50962391318, 34880946454, 51005956374, 62062346518, 26127261974, 24179835158, 18788589846]) (by decide +kernel)
private theorem s14_5_64 : Checked 36 32 18788589846 22550880534 :=
  chunk (as:=[10149839126, 9094062358, 22288859414, 20939874582, 10807689494, 30302953750, 35163406614, 37795340566, 66764292374, 15389450518, 46951104790, 54215647510, 60899475734, 28449857814, 27626504470, 28654641430, 50424594710, 43679244566, 66344780054, 39198728470, 37593563414, 45030203670, 12968198422, 17338671382, 36952228118, 43509113110, 67709763862, 5317402902, 46681833750, 52966613270, 26188906774, 22550880534]) (by decide +kernel)
private theorem s14_5_65 : Checked 36 32 22550880534 26422223126 :=
  chunk (as:=[28516696342, 62147813654, 30832656662, 40254644502, 54826909974, 52931223830, 37055037718, 26323919126, 41351004438, 48369262870, 15875506454, 4928381206, 4305731862, 59307352342, 60950249750, 2712871190, 15901278486, 24465137942, 3216310550, 37961408790, 16190030102, 26017423638, 53489369366, 58665148694, 46435549462, 55576125718, 63754535190, 20488200470, 14666711318, 68691058966, 4298834198, 26422223126]) (by decide +kernel)
private theorem s14_5_66 : Checked 36 32 26422223126 62061224214 :=
  chunk (as:=[25500991766, 38772957462, 47370797334, 37968748822, 45016432918, 64713023766, 29945692438, 43919024406, 48863002902, 52416766230, 35525820694, 36951892246, 4142154006, 5683175702, 49319444758, 4076019990, 4236919062, 746348822, 54080635158, 61025886486, 54454665494, 29410615574, 13958054166, 59365597462, 51128975638, 21849727254, 54036332822, 49089159446, 28210118934, 48084443414, 57142870294, 62061224214]) (by decide +kernel)
private theorem s14_5_67 : Checked 36 32 62061224214 4427292950 :=
  chunk (as:=[63128092950, 60251988246, 50814320918, 29366231318, 45213565206, 15132156182, 43984027926, 4899414294, 49353736470, 61774258454, 56560255254, 16756318486, 16704094486, 57512190230, 2045444374, 8702337302, 30312907030, 59982504214, 10212409622, 53648105750, 38151405846, 6471966998, 66122613014, 52709237014, 33533870358, 50828173590, 55953129750, 62146027798, 34279276822, 38072639766, 6060441878, 4427292950]) (by decide +kernel)
private theorem s14_5_68 : Checked 36 32 4427292950 64561029398 :=
  chunk (as:=[54575907094, 46540808470, 64567443734, 55165395222, 67850223894, 25068462358, 44424429846, 40613912854, 15358902550, 2370330902, 66144239894, 9252708630, 48954097942, 30731559190, 6822756630, 26104504598, 4119478550, 58845847830, 38830145814, 18126545174, 45243973910, 36842922262, 18471125270, 49148272918, 45944815894, 14920737046, 48248193302, 58870276374, 21314683158, 38336880918, 2163933462, 64561029398]) (by decide +kernel)
private theorem s14_5_69 : Checked 36 32 64561029398 10181878038 :=
  chunk (as:=[66231877910, 17184874774, 2512716054, 68037714198, 19527647510, 61655376150, 54905995542, 47396102422, 30210933014, 37497626902, 63522799894, 47206965526, 14103626006, 922640662, 52494532886, 62976631062, 42073735446, 38021128470, 49521426710, 51785834774, 1560297750, 59706073366, 13895139606, 39740449046, 35832348950, 8197267734, 30065885462, 21696160022, 15606235414, 67751534870, 40134967574, 10181878038]) (by decide +kernel)
private theorem s14_5_70 : Checked 36 32 10181878038 9045221654 :=
  chunk (as:=[26977386774, 63871672598, 65490190614, 38102966550, 8374993174, 38272131350, 42427941142, 16672825622, 15442788630, 16580632854, 56329568534, 47555092758, 54742237462, 33734680854, 63680741654, 18437316886, 11887329558, 18597306646, 35961241878, 64649765142, 59420721430, 60683346198, 43888607510, 38561849622, 42136387862, 34868846870, 63028920598, 16205816086, 42571415830, 58419208470, 46539669782, 9045221654]) (by decide +kernel)
private theorem s14_5_71 : Checked 36 32 9045221654 51537715478 :=
  chunk (as:=[3938074902, 23878983958, 10146349334, 48559366422, 64943571222, 16876986646, 26669941014, 32682483990, 10564813078, 32917446934, 67968762134, 2395021590, 12811780374, 6643671318, 66604171542, 46685954326, 46553252118, 38910320918, 41753575702, 3048022294, 57076105494, 2579652886, 57666896150, 68681146646, 63464423702, 5328363798, 38639042838, 11814379798, 8912126230, 32032842006, 48339026198, 51537715478]) (by decide +kernel)
private theorem s14_5_72 : Checked 36 32 51537715478 22014009622 :=
  chunk (as:=[59005092118, 17147126038, 57185468694, 6444359958, 46778040598, 1848795414, 30331568406, 63028273430, 15761555734, 59949736214, 24939397398, 44015100182, 31371575574, 23618019606, 66818081046, 53887574294, 21970436374, 23815020822, 47554298134, 13965795606, 58531528982, 469917974, 63970935062, 52235280662, 20309229846, 26866114838, 23149478166, 65983815958, 65472315670, 44913549590, 21357068566, 22014009622]) (by decide +kernel)
private theorem s14_5_73 : Checked 36 32 22014009622 55950123286 :=
  chunk (as:=[66634531094, 2555142422, 27074560278, 67635061014, 25299009814, 52394352918, 5379653910, 24713306390, 29002973462, 51053617430, 14264893718, 49488666902, 16653762838, 6157132054, 9947513110, 19355869462, 31470534934, 14264590614, 44555370774, 8433508630, 5989482774, 42660421910, 22887727382, 25916023062, 43751194902, 66850414870, 2014380310, 67195969814, 14129840406, 37015675158, 15573123350, 55950123286]) (by decide +kernel)
private theorem s14_5_74 : Checked 36 32 55950123286 23943389462 :=
  chunk (as:=[5636768022, 55415955734, 6031737110, 12735815958, 23004725526, 48070025494, 57326108950, 55193313558, 40809939222, 6782738710, 15661596950, 43931214102, 1457799446, 23399915798, 17644060950, 38972629270, 50944688406, 4504445206, 26700218646, 20760568086, 45327859990, 55717290262, 53149630742, 18026537238, 42002170134, 53525111062, 49204494614, 45331063062, 53443051798, 49695056150, 64122192150, 23943389462]) (by decide +kernel)
private theorem s14_5_75 : Checked 36 32 23943389462 27512742166 :=
  chunk (as:=[11051614486, 68305051926, 37392548118, 912072982, 62930305302, 47881281814, 13382385942, 17247445270, 57406800150, 24730165526, 11999969558, 4408287510, 54821929238, 20468097302, 61638115606, 10312950038, 35144745238, 39044538646, 45109018902, 4792852758, 11844731158, 40294834454, 16193618198, 21033853206, 50176868630, 899178774, 61858709782, 12217032982, 16562536726, 5323514134, 7671054614, 27512742166]) (by decide +kernel)
private theorem s14_5_76 : Checked 36 32 27512742166 10337067286 :=
  chunk (as:=[19679297814, 36340261142, 16785932566, 27784978710, 2888843542, 30974042390, 59993686294, 21823430934, 33075642646, 16865845526, 26952663318, 40928092438, 24794906902, 7646109974, 43866849558, 34157568278, 11098800406, 15359303958, 64063078678, 24032125206, 22158524694, 42748502294, 42630316310, 5661729046, 62587814166, 35858702614, 62743707926, 58333405462, 66948710678, 51758653718, 43502993686, 10337067286]) (by decide +kernel)
private theorem s14_5_77 : Checked 36 32 10337067286 13939974422 :=
  chunk (as:=[63547523350, 9131811094, 52441710870, 46026006806, 26506969366, 32127475990, 53295382806, 3909558550, 60812574998, 45550690582, 66207154454, 65997447446, 22156689686, 46556668182, 15450439958, 17342603542, 54421766422, 47147933974, 25362235670, 26552901910, 22498263318, 47358042390, 33759363350, 63899640086, 5230706966, 24840266006, 25234047254, 12569354518, 18290589974, 26412474646, 14902034710, 13939974422]) (by decide +kernel)
private theorem s14_5_78 : Checked 36 32 13939974422 62195441942 :=
  chunk (as:=[54357803286, 8573968662, 60658352406, 60114673942, 8911864086, 11965456662, 35448619286, 46200725782, 68593008918, 8527569174, 41834053910, 24469643542, 23066853654, 12796715286, 1940586774, 9310511382, 16719167766, 26650370326, 27908178198, 15794512150, 23450370326, 12901835030, 32614318358, 4738982166, 54484418838, 42921910550, 58197082390, 40365007126, 25928417558, 19227631894, 36339122454, 62195441942]) (by decide +kernel)
private theorem s14_5_79 : Checked 36 32 62195441942 24157298966 :=
  chunk (as:=[28097265942, 41595724054, 17125671190, 24400175382, 50448056598, 3455213846, 57271582998, 27850645782, 10027942166, 38823026966, 35219636502, 27627954454, 3684974870, 22212927766, 27412594966, 16084312342, 1992966422, 53405835542, 57322832150, 13248569622, 43654332694, 16001425686, 16327835926, 42374471958, 66148778262, 37003747606, 10184884502, 60669632790, 11596480790, 35790938390, 48875897110, 24157298966]) (by decide +kernel)
private theorem s14_5_80 : Checked 36 32 24157298966 8592236822 :=
  chunk (as:=[30550933782, 53117477142, 66312274198, 67110773014, 67716006166, 33524179222, 66301919510, 4509344022, 52805648662, 33643061526, 15812591894, 16634683670, 64120701206, 14491214102, 52322566422, 23285932310, 17138598166, 27573117206, 18026397974, 53157372182, 2160083222, 54693880086, 26926842134, 5527511318, 38025969942, 68205175062, 25833832726, 12833595670, 54198026518, 28270551318, 63769870614, 8592236822]) (by decide +kernel)
private theorem s14_5_81 : Checked 36 32 8592236822 48970801430 :=
  chunk (as:=[51065274646, 52484137238, 14726529302, 13411098902, 53753168150, 4612841750, 51013681430, 29545144598, 51014680854, 64475390230, 49161502998, 44656828694, 1084506390, 8841486614, 46991606038, 8081580310, 36302373142, 1916559638, 12879986966, 60509987094, 40886092054, 52860969238, 43825692950, 51148955926, 49656774934, 26585096470, 36910989590, 49479229718, 52247675158, 13930225942, 3225092374, 48970801430]) (by decide +kernel)
private theorem s14_5_82 : Checked 36 32 48970801430 3005423894 :=
  chunk (as:=[11542348054, 33404248342, 24822219030, 13272686870, 22467854614, 14247158038, 54641754390, 51435217174, 58526679318, 14835802390, 64516849942, 38025634070, 48165568790, 2461950230, 26770866454, 3002278166, 41817882902, 55507181846, 25089605910, 6265053462, 19021185302, 56254161174, 49391534358, 8899731734, 58645168406, 31513403670, 1422983446, 43720450326, 16398958870, 64190570774, 51774161174, 3005423894]) (by decide +kernel)
private theorem s14_5_83 : Checked 36 32 3005423894 54893158678 :=
  chunk (as:=[34137063702, 26965991702, 36855677206, 15407587606, 22664986902, 61303054614, 55795187990, 46775345430, 65459863830, 22045810966, 57633997078, 28567478550, 17777836310, 11341291798, 9561637142, 26955948310, 44271550742, 926703894, 15581118742, 52574363926, 52110049558, 16135643414, 15656747286, 25865691414, 28165161238, 47606948118, 11929714966, 67514736918, 16025665814, 491675926, 7134183702, 54893158678]) (by decide +kernel)
private theorem s14_5_84 : Checked 36 32 54893158678 20537614614 :=
  chunk (as:=[62092099862, 30434681110, 39871381782, 34764300566, 43154161942, 8962334998, 36908237078, 26655269142, 1400258838, 1296589078, 28563276054, 33948770582, 34995454230, 38247751958, 27223851286, 31473213718, 61027795222, 51329655062, 46346338582, 66444927254, 33432813846, 37916664086, 36724736278, 7272341782, 62050943254, 15994478870, 19257164054, 44911632662, 15945974038, 50148040982, 59072250134, 20537614614]) (by decide +kernel)
private theorem s14_5_85 : Checked 36 32 20537614614 32730456342 :=
  chunk (as:=[15766012182, 65503256854, 61568516374, 28309266710, 42076225814, 28369379606, 15177548054, 52764811542, 65644413206, 6359114006, 38826737942, 46133223702, 36652204310, 10586317078, 53568274710, 53312954646, 28115091734, 41242353942, 3350528278, 14204870934, 11223974166, 2797756694, 6378946838, 2159485206, 4693836054, 37188296982, 35434594582, 65719574806, 33859846422, 58087858454, 56241094934, 32730456342]) (by decide +kernel)
private theorem s14_5_86 : Checked 36 32 32730456342 29446316310 :=
  chunk (as:=[36641063190, 34880643350, 4286906646, 60651544854, 39513506070, 52230775062, 6994460950, 60696240406, 25106465046, 45571662102, 29486022934, 63661220118, 64405913878, 47693324566, 17509843222, 64608215318, 66648162582, 43293368598, 2675245334, 54986088726, 49757045014, 20954898710, 66437185814, 9570820374, 6702907670, 20910203158, 44775309590, 8689623318, 32907739414, 25133211926, 51908378902, 29446316310]) (by decide +kernel)
private theorem s14_5_87 : Checked 36 32 29446316310 13956751638 :=
  chunk (as:=[60846391574, 67902398742, 482672918, 15273369878, 29510091030, 39425564950, 49218519318, 12281389334, 3048620310, 55466025238, 49715151126, 37828501782, 26770424086, 33487216918, 35465658646, 47759696150, 64806863126, 1329357078, 60007186710, 19154149654, 23790108950, 12243329302, 45855736086, 48280051990, 53800747286, 19287007510, 16090464534, 3219734, 42198122774, 61023871254, 53707735318, 13956751638]) (by decide +kernel)
private theorem s14_5_88 : Checked 36 32 13956751638 48857555222 :=
  chunk (as:=[64373801238, 67612991766, 43226824982, 20403003670, 7049593110, 58757112086, 57175114006, 23299825942, 14687813910, 28811223318, 58225393942, 62268711190, 19560415510, 7511892246, 37827051798, 14159126806, 35929080086, 33478697238, 65807909142, 55841726742, 63900238102, 46640816406, 32832422166, 66193924374, 51447742742, 6465020182, 37108121878, 54172655894, 23596384534, 41692324118, 31020744982, 48857555222]) (by decide +kernel)
private theorem s14_5_89 : Checked 36 32 48857555222 18369159446 :=
  chunk (as:=[20463632662, 12218818838, 8820949270, 38644031766, 67174940950, 36288225558, 64435454230, 42966917398, 40814133526, 49979875606, 45403406614, 50562408726, 54234726678, 67360416022, 19611189526, 29019545878, 15364407574, 45403103510, 26301759766, 52456923414, 43570446614, 67356483862, 30403920150, 5514928406, 44824936726, 5647130902, 48185278742, 46794875158, 34530935062, 53121802518, 35974218006, 18369159446]) (by decide +kernel)
private theorem s14_5_90 : Checked 36 32 18369159446 27164614934 :=
  chunk (as:=[34627797270, 47899762966, 11400446230, 61054198038, 56290722070, 44848800022, 13302694166, 39087186198, 5376459030, 7856480534, 55390044438, 6350250262, 36891279638, 7293788438, 18717802774, 9981600022, 62755848470, 33495474454, 10594091286, 11096891670, 1304445206, 39611162902, 536281366, 59902468374, 40928428310, 22386598166, 24508432662, 24929968406, 56664277270, 22851510550, 50163548438, 27164614934]) (by decide +kernel)
private theorem s14_5_91 : Checked 36 32 27164614934 2816680214 :=
  chunk (as:=[7830389014, 7101767958, 51351191830, 27755618582, 48971661590, 63987409174, 33783480598, 59123376406, 43448156438, 62311129366, 28106096918, 26956865814, 8651030806, 51606610198, 26204635414, 9239208214, 61988290838, 33675829526, 48330244374, 1571627286, 47278211350, 52105994518, 55922065686, 58614817046, 68430479638, 59954979094, 2802909462, 405872918, 49848533270, 47199445270, 8744796438, 2816680214]) (by decide +kernel)
private theorem s14_5_92 : Checked 36 32 2816680214 41475580182 :=
  chunk (as:=[27195490582, 15939166486, 54366896406, 54628524310, 49059741974, 12720431382, 937885974, 1422336278, 6232097046, 759718166, 15141503254, 9789579542, 40901034262, 8719851798, 4138402070, 45968728342, 22909960470, 20728013078, 13597212950, 46580703510, 6052397334, 67444564246, 65178894614, 23915340054, 1384530198, 66997215510, 68112417046, 61554630934, 12187877654, 27062591766, 5922029846, 41475580182]) (by decide +kernel)
private theorem s14_5_93 : Checked 36 32 41475580182 68700807446 :=
  chunk (as:=[38851461398, 35975356694, 34188099862, 17034977558, 31875678486, 24611283222, 43631706390, 58670391574, 66181284118, 27297079574, 32921157910, 39153901846, 51147718934, 32598024470, 63768822038, 63513501974, 42610606358, 37484257558, 37173395734, 23331676438, 64374194454, 48431784214, 45570523414, 34908610838, 53549089046, 66716197142, 62815011094, 11495612694, 51576586518, 23191249174, 13828292886, 68700807446]) (by decide +kernel)
private theorem s14_5_94 : Checked 36 32 68700807446 41794347286 :=
  chunk (as:=[14629355798, 22532612374, 8045003030, 48303513878, 67967664406, 51693904150, 8605073686, 25799631126, 20274626838, 37518598422, 6400573718, 66345574678, 17698144534, 9575489814, 24489165078, 27564122390, 15645425942, 40609014038, 41866821910, 66260377878, 61031334166, 11828093206, 20803158294, 59499815190, 55558160662, 18225848598, 27058569494, 37143781654, 1232355606, 26743824662, 24527962390, 41794347286]) (by decide +kernel)
private theorem s14_5_95 : Checked 36 32 41794347286 5903687958 :=
  chunk (as:=[14138622230, 34079531286, 20346896662, 10441531670, 15014576406, 17413857558, 4658233622, 18186969366, 66936258838, 1242063126, 36293378326, 60913950998, 21938585878, 66236342550, 7011500310, 45075341590, 28836512022, 52332093718, 17594384662, 20764762390, 12515819798, 12780200214, 13106610454, 21973377302, 35010265366, 63847293206, 4816175382, 55300923670, 31997575446, 30422229270, 11294933270, 5903687958]) (by decide +kernel)
private theorem s14_5_96 : Checked 36 32 5903687958 35435782422 :=
  chunk (as:=[14444806422, 39158833430, 9403957526, 8054972694, 40872460566, 238182678, 30868439318, 50680242454, 53879390486, 36864286998, 68425941270, 58510614806, 22244770070, 49924694294, 14741602582, 24359674134, 3179954454, 47974211862, 53459878166, 17723891990, 7528792342, 6375498006, 34443034902, 47403442454, 49837130006, 13444342038, 46234927382, 18202304790, 50976801046, 57261580566, 4714070294, 35435782422]) (by decide +kernel)
private theorem s14_5_97 : Checked 36 32 35435782422 30717190422 :=
  chunk (as:=[7041859862, 49262911766, 767885590, 35959677206, 67711811862, 14276518166, 58529874198, 64978624790, 2696298774, 44074295574, 11580539158, 52173021462, 25780568342, 46422450454, 56655282454, 7007838486, 54555984150, 20170170646, 59050885398, 7896637718, 37664866582, 30312390934, 66374271254, 37190312214, 33550647574, 59871093014, 59459567894, 59142906134, 10371744022, 30036353302, 17183736086, 30717190422]) (by decide +kernel)
private theorem s14_5_98 : Checked 36 32 30717190422 57766256918 :=
  chunk (as:=[64155697430, 118251798, 51665764630, 16493912342, 49311400214, 288514326, 34240659734, 13854253334, 10208297238, 56711733526, 22640918806, 58426728726, 68566663446, 1388208406, 53614412054, 8370987286, 25711755542, 5041316118, 15425929494, 13781246230, 58749632790, 50885452054, 52612759830, 63660564758, 55423942934, 17554759958, 58331300118, 27614322966, 66864824598, 60969345302, 18488164630, 57766256918]) (by decide +kernel)
private theorem s14_5_99 : Checked 36 32 57766256918 132325654 :=
  chunk (as:=[24473387286, 64546955542, 55109288214, 33661198614, 58098467094, 45196927254, 48278995222, 604446998, 27878899990, 40299421974, 725680406, 29641220374, 38178930966, 36037353750, 23520280854, 12997304598, 26017939734, 21327798550, 57457049878, 57943073046, 59626242326, 53716607254, 61827645718, 39824335126, 29238903062, 55123140886, 118554902, 57851060502, 29984309526, 33777672470, 18945343766, 132325654]) (by decide +kernel)
private theorem s14_5_100 : Checked 36 32 132325654 17316389142 :=
  chunk (as:=[33101070614, 25065971990, 8732868886, 42280493334, 54965322006, 12183560470, 65899266326, 1959207190, 11063935254, 23845167382, 1719730454, 4957741334, 61838999830, 60796330262, 54067396886, 21809537302, 34184249622, 3011272982, 175440150, 13831577878, 15179202838, 23958020374, 31356027158, 44853305622, 67419652374, 53575442710, 43953226006, 3035701526, 59969388822, 51221782806, 6458900758, 17316389142]) (by decide +kernel)
private theorem s14_5_101 : Checked 36 32 17316389142 40246649110 :=
  chunk (as:=[36167106838, 21479842070, 15397617942, 37972943126, 41002483990, 57360408854, 24841224470, 60281004310, 146161942, 16022790422, 59227832598, 25732129046, 18398593302, 5217607958, 31019696406, 32911859990, 20598898966, 25136226582, 2276786454, 13131129110, 57394872598, 3871498518, 1010237718, 61215285526, 48717250838, 12492235030, 25770918166, 221323542, 54260941078, 11916960022, 27250065686, 40246649110]) (by decide +kernel)
private theorem s14_5_102 : Checked 36 32 40246649110 64879796502 :=
  chunk (as:=[39862288662, 16627032342, 52605288726, 68167737622, 12669960470, 25387229462, 46722908438, 38147662102, 19737755926, 3695730966, 60624535830, 310452502, 67627139350, 63799451926, 7846166806, 5552414998, 7592362262, 65841946902, 48846143766, 51764863254, 46535819542, 56388378902, 5233901846, 51446751510, 55021289750, 4804075798, 67323887894, 3320914198, 46866383126, 19764502806, 33654767894, 64879796502]) (by decide +kernel)
private theorem s14_5_103 : Checked 36 32 64879796502 21472944406 :=
  chunk (as:=[42592780566, 45353820438, 31621185814, 1314726166, 519061782, 55531692310, 39554842902, 2617712918, 23449714966, 2852675862, 29314056470, 58229596438, 60056420630, 19528573206, 45129335062, 25211117846, 7898546454, 17435484438, 63228412182, 58882597142, 9831465238, 24054489366, 19012190486, 12846571798, 16219783446, 35393134870, 68703813910, 7519412502, 13207093526, 53507678486, 18274255126, 21472944406]) (by decide +kernel)
private theorem s14_5_104 : Checked 36 32 21472944406 34898911510 :=
  chunk (as:=[20350386454, 12852158742, 9940828438, 36509131030, 33893138710, 23323631894, 266797334, 7193698582, 63006195990, 21295030550, 29234364694, 31130198294, 35666542870, 62272725270, 36753309974, 15232868630, 495599894, 53879791894, 26079461654, 1080893718, 2696954134, 21944754454, 42496098582, 47940313366, 24604197142, 39751016726, 36034380054, 1559306518, 9637740822, 32028647702, 51421839638, 34898911510]) (by decide +kernel)
private theorem s14_5_105 : Checked 36 32 34898911510 51655155990 :=
  chunk (as:=[19389890838, 41209848086, 14189658390, 3210551574, 55363780886, 48099385622, 61214228758, 37598208278, 59067744534, 46758650134, 52919599382, 10833961238, 46718533910, 1862164758, 40012284182, 6470967574, 52945371414, 9969623318, 57440272662, 12728475926, 53234123030, 38365454614, 35772629270, 4441186582, 5096489238, 28195709206, 23489216790, 45721133334, 9834873110, 24130773270, 28458025238, 51655155990]) (by decide +kernel)
private theorem s14_5_106 : Checked 36 32 51655155990 11058487574 :=
  chunk (as:=[35701539094, 33941119254, 27506573590, 42800587030, 53069496598, 35185123606, 1491534102, 25128542486, 19335102742, 36847509782, 54316302614, 48226181398, 48702439702, 62054621462, 47708832022, 8907858198, 46649721110, 34569216278, 48175055126, 50825339158, 6673154326, 42832388374, 66034532630, 13731569942, 29117268246, 49230143766, 62089396502, 41036095766, 66327953686, 45400088854, 16877551894, 11058487574]) (by decide +kernel)
private theorem s14_5_107 : Checked 36 32 11058487574 6037905686 :=
  chunk (as:=[49706320150, 38240280854, 15917711638, 22386909462, 7095730454, 34996379926, 34857222422, 21542412566, 10162159894, 46205002006, 33474806038, 60242862358, 67706831126, 50532868374, 40163279126, 31787786518, 56619581718, 34749571350, 49403986198, 43447558422, 50499436822, 10230063382, 29078520086, 16738885910, 63061770518, 5194146070, 48973807894, 42281804054, 12267569430, 9618481430, 54915694870, 6037905686]) (by decide +kernel)
private theorem s14_5_108 : Checked 36 32 6037905686 48991772950 :=
  chunk (as:=[23974265110, 66405032214, 46850703638, 14900076822, 67313352982, 35269009686, 55698718998, 26118398230, 37370609942, 3980943638, 39837565206, 19453255958, 3320070422, 11941077270, 56751751446, 38452535574, 15393767702, 45424075030, 51178176790, 19737157910, 35043426582, 47043469590, 38335349014, 44316434710, 23933108502, 48743604502, 41268871446, 45448503574, 19704070422, 13103948054, 30618091798, 48991772950]) (by decide +kernel)
private theorem s14_5_109 : Checked 36 32 48991772950 52594680086 :=
  chunk (as:=[7712948502, 4836843798, 30966874390, 15961235734, 56571740438, 62192247062, 66180284694, 59744133398, 4978000150, 24075854102, 1782645014, 44522610966, 52221460758, 16491897110, 45515211030, 21637570838, 7177126166, 25673097494, 38247137558, 30847869206, 1023426838, 8703336726, 46644265238, 68194607382, 43885412630, 29135233302, 38118949142, 51224060182, 48355361046, 13527572758, 2017132822, 52594680086]) (by decide +kernel)
private theorem s14_5_110 : Checked 36 32 52594680086 6360867094 :=
  chunk (as:=[58652770582, 12868935958, 56363385110, 12870033686, 4616896790, 59210096918, 31153651990, 59085627670, 38528237846, 12822536470, 37539086614, 54534414614, 18771886358, 68631290134, 57775161622, 22195413270, 46783938838, 65305075990, 6433341718, 11499544854, 1975533846, 17196802326, 36909285654, 444014870, 58779386134, 21447074070, 10952442134, 18890170646, 30223384854, 6342730006, 23454220566, 6360867094]) (by decide +kernel)
private theorem s14_5_111 : Checked 36 32 6360867094 2682462486 :=
  chunk (as:=[49572102422, 37300756758, 21420638486, 20105208086, 46153089302, 42109919510, 35796746518, 49325482262, 40092713238, 51707928854, 48104538390, 31922921750, 7979942166, 26507895062, 40297496854, 3199410454, 14877868310, 40520933654, 1488257302, 8953602326, 65129169174, 11706458390, 54982541590, 38079504662, 27494072598, 24118845718, 14479851798, 64964600086, 50251186454, 14316101910, 10221191446, 2682462486]) (by decide +kernel)
private theorem s14_5_112 : Checked 36 32 2682462486 21477138710 :=
  chunk (as:=[26255966486, 57412444438, 19067633942, 62815805718, 11881431318, 29229211926, 19057279254, 51753984278, 57100615958, 55117898006, 20107559190, 55289389334, 68415668502, 18786181398, 22257795350, 10401030422, 30023500054, 23278149910, 48091169046, 66042274070, 23634919702, 67578781974, 39811744022, 1232544022, 42320937238, 55320273174, 64488538390, 60078235926, 49903059222, 66925256982, 25115164950, 21477138710]) (by decide +kernel)
private theorem s14_5_113 : Checked 36 32 21477138710 44675834134 :=
  chunk (as:=[21000503574, 22419366166, 1841627414, 60655739158, 23688397078, 8907809046, 20948910358, 16660242710, 12359975190, 34410619158, 44866535702, 48951795990, 65509015830, 4546519318, 51286573334, 12376547606, 6237602070, 6211526934, 42944758038, 47625085206, 36591124758, 31386132758, 65300529430, 46853988630, 28181938454, 22290129174, 6846218518, 2234589462, 39362773270, 9635258646, 50469732630, 44675834134]) (by decide +kernel)
private theorem s14_5_114 : Checked 36 32 44675834134 50250064150 :=
  chunk (as:=[7247380758, 63469019414, 54886990102, 8977719574, 35352756502, 18542125334, 7397114134, 29960380694, 11282039062, 62080442646, 43042013462, 68090405142, 61050470678, 15346852118, 5296029974, 7297245462, 3163177238, 25442410774, 37974507798, 53509693718, 57675890966, 60549128470, 2146894102, 56144371990, 11400528150, 10038567190, 48667623702, 22245613846, 37873795350, 25535865110, 56069128470, 50250064150]) (by decide +kernel)
private theorem s14_5_115 : Checked 36 32 50250064150 16238453014 :=
  chunk (as:=[29842096406, 48440828182, 23970775318, 19702554902, 9780085014, 14058414358, 42910286102, 25300508950, 43985027350, 17750843670, 1799422230, 58632249622, 4892934422, 49995997462, 65396211990, 5481111830, 39976583446, 13811605782, 54235824406, 65459265814, 64994951446, 37610479894, 62901387542, 47340527894, 66819866902, 43311980822, 7634747670, 46039900438, 20320633110, 64916185366, 54378823958, 16238453014]) (by decide +kernel)
private theorem s14_5_116 : Checked 36 32 16238453014 7652712726 :=
  chunk (as:=[66387067158, 51909517590, 9806610710, 39059267862, 13089390870, 30437171478, 49793138966, 30950236438, 57234833686, 48541229334, 7088439574, 38243737878, 56470290710, 8182980886, 57288622358, 61537984790, 30963024150, 21264883990, 33461436694, 27790221590, 46317715734, 67981435158, 66789507350, 11567309078, 66345910550, 37469315350, 6372262166, 14846861590, 63190614294, 63032942870, 54777282838, 7652712726]) (by decide +kernel)
private theorem s14_5_117 : Checked 36 32 7652712726 11255619862 :=
  chunk (as:=[63010652438, 1078747414, 5733941526, 49784103190, 20601389334, 32664346902, 2292646166, 5520171286, 9809838358, 19244015894, 51711639830, 24658387222, 40947171606, 57830957334, 14913569046, 23248183574, 66769797398, 54127255830, 33415299350, 1319969046, 32698810646, 32862527766, 2083979542, 32224256278, 51938476310, 24303395094, 22549692694, 1295065366, 55334682902, 45202956566, 51946127638, 11255619862]) (by decide +kernel)
private theorem s14_5_118 : Checked 36 32 11255619862 42331218198 :=
  chunk (as:=[15166226710, 56355479830, 60121481494, 56356577558, 52398407958, 65115676950, 62829035798, 30631469334, 37991366934, 49866629398, 33780990230, 7826645270, 68700881174, 448684310, 38984679702, 43133378838, 62353195286, 56178270486, 6970212630, 67870990614, 54052012310, 59609604374, 19192545558, 48225526038, 53947547926, 33795105046, 57660211478, 12984590614, 28612772118, 3658375446, 39023477014, 42331218198]) (by decide +kernel)
private theorem s14_5_119 : Checked 36 32 42331218198 52611457302 :=
  chunk (as:=[30781620502, 3477889302, 21957509398, 53928075542, 8035254550, 52310466838, 1973879062, 16576356630, 24523456790, 42581123350, 28240314646, 24943599894, 39655325974, 37782184214, 31170691350, 9104990486, 51921961238, 14214258966, 47122284822, 40628986134, 28085076246, 33718165782, 67330572566, 35395150102, 66685649174, 57941713174, 54745170198, 38657925398, 37903155478, 48138969366, 40822833430, 52611457302]) (by decide +kernel)
private theorem s14_5_120 : Checked 36 32 52611457302 18792784150 :=
  chunk (as:=[17129160982, 3188482326, 4572119318, 41877840150, 28524429590, 11512471830, 9930473750, 36184727830, 36162650390, 67465928982, 2390819094, 6434136342, 58215121174, 37576663318, 16352215318, 35633963286, 31634112790, 37773664534, 61512941846, 17187021078, 16655597846, 68115652886, 37127389462, 10359349526, 4203102486, 53709660438, 24223219990, 6928015638, 27891351830, 3037618454, 955973910, 18792784150]) (by decide +kernel)
private theorem s14_5_121 : Checked 36 32 18792784150 22664126742 :=
  chunk (as:=[67708272918, 16513786134, 13115916566, 34349064470, 54290039062, 66352996630, 8600879382, 64441753878, 45109100822, 54274842902, 41108439318, 11907703062, 58529693974, 28705710358, 23906156822, 41904447766, 11069440278, 15338332438, 47776596246, 48161956118, 56455348502, 37291712790, 17519018262, 26989764886, 57709838614, 27121967382, 940638486, 25320038678, 56005771542, 40236900630, 14499381526, 22664126742]) (by decide +kernel)
private theorem s14_5_122 : Checked 36 32 22664126742 40049516822 :=
  chunk (as:=[4563026198, 655122710, 50055151894, 13809557782, 456147222, 6194094358, 26187596054, 34792218902, 9671426326, 55101120790, 51095077142, 10645217558, 6826508566, 54538428694, 65962443030, 5686632726, 32691077398, 29200507158, 40658862358, 6801924374, 31369216278, 9546391830, 30601052438, 29837697302, 10863657238, 26681565462, 28803399958, 20635001110, 52369309974, 44326347030, 45868581142, 40049516822]) (by decide +kernel)
private theorem s14_5_123 : Checked 36 32 40049516822 24291516694 :=
  chunk (as:=[12125356310, 45756473622, 29876355350, 6280782102, 18906890518, 25332703510, 55258317078, 11878736150, 39153189142, 32246358294, 15221195030, 65611571478, 64485605654, 30131773718, 21909668118, 56483848470, 57693323542, 20790927638, 26855407894, 57406202134, 34393309462, 56400961814, 51627098390, 28550045974, 29775773974, 29890208022, 15687811350, 4700840214, 19783762198, 42904477974, 30219632918, 24291516694]) (by decide +kernel)
private theorem s14_5_124 : Checked 36 32 24291516694 45770547478 :=
  chunk (as:=[5720654102, 3054264598, 32892059926, 41743622422, 44764774678, 17015398678, 65362395414, 31487107350, 62066671894, 22234554646, 19436470550, 48444285206, 2246328598, 38784622870, 42793107734, 15903957270, 61564666134, 50792784150, 43661984022, 59465605398, 36117168406, 28789858582, 60883927318, 53980111126, 48629170454, 19752575254, 55227515158, 5720056086, 59432517910, 48537428246, 18806931734, 45770547478]) (by decide +kernel)
private theorem s14_5_125 : Checked 36 32 45770547478 30046101782 :=
  chunk (as:=[51736363286, 23090454806, 38483067158, 21329944854, 18990776598, 46086119702, 65106542870, 54375424278, 10346709270, 65951785238, 45806059798, 52038803734, 38262817046, 2533253398, 16524181782, 33448730902, 21135769878, 67549028630, 24288493846, 1856839958, 68669161750, 18367013142, 24095686934, 22023708950, 40664187158, 62421229846, 15570370838, 58740252950, 12921880854, 44666085654, 43893063958, 30046101782]) (by decide +kernel)
private theorem s14_5_126 : Checked 36 32 30046101782 54679249174 :=
  chunk (as:=[61873996054, 44007448854, 55289643286, 35418611990, 12133089558, 4449263894, 38669844758, 47274467606, 58929332502, 7453827350, 45055279382, 44870738198, 30583046422, 5280522518, 45964001558, 23269155094, 2760524054, 53493915926, 3212116246, 10425803030, 13786693910, 67662668054, 50867929366, 29435044118, 25493389590, 48290619670, 65713275158, 50028683542, 14117257494, 48218661142, 54592733462, 54679249174]) (by decide +kernel)
private theorem s14_5_127 : Checked 36 32 54679249174 1608720662 :=
  chunk (as:=[44203393302, 12604694806, 33231798550, 31916368150, 62259216662, 64658497814, 34723004694, 31071871254, 28281553174, 14126965014, 14818541846, 30849179926, 34823487766, 10401767702, 19896402198, 66550178070, 7361675542, 30857257238, 4709482774, 25059729686, 33990656278, 34255036694, 34581446934, 9088475414, 30715298070, 68142260502, 17701077270, 33826087190, 44882477334, 8947392790, 41359704342, 1608720662]) (by decide +kernel)
private theorem tail8 : Checked 36 8 37499379990 13892002070 :=
  chunk (as:=[27023524118, 29784563990, 16051929366, 49096237334, 45079347478, 47478628630, 51902873878, 13892002070]) (by decide +kernel)
theorem peakPath : Checked 36 2024 1608720662 13892002070 := (link (link (link (link (link (link s14_5_0 s14_5_1) (link s14_5_2 s14_5_3)) (link (link s14_5_4 s14_5_5) (link s14_5_6 s14_5_7))) (link (link (link s14_5_8 s14_5_9) (link s14_5_10 s14_5_11)) (link (link s14_5_12 s14_5_13) (link s14_5_14 s14_5_15)))) (link (link (link (link s14_5_16 s14_5_17) (link s14_5_18 s14_5_19)) (link (link s14_5_20 s14_5_21) (link s14_5_22 s14_5_23))) (link (link (link s14_5_24 s14_5_25) (link s14_5_26 s14_5_27)) (link (link s14_5_28 s14_5_29) (link s14_5_30 s14_5_31))))) (link (link (link (link (link s14_5_32 s14_5_33) (link s14_5_34 s14_5_35)) (link (link s14_5_36 s14_5_37) (link s14_5_38 s14_5_39))) (link (link (link s14_5_40 s14_5_41) (link s14_5_42 s14_5_43)) (link (link s14_5_44 s14_5_45) (link s14_5_46 s14_5_47)))) (link (link (link (link s14_5_48 s14_5_49) (link s14_5_50 s14_5_51)) (link (link s14_5_52 s14_5_53) (link s14_5_54 s14_5_55))) (link (link (link s14_5_56 s14_5_57) (link s14_5_58 s14_5_59)) (link (link s14_5_60 s14_5_61) (link s14_5_62 tail8))))))
theorem peakCycle : safeCycle 36 4096 (rim (endBits 5 (EndpointBand.band[14]! >>> 1865)))=true := (close (by decide) (by decide +kernel) (link (link (link (link (link (link (link s14_5_0 s14_5_1) (link s14_5_2 s14_5_3)) (link (link s14_5_4 s14_5_5) (link s14_5_6 s14_5_7))) (link (link (link s14_5_8 s14_5_9) (link s14_5_10 s14_5_11)) (link (link s14_5_12 s14_5_13) (link s14_5_14 s14_5_15)))) (link (link (link (link s14_5_16 s14_5_17) (link s14_5_18 s14_5_19)) (link (link s14_5_20 s14_5_21) (link s14_5_22 s14_5_23))) (link (link (link s14_5_24 s14_5_25) (link s14_5_26 s14_5_27)) (link (link s14_5_28 s14_5_29) (link s14_5_30 s14_5_31))))) (link (link (link (link (link s14_5_32 s14_5_33) (link s14_5_34 s14_5_35)) (link (link s14_5_36 s14_5_37) (link s14_5_38 s14_5_39))) (link (link (link s14_5_40 s14_5_41) (link s14_5_42 s14_5_43)) (link (link s14_5_44 s14_5_45) (link s14_5_46 s14_5_47)))) (link (link (link (link s14_5_48 s14_5_49) (link s14_5_50 s14_5_51)) (link (link s14_5_52 s14_5_53) (link s14_5_54 s14_5_55))) (link (link (link s14_5_56 s14_5_57) (link s14_5_58 s14_5_59)) (link (link s14_5_60 s14_5_61) (link s14_5_62 s14_5_63)))))) (link (link (link (link (link (link s14_5_64 s14_5_65) (link s14_5_66 s14_5_67)) (link (link s14_5_68 s14_5_69) (link s14_5_70 s14_5_71))) (link (link (link s14_5_72 s14_5_73) (link s14_5_74 s14_5_75)) (link (link s14_5_76 s14_5_77) (link s14_5_78 s14_5_79)))) (link (link (link (link s14_5_80 s14_5_81) (link s14_5_82 s14_5_83)) (link (link s14_5_84 s14_5_85) (link s14_5_86 s14_5_87))) (link (link (link s14_5_88 s14_5_89) (link s14_5_90 s14_5_91)) (link (link s14_5_92 s14_5_93) (link s14_5_94 s14_5_95))))) (link (link (link (link (link s14_5_96 s14_5_97) (link s14_5_98 s14_5_99)) (link (link s14_5_100 s14_5_101) (link s14_5_102 s14_5_103))) (link (link (link s14_5_104 s14_5_105) (link s14_5_106 s14_5_107)) (link (link s14_5_108 s14_5_109) (link s14_5_110 s14_5_111)))) (link (link (link (link s14_5_112 s14_5_113) (link s14_5_114 s14_5_115)) (link (link s14_5_116 s14_5_117) (link s14_5_118 s14_5_119))) (link (link (link s14_5_120 s14_5_121) (link s14_5_122 s14_5_123)) (link (link s14_5_124 s14_5_125) (link s14_5_126 s14_5_127))))))))
private theorem c14_5 : Dies 5 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=27) (n:=4096) (by decide +kernel) (close (by decide) (by decide +kernel) (link (link (link (link (link (link (link s14_5_0 s14_5_1) (link s14_5_2 s14_5_3)) (link (link s14_5_4 s14_5_5) (link s14_5_6 s14_5_7))) (link (link (link s14_5_8 s14_5_9) (link s14_5_10 s14_5_11)) (link (link s14_5_12 s14_5_13) (link s14_5_14 s14_5_15)))) (link (link (link (link s14_5_16 s14_5_17) (link s14_5_18 s14_5_19)) (link (link s14_5_20 s14_5_21) (link s14_5_22 s14_5_23))) (link (link (link s14_5_24 s14_5_25) (link s14_5_26 s14_5_27)) (link (link s14_5_28 s14_5_29) (link s14_5_30 s14_5_31))))) (link (link (link (link (link s14_5_32 s14_5_33) (link s14_5_34 s14_5_35)) (link (link s14_5_36 s14_5_37) (link s14_5_38 s14_5_39))) (link (link (link s14_5_40 s14_5_41) (link s14_5_42 s14_5_43)) (link (link s14_5_44 s14_5_45) (link s14_5_46 s14_5_47)))) (link (link (link (link s14_5_48 s14_5_49) (link s14_5_50 s14_5_51)) (link (link s14_5_52 s14_5_53) (link s14_5_54 s14_5_55))) (link (link (link s14_5_56 s14_5_57) (link s14_5_58 s14_5_59)) (link (link s14_5_60 s14_5_61) (link s14_5_62 s14_5_63)))))) (link (link (link (link (link (link s14_5_64 s14_5_65) (link s14_5_66 s14_5_67)) (link (link s14_5_68 s14_5_69) (link s14_5_70 s14_5_71))) (link (link (link s14_5_72 s14_5_73) (link s14_5_74 s14_5_75)) (link (link s14_5_76 s14_5_77) (link s14_5_78 s14_5_79)))) (link (link (link (link s14_5_80 s14_5_81) (link s14_5_82 s14_5_83)) (link (link s14_5_84 s14_5_85) (link s14_5_86 s14_5_87))) (link (link (link s14_5_88 s14_5_89) (link s14_5_90 s14_5_91)) (link (link s14_5_92 s14_5_93) (link s14_5_94 s14_5_95))))) (link (link (link (link (link s14_5_96 s14_5_97) (link s14_5_98 s14_5_99)) (link (link s14_5_100 s14_5_101) (link s14_5_102 s14_5_103))) (link (link (link s14_5_104 s14_5_105) (link s14_5_106 s14_5_107)) (link (link s14_5_108 s14_5_109) (link s14_5_110 s14_5_111)))) (link (link (link (link s14_5_112 s14_5_113) (link s14_5_114 s14_5_115)) (link (link s14_5_116 s14_5_117) (link s14_5_118 s14_5_119))) (link (link (link s14_5_120 s14_5_121) (link s14_5_122 s14_5_123)) (link (link s14_5_124 s14_5_125) (link s14_5_126 s14_5_127))))))))
private theorem s14_6_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c14_6 : Dies 6 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_6_0)
private theorem s14_7_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c14_7 : Dies 7 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_7_0)
private theorem s14_8_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c14_8 : Dies 8 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_8_0)
private theorem s14_9_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c14_9 : Dies 9 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_9_0)
private theorem s14_10_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c14_10 : Dies 10 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_10_0)
private theorem s14_11_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c14_11 : Dies 11 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_11_0)
private theorem s14_12_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c14_12 : Dies 12 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_12_0)
private theorem s14_13_0 : Checked 22 4 1143062 1143062 :=
  chunk (as:=[618774, 2191638, 3764502, 1143062]) (by decide +kernel)
private theorem c14_13 : Dies 13 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=5) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_13_0)
private theorem s14_14_0 : Checked 22 4 618774 618774 :=
  chunk (as:=[2191638, 3764502, 1143062, 618774]) (by decide +kernel)
private theorem c14_14 : Dies 14 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_14_0)
private theorem s14_15_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c14_15 : Dies 15 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_15_0)
private theorem s14_16_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c14_16 : Dies 16 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_16_0)
private theorem s14_17_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c14_17 : Dies 17 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_17_0)
private theorem s14_18_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c14_18 : Dies 18 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_18_0)
private theorem s14_19_0 : Checked 28 4 32338198 32338198 :=
  chunk (as:=[65892630, 233664790, 267219222, 32338198]) (by decide +kernel)
private theorem c14_19 : Dies 19 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=5) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_19_0)
private theorem s14_20_0 : Checked 32 16 4159533334 4159533334 :=
  chunk (as:=[3119345942, 3152900374, 2515366166, 3622662422, 2582475030, 1542287638, 4125978902, 938307862, 4193087766, 4226642198, 3589107990, 2548920598, 1508733206, 2616029462, 904753430, 4159533334]) (by decide +kernel)
private theorem c14_20 : Dies 20 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=8) (n:=16) (by decide +kernel) (close (by decide) (by decide +kernel) s14_20_0)
private theorem s14_21_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c14_21 : Dies 21 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_21_0)
private theorem s14_22_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c14_22 : Dies 22 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_22_0)
private theorem s14_23_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c14_23 : Dies 23 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_23_0)
private theorem s14_24_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c14_24 : Dies 24 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_24_0)
private theorem s14_25_0 : Checked 44 32 8689036390678 11987571274006 :=
  chunk (as:=[12157222482198, 14285378777366, 10254551970070, 2950960083222, 11710545883414, 8203705086230, 3279525081366, 2023247147286, 13462892540182, 335324999958, 3863640633622, 2744801653014, 7106340942102, 17205956538646, 16267506184470, 17210251505942, 1436984111382, 3015384592662, 2283092668694, 4875105431830, 14184447045910, 16175164387606, 11250984382742, 9994706448662, 9889479749910, 6107761045782, 290227843350, 5768458629398, 8480730476822, 4286694912278, 12694093394198, 11987571274006]) (by decide +kernel)
private theorem s14_25_1 : Checked 44 32 11987571274006 13087082901782 :=
  chunk (as:=[13256734109974, 10986843894038, 2557970575638, 1851448455446, 1814941233430, 507123691798, 10976106475798, 16316898308374, 10164357656854, 3633859883286, 4963152261398, 17038452814102, 3807806058774, 13907421655318, 17367017812246, 7314646855958, 2536495739158, 10711965987094, 7780650807574, 12571686826262, 8686888907030, 10677606248726, 7952449499414, 11094218076438, 10988991377686, 13804342440214, 7986809237782, 4668947001622, 7381218849046, 9784253051158, 15992628277526, 13087082901782]) (by decide +kernel)
private theorem s14_25_2 : Checked 44 32 13087082901782 16385617785110 :=
  chunk (as:=[7759175971094, 1091239244054, 14652598481174, 7349006594326, 16108592394518, 12601751597334, 16473664614678, 15217386680598, 268753006870, 4733371511062, 17057780166934, 15938941186326, 11504387453206, 4011817005334, 3073366651158, 4016111972630, 14631123644694, 7413431103766, 15477232202006, 477058920726, 9786400534806, 2981024854294, 15649030893846, 14392752959766, 5491433238806, 1709714534678, 4688274354454, 1370412118294, 12878776987926, 17480834445590, 17092139905302, 16385617785110]) (by decide +kernel)
private theorem s14_25_3 : Checked 44 32 16385617785110 8689036390678 :=
  chunk (as:=[62594576662, 6588797382934, 6956017086742, 6249494966550, 15009080766742, 4905170202902, 15374152986902, 11918851797270, 14562404167958, 16827999416598, 9361198772502, 3844313280790, 8205852569878, 9509375144214, 4172878278934, 2916600344854, 15730635272470, 6313919475990, 12178697318678, 16969733337366, 13084935418134, 15075652759830, 12350496010518, 6696171565334, 15387037888790, 610202906902, 3588762726678, 270900490518, 11779265360150, 5386206540054, 2798488744214, 8689036390678]) (by decide +kernel)
private theorem c14_25 : Dies 25 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=15) (n:=128) (by decide +kernel) (close (by decide) (by decide +kernel) (link (link s14_25_0 s14_25_1) (link s14_25_2 s14_25_3)))
private theorem s14_26_0 : Checked 44 32 9133565505814 16830146900246 :=
  chunk (as:=[17309035753750, 1183581040918, 1576570548502, 10885912162582, 8478582993174, 10151472754966, 8895194820886, 17586061144342, 2809226162454, 1389739471126, 11266016768278, 9580242104598, 16381322817814, 13793605021974, 6490013135126, 5560152715542, 12086355521814, 16851621736726, 9548029849878, 5113476116758, 1606635319574, 14274641359126, 17416409936150, 11263869284630, 15728487788822, 14858756911382, 13739917930774, 13703410708758, 6210840260886, 14068482928918, 10613181739286, 16830146900246]) (by decide +kernel)
private theorem s14_26_1 : Checked 44 32 16830146900246 4735518994710 :=
  chunk (as:=[816361337110, 8880162435350, 11472175198486, 7587377279254, 13976141132054, 9051961127190, 16591776215318, 12088503005462, 17102877323542, 11285344121110, 16763574907158, 15077800243478, 10883764678934, 14893116649750, 992454996246, 11057710854422, 8787820638486, 4756993831190, 4050471710998, 8412011000086, 7104193458454, 17573176242454, 9719828541718, 7965334401302, 5832883138838, 2764129005846, 10441383047446, 1608782803222, 16106444910870, 6371901534486, 9513670111510, 4735518994710]) (by decide +kernel)
private theorem s14_26_2 : Checked 44 32 4735518994710 3636007366934 :=
  chunk (as:=[4114896220438, 14377720574230, 5974617059606, 6487865651478, 4080536482070, 5753426243862, 4497148309782, 13188014633238, 16003365695766, 5787785982230, 15664063279382, 5182195593494, 3187183284502, 599465488662, 10888059646230, 9958199226646, 7688309010710, 12453575225622, 13946076360982, 715429605654, 14800774852886, 1080501825814, 4222270402838, 6865822773526, 11330441277718, 1664617378070, 545778397462, 509271175446, 10608886771990, 874343395606, 6215135228182, 3636007366934]) (by decide +kernel)
private theorem s14_26_3 : Checked 44 32 3636007366934 9133565505814 :=
  chunk (as:=[5214407848214, 4482115924246, 15870221709590, 3189330768150, 782001598742, 13450007638294, 12193729704214, 7690456494358, 12704830812438, 15683390632214, 12365528396054, 1883660710166, 6485718167830, 10495070138646, 5390501507350, 6659664343318, 13185867149590, 358947320086, 8448518222102, 12810057511190, 2706146947350, 13175129731350, 14117875052822, 3567287890198, 10230929649942, 15958268539158, 6043336536342, 6006829314326, 11708398399766, 10769948045590, 13911716622614, 9133565505814]) (by decide +kernel)
private theorem c14_26 : Dies 26 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=14) (n:=128) (by decide +kernel) (close (by decide) (by decide +kernel) (link (link s14_26_0 s14_26_1) (link s14_26_2 s14_26_3)))
private theorem s14_27_0 : Checked 34 1 1391292694 1391292694 :=
  chunk (as:=[1391292694]) (by decide +kernel)
private theorem c14_27 : Dies 27 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_27_0)
private theorem s14_28_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c14_28 : Dies 28 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_28_0)
private theorem s14_29_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c14_29 : Dies 29 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_29_0)
private theorem s14_30_0 : Checked 38 1 9981227286 9981227286 :=
  chunk (as:=[9981227286]) (by decide +kernel)
private theorem c14_30 : Dies 30 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_30_0)
private theorem s14_31_0 : Checked 52 32 2497756802150678 597800709353750 :=
  chunk (as:=[922568956408086, 4225914203107606, 1260943659856150, 797911825608982, 4240895049036054, 1079111924412694, 1623782497022230, 2238272057995542, 2501467653894422, 3034043598598422, 1353302636589334, 1444424662741270, 911573840130326, 2156633319633174, 906900915712278, 3922723871748374, 517948677386518, 689884808179990, 1665563938877718, 4333941220536598, 1338184351707414, 3207766435787030, 691396636668182, 1833651778973974, 4243094072291606, 3509032621797654, 456101148324118, 1180541872075030, 49556723953942, 1259431831367958, 2085577380688150, 597800709353750]) (by decide +kernel)
private theorem s14_31_1 : Checked 52 32 597800709353750 2216281825440022 :=
  chunk (as:=[3244737514270998, 4155545458929942, 486887473901846, 3260817871827222, 511351607619862, 1712430622011670, 4227426031595798, 2730853267239190, 1445936491229462, 3526624807842070, 719983938990358, 1655530895274262, 2811529932927254, 2649214528876822, 4073494403707158, 2163505267306774, 3825279653736726, 197303598936342, 4269207473451286, 2996935081160982, 1971503049306390, 41172947792150, 3013565194531094, 4015082848481558, 4031987839758614, 201701645447446, 3763432124674326, 4206397871714582, 1245825374974230, 2877912947454230, 2296683613221142, 2216281825440022]) (by decide +kernel)
private theorem s14_31_2 : Checked 52 32 2216281825440022 316325732643094 :=
  chunk (as:=[1204043933118742, 3944439226396950, 3794218450252054, 2205286709162262, 2833520165482774, 1923536854544662, 4157057287418134, 1393847127863574, 1657042723762454, 3878468528730390, 3886577426985238, 37049779187990, 1193048816840982, 2438108296343830, 2877225752686870, 4204198848459030, 236473700675862, 3223159598575894, 4198838729273622, 4052466243825942, 3308509188682006, 1237441598812438, 4350571333906710, 426276895420694, 2835719188738326, 3790507598508310, 174626171613462, 1462016848785686, 893981654085910, 2103856761499926, 2367052357398806, 316325732643094]) (by decide +kernel)
private theorem s14_31_3 : Checked 52 32 316325732643094 1371856895308054 :=
  chunk (as:=[1274412677296406, 3311120528797974, 1331312404033814, 1853442988273942, 1918726491173142, 1430955645301014, 5301380935958, 4138228150792470, 38561607676182, 993350017446166, 3816208682807574, 3625855732248854, 1967105002795286, 2930689505587478, 3792019426996502, 3007930197438742, 2980854723604758, 478778575646998, 3987732496740630, 2152510151029014, 564128165753110, 322647924502806, 3295040171241750, 2044758011506966, 2624612956205334, 2734976435843350, 1230157334278422, 2236073034739990, 2653200258527510, 2596437970743574, 4267008450195734, 1371856895308054]) (by decide +kernel)
private theorem s14_31_4 : Checked 52 32 1371856895308054 3975500429881622 :=
  chunk (as:=[4300268676935958, 848214482579734, 135043753013526, 1923811732451606, 3114995142193430, 4456811644940566, 497882590179606, 1112372151152918, 3627367560737046, 4159943505441046, 227402729746710, 318524755898646, 2037473746972950, 3282533226475798, 4284600636240150, 2796823964905750, 1643848584229142, 4067584528707862, 539664032035094, 956241500008726, 212284444864790, 2081866528944406, 4069096357196054, 2959551685816598, 3117194165448982, 2383132714955030, 1582001055166742, 54641965232406, 3427256444481814, 133531924525334, 959677473845526, 3975500429881622]) (by decide +kernel)
private theorem s14_31_5 : Checked 52 32 3975500429881622 1090381918597398 :=
  chunk (as:=[4370637421113622, 3029645552087318, 3864587194429718, 2134917964984598, 1637251514462486, 2838330528854294, 849726311067926, 1604953360396566, 2571836398072086, 148925087314198, 1845883845832982, 2781430802116886, 3937429839769878, 1523314622034198, 2947594496864534, 3289405174149398, 447579933208854, 1323203505778966, 3143307566608662, 4122834988003606, 845603142463766, 1167072854634774, 1887665287688470, 637383127953686, 2906087932915990, 1327601552290070, 385732404146454, 3080497964871958, 119925468131606, 1752013040611606, 3422583520063766, 1090381918597398]) (by decide +kernel)
private theorem s14_31_6 : Checked 52 32 1090381918597398 1442225639485718 :=
  chunk (as:=[78144026276118, 566739505869078, 416518729724182, 3331186616004886, 1707620258640150, 797636947702038, 3031157380575510, 2519747034706198, 2782942630605078, 2752568621887766, 508877706457366, 1162949686030614, 67148909998358, 3564008203186454, 1751325845844246, 826499127931158, 3614173421203734, 4349059505418518, 821139008745750, 2926566336983318, 2182609281839382, 2363341505655062, 3224671427064086, 3803976615948566, 3961619095580950, 412807877980438, 3552325892141334, 2587916755628310, 4271681374613782, 977956854657302, 3492952264241430, 1442225639485718]) (by decide +kernel)
private theorem s14_31_7 : Checked 52 32 1442225639485718 2497756802150678 :=
  chunk (as:=[148512770453782, 4437020435640598, 205412497191190, 727543081431318, 792826584330518, 2556855552143638, 1131201287778582, 760528430264598, 1164461514518806, 4371049737974038, 2690308775964950, 2499955825406230, 3093004909637910, 1804789598744854, 2666119520153878, 1882030290596118, 1854954816762134, 3856478296174870, 2861832589898006, 1026610244186390, 3941827886280982, 3700347645030678, 4420940078084374, 918858104664342, 3750512863047958, 3860876342685974, 2356057241121046, 1110173127897366, 1527300351684886, 1470538063900950, 889308729667862, 2497756802150678]) (by decide +kernel)
private theorem c14_31 : Dies 31 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=17) (n:=256) (by decide +kernel) (close (by decide) (by decide +kernel) (link (link (link s14_31_0 s14_31_1) (link s14_31_2 s14_31_3)) (link (link s14_31_4 s14_31_5) (link s14_31_6 s14_31_7))))
private theorem s14_32_0 : Checked 44 16 9974305354006 9974305354006 :=
  chunk (as:=[14784668725526, 14097473958166, 12860523376918, 12173328609558, 16983691981078, 7500404191510, 10661500121366, 5576258842902, 1590529192214, 903334424854, 8462476865814, 16571375120662, 12585645469974, 3102357680406, 15059546632470, 9974305354006]) (by decide +kernel)
private theorem c14_32 : Dies 32 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=8) (n:=16) (by decide +kernel) (close (by decide) (by decide +kernel) s14_32_0)
private theorem s14_33_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c14_33 : Dies 33 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=5) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_33_0)
private theorem s14_34_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c14_34 : Dies 34 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_34_0)
private theorem s14_35_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c14_35 : Dies 35 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_35_0)
private theorem s14_36_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c14_36 : Dies 36 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_36_0)
private theorem s14_37_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c14_37 : Dies 37 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=6) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_37_0)
private theorem s14_38_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c14_38 : Dies 38 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_38_0)
private theorem s14_39_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c14_39 : Dies 39 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_39_0)
private theorem s14_40_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c14_40 : Dies 40 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_40_0)
private theorem s14_41_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c14_41 : Dies 41 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_41_0)
private theorem s14_42_0 : Checked 53 4 835226501476630 835226501476630 :=
  chunk (as:=[2524076361740566, 1961126408319254, 3649976268583190, 835226501476630]) (by decide +kernel)
private theorem c14_42 : Dies 42 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=7) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_42_0)
private theorem s14_43_0 : Checked 58 4 166061037830631702 166061037830631702 :=
  chunk (as:=[202089834849595670, 238118631868559638, 274147428887523606, 166061037830631702]) (by decide +kernel)
private theorem c14_43 : Dies 43 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=11) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_43_0)
private theorem s14_44_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c14_44 : Dies 44 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_44_0)
private theorem s14_45_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c14_45 : Dies 45 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_45_0)
private theorem s14_46_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c14_46 : Dies 46 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_46_0)
private theorem s14_47_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c14_47 : Dies 47 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_47_0)
private theorem s14_48_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c14_48 : Dies 48 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_48_0)
private theorem s14_49_0 : Checked 59 4 57974646773739798 57974646773739798 :=
  chunk (as:=[382233819944415510, 418262616963379478, 21945849754775830, 57974646773739798]) (by decide +kernel)
private theorem c14_49 : Dies 49 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=6) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_49_0)
private theorem s14_50_0 : Checked 58 4 166061037830631702 166061037830631702 :=
  chunk (as:=[202089834849595670, 238118631868559638, 274147428887523606, 166061037830631702]) (by decide +kernel)
private theorem c14_50 : Dies 50 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_50_0)
private theorem s14_51_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c14_51 : Dies 51 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_51_0)
private theorem s14_52_0 : Checked 57 1 3931451245293846 3931451245293846 :=
  chunk (as:=[3931451245293846]) (by decide +kernel)
private theorem c14_52 : Dies 52 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_52_0)
private theorem s14_53_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c14_53 : Dies 53 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=5) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_53_0)
private theorem s14_54_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c14_54 : Dies 54 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_54_0)
private theorem s14_55_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c14_55 : Dies 55 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_55_0)
private theorem s14_56_0 : Checked 64 4 10452282586744844566 10452282586744844566 :=
  chunk (as:=[12758125595958538518, 15063968605172232470, 17369811614385926422, 10452282586744844566]) (by decide +kernel)
private theorem c14_56 : Dies 56 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_56_0)
private theorem s14_57_0 : Checked 63 1 75989045283221782 75989045283221782 :=
  chunk (as:=[75989045283221782]) (by decide +kernel)
private theorem c14_57 : Dies 57 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_57_0)
private theorem s14_58_0 : Checked 63 1 75989045283221782 75989045283221782 :=
  chunk (as:=[75989045283221782]) (by decide +kernel)
private theorem c14_58 : Dies 58 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_58_0)
private theorem s14_59_0 : Checked 66 1 4687675063710609686 4687675063710609686 :=
  chunk (as:=[4687675063710609686]) (by decide +kernel)
private theorem c14_59 : Dies 59 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_59_0)
private theorem s14_60_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c14_60 : Dies 60 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_60_0)
private theorem s14_61_0 : Checked 71 4 1369746736518217429270 1369746736518217429270 :=
  chunk (as:=[927024878749188190486, 1664894641697570255126, 631876973569835364630, 1369746736518217429270]) (by decide +kernel)
private theorem c14_61 : Dies 61 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=6) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_61_0)
private theorem s14_62_0 : Checked 70 4 336729068390482538774 336729068390482538774 :=
  chunk (as:=[1074598831338864603414, 41581163211129712918, 779450926159511777558, 336729068390482538774]) (by decide +kernel)
private theorem c14_62 : Dies 62 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_62_0)
private theorem s14_63_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c14_63 : Dies 63 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=3) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_63_0)
private theorem s14_64_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c14_64 : Dies 64 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=6) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_64_0)
private theorem s14_65_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c14_65 : Dies 65 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_65_0)
private theorem s14_66_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c14_66 : Dies 66 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_66_0)
private theorem s14_67_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c14_67 : Dies 67 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_67_0)
private theorem s14_68_0 : Checked 76 4 37304004192104423977238 37304004192104423977238 :=
  chunk (as:=[8969805294886552695062, 56193470123583004832022, 65638203089322295259414, 37304004192104423977238]) (by decide +kernel)
private theorem c14_68 : Dies 68 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=4) (by decide +kernel) (close (by decide) (by decide +kernel) s14_68_0)
private theorem s14_69_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c14_69 : Dies 69 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_69_0)
private theorem s14_70_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c14_70 : Dies 70 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_70_0)
private theorem s14_71_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c14_71 : Dies 71 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_71_0)
private theorem s14_72_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c14_72 : Dies 72 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_72_0)
private theorem s14_73_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c14_73 : Dies 73 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_73_0)
private theorem s14_74_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c14_74 : Dies 74 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_74_0)
private theorem s14_75_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c14_75 : Dies 75 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_75_0)
private theorem s14_76_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c14_76 : Dies 76 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_76_0)
private theorem s14_77_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c14_77 : Dies 77 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_77_0)
private theorem s14_78_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c14_78 : Dies 78 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_78_0)
private theorem s14_79_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c14_79 : Dies 79 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_79_0)
private theorem s14_80_0 : Checked 88 1 279832795747735713690251542 279832795747735713690251542 :=
  chunk (as:=[279832795747735713690251542]) (by decide +kernel)
private theorem c14_80 : Dies 80 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=4) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_80_0)
private theorem s14_81_0 : Checked 87 1 47719038381726912146665750 47719038381726912146665750 :=
  chunk (as:=[47719038381726912146665750]) (by decide +kernel)
private theorem c14_81 : Dies 81 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_81_0)
private theorem s14_82_0 : Checked 87 1 47719038381726912146665750 47719038381726912146665750 :=
  chunk (as:=[47719038381726912146665750]) (by decide +kernel)
private theorem c14_82 : Dies 82 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=1) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_82_0)
private theorem s14_83_0 : Checked 89 1 125090290837063179327861014 125090290837063179327861014 :=
  chunk (as:=[125090290837063179327861014]) (by decide +kernel)
private theorem c14_83 : Dies 83 (EndpointBand.band[14]! >>> 1865) :=
  dies (d:=2) (n:=1) (by decide +kernel) (close (by decide) (by decide +kernel) s14_83_0)
theorem covered {r b : Nat} (lo : r<84) (tip : b∈deepTips) : Dies r b := by
  simp only [deepTips,List.mem_cons,List.not_mem_nil,or_false] at tip
  rcases tip with rfl|rfl
  · rcases r with _|r
    · exact c6_0
    rcases r with _|r
    · exact c6_1
    rcases r with _|r
    · exact c6_2
    rcases r with _|r
    · exact c6_3
    rcases r with _|r
    · exact c6_4
    rcases r with _|r
    · exact c6_5
    rcases r with _|r
    · exact c6_6
    rcases r with _|r
    · exact c6_7
    rcases r with _|r
    · exact c6_8
    rcases r with _|r
    · exact c6_9
    rcases r with _|r
    · exact c6_10
    rcases r with _|r
    · exact c6_11
    rcases r with _|r
    · exact c6_12
    rcases r with _|r
    · exact c6_13
    rcases r with _|r
    · exact c6_14
    rcases r with _|r
    · exact c6_15
    rcases r with _|r
    · exact c6_16
    rcases r with _|r
    · exact c6_17
    rcases r with _|r
    · exact c6_18
    rcases r with _|r
    · exact c6_19
    rcases r with _|r
    · exact c6_20
    rcases r with _|r
    · exact c6_21
    rcases r with _|r
    · exact c6_22
    rcases r with _|r
    · exact c6_23
    rcases r with _|r
    · exact c6_24
    rcases r with _|r
    · exact c6_25
    rcases r with _|r
    · exact c6_26
    rcases r with _|r
    · exact c6_27
    rcases r with _|r
    · exact c6_28
    rcases r with _|r
    · exact c6_29
    rcases r with _|r
    · exact c6_30
    rcases r with _|r
    · exact c6_31
    rcases r with _|r
    · exact c6_32
    rcases r with _|r
    · exact c6_33
    rcases r with _|r
    · exact c6_34
    rcases r with _|r
    · exact c6_35
    rcases r with _|r
    · exact c6_36
    rcases r with _|r
    · exact c6_37
    rcases r with _|r
    · exact c6_38
    rcases r with _|r
    · exact c6_39
    rcases r with _|r
    · exact c6_40
    rcases r with _|r
    · exact c6_41
    rcases r with _|r
    · exact c6_42
    rcases r with _|r
    · exact c6_43
    rcases r with _|r
    · exact c6_44
    rcases r with _|r
    · exact c6_45
    rcases r with _|r
    · exact c6_46
    rcases r with _|r
    · exact c6_47
    rcases r with _|r
    · exact c6_48
    rcases r with _|r
    · exact c6_49
    rcases r with _|r
    · exact c6_50
    rcases r with _|r
    · exact c6_51
    rcases r with _|r
    · exact c6_52
    rcases r with _|r
    · exact c6_53
    rcases r with _|r
    · exact c6_54
    rcases r with _|r
    · exact c6_55
    rcases r with _|r
    · exact c6_56
    rcases r with _|r
    · exact c6_57
    rcases r with _|r
    · exact c6_58
    rcases r with _|r
    · exact c6_59
    rcases r with _|r
    · exact c6_60
    rcases r with _|r
    · exact c6_61
    rcases r with _|r
    · exact c6_62
    rcases r with _|r
    · exact c6_63
    rcases r with _|r
    · exact c6_64
    rcases r with _|r
    · exact c6_65
    rcases r with _|r
    · exact c6_66
    rcases r with _|r
    · exact c6_67
    rcases r with _|r
    · exact c6_68
    rcases r with _|r
    · exact c6_69
    rcases r with _|r
    · exact c6_70
    rcases r with _|r
    · exact c6_71
    rcases r with _|r
    · exact c6_72
    rcases r with _|r
    · exact c6_73
    rcases r with _|r
    · exact c6_74
    rcases r with _|r
    · exact c6_75
    rcases r with _|r
    · exact c6_76
    rcases r with _|r
    · exact c6_77
    rcases r with _|r
    · exact c6_78
    rcases r with _|r
    · exact c6_79
    rcases r with _|r
    · exact c6_80
    rcases r with _|r
    · exact c6_81
    rcases r with _|r
    · exact c6_82
    rcases r with _|r
    · exact c6_83
    omega
  · rcases r with _|r
    · exact c14_0
    rcases r with _|r
    · exact c14_1
    rcases r with _|r
    · exact c14_2
    rcases r with _|r
    · exact c14_3
    rcases r with _|r
    · exact c14_4
    rcases r with _|r
    · exact c14_5
    rcases r with _|r
    · exact c14_6
    rcases r with _|r
    · exact c14_7
    rcases r with _|r
    · exact c14_8
    rcases r with _|r
    · exact c14_9
    rcases r with _|r
    · exact c14_10
    rcases r with _|r
    · exact c14_11
    rcases r with _|r
    · exact c14_12
    rcases r with _|r
    · exact c14_13
    rcases r with _|r
    · exact c14_14
    rcases r with _|r
    · exact c14_15
    rcases r with _|r
    · exact c14_16
    rcases r with _|r
    · exact c14_17
    rcases r with _|r
    · exact c14_18
    rcases r with _|r
    · exact c14_19
    rcases r with _|r
    · exact c14_20
    rcases r with _|r
    · exact c14_21
    rcases r with _|r
    · exact c14_22
    rcases r with _|r
    · exact c14_23
    rcases r with _|r
    · exact c14_24
    rcases r with _|r
    · exact c14_25
    rcases r with _|r
    · exact c14_26
    rcases r with _|r
    · exact c14_27
    rcases r with _|r
    · exact c14_28
    rcases r with _|r
    · exact c14_29
    rcases r with _|r
    · exact c14_30
    rcases r with _|r
    · exact c14_31
    rcases r with _|r
    · exact c14_32
    rcases r with _|r
    · exact c14_33
    rcases r with _|r
    · exact c14_34
    rcases r with _|r
    · exact c14_35
    rcases r with _|r
    · exact c14_36
    rcases r with _|r
    · exact c14_37
    rcases r with _|r
    · exact c14_38
    rcases r with _|r
    · exact c14_39
    rcases r with _|r
    · exact c14_40
    rcases r with _|r
    · exact c14_41
    rcases r with _|r
    · exact c14_42
    rcases r with _|r
    · exact c14_43
    rcases r with _|r
    · exact c14_44
    rcases r with _|r
    · exact c14_45
    rcases r with _|r
    · exact c14_46
    rcases r with _|r
    · exact c14_47
    rcases r with _|r
    · exact c14_48
    rcases r with _|r
    · exact c14_49
    rcases r with _|r
    · exact c14_50
    rcases r with _|r
    · exact c14_51
    rcases r with _|r
    · exact c14_52
    rcases r with _|r
    · exact c14_53
    rcases r with _|r
    · exact c14_54
    rcases r with _|r
    · exact c14_55
    rcases r with _|r
    · exact c14_56
    rcases r with _|r
    · exact c14_57
    rcases r with _|r
    · exact c14_58
    rcases r with _|r
    · exact c14_59
    rcases r with _|r
    · exact c14_60
    rcases r with _|r
    · exact c14_61
    rcases r with _|r
    · exact c14_62
    rcases r with _|r
    · exact c14_63
    rcases r with _|r
    · exact c14_64
    rcases r with _|r
    · exact c14_65
    rcases r with _|r
    · exact c14_66
    rcases r with _|r
    · exact c14_67
    rcases r with _|r
    · exact c14_68
    rcases r with _|r
    · exact c14_69
    rcases r with _|r
    · exact c14_70
    rcases r with _|r
    · exact c14_71
    rcases r with _|r
    · exact c14_72
    rcases r with _|r
    · exact c14_73
    rcases r with _|r
    · exact c14_74
    rcases r with _|r
    · exact c14_75
    rcases r with _|r
    · exact c14_76
    rcases r with _|r
    · exact c14_77
    rcases r with _|r
    · exact c14_78
    rcases r with _|r
    · exact c14_79
    rcases r with _|r
    · exact c14_80
    rcases r with _|r
    · exact c14_81
    rcases r with _|r
    · exact c14_82
    rcases r with _|r
    · exact c14_83
    omega
#print axioms covered
end FirstTen
