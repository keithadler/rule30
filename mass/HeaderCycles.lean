import WaveCycle
import MarkerBand
open Ruliology.CellularAutomata Endpoint
open WaveReturn
namespace CountLift.Header.Cert
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private theorem s0_0_0 : Checked 5 4 25 25 :=
  chunk (as:=[7, 21, 27, 25]) (by decide +kernel)
private theorem c0_0 : Stop 0 (MarkerBand.band[0]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_0_0)
private theorem s0_1_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c0_1 : Stop 1 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_1_0)
private theorem s0_2_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c0_2 : Stop 2 (MarkerBand.band[0]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_2_0)
private theorem s0_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c0_3 : Stop 3 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_3_0)
private theorem s0_4_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c0_4 : Stop 4 (MarkerBand.band[0]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_4_0)
private theorem s0_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c0_5 : Stop 5 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_5_0)
private theorem s0_6_0 : Checked 10 4 598 598 :=
  chunk (as:=[214, 854, 470, 598]) (by decide +kernel)
private theorem c0_6 : Stop 6 (MarkerBand.band[0]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_6_0)
private theorem s0_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c0_7 : Stop 7 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_7_0)
private theorem s0_8_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c0_8 : Stop 8 (MarkerBand.band[0]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_8_0)
private theorem s0_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c0_9 : Stop 9 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_9_0)
private theorem s0_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c0_10 : Stop 10 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_10_0)
private theorem s0_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c0_11 : Stop 11 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_11_0)
private theorem s0_12_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c0_12 : Stop 12 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_12_0)
private theorem s0_13_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c0_13 : Stop 13 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_13_0)
private theorem s0_14_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c0_14 : Stop 14 (MarkerBand.band[0]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_14_0)
private theorem s0_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c0_15 : Stop 15 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_15_0)
private theorem s0_16_0 : Checked 22 4 3764502 3764502 :=
  chunk (as:=[1143062, 618774, 2191638, 3764502]) (by decide +kernel)
private theorem c0_16 : Stop 16 (MarkerBand.band[0]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_16_0)
private theorem s0_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c0_17 : Stop 17 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_17_0)
private theorem s0_18_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c0_18 : Stop 18 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_18_0)
private theorem s0_19_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c0_19 : Stop 19 (MarkerBand.band[0]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_19_0)
private theorem s0_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c0_20 : Stop 20 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_20_0)
private theorem s0_21_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c0_21 : Stop 21 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_21_0)
private theorem s0_22_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c0_22 : Stop 22 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_22_0)
private theorem s0_23_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c0_23 : Stop 23 (MarkerBand.band[0]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_23_0)
private theorem s0_24_0 : Checked 32 16 4193087766 4193087766 :=
  chunk (as:=[4226642198, 3589107990, 2548920598, 1508733206, 2616029462, 904753430, 4159533334, 3119345942, 3152900374, 2515366166, 3622662422, 2582475030, 1542287638, 4125978902, 938307862, 4193087766]) (by decide +kernel)
private theorem c0_24 : Stop 24 (MarkerBand.band[0]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s0_24_0)
private theorem s0_25_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c0_25 : Stop 25 (MarkerBand.band[0]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_25_0)
private theorem s0_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c0_26 : Stop 26 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_26_0)
private theorem s0_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c0_27 : Stop 27 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_27_0)
private theorem s0_28_0 : Checked 35 4 32529805590 32529805590 :=
  chunk (as:=[13202452758, 11054969110, 8907485462, 32529805590]) (by decide +kernel)
private theorem c0_28 : Stop 28 (MarkerBand.band[0]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_28_0)
private theorem s0_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c0_29 : Stop 29 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_29_0)
private theorem s0_30_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c0_30 : Stop 30 (MarkerBand.band[0]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_30_0)
private theorem s0_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c0_31 : Stop 31 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_31_0)
private theorem s0_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c0_32 : Stop 32 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_32_0)
private theorem s0_33_0 : Checked 40 4 1040773378326 1040773378326 :=
  chunk (as:=[353578610966, 216139657494, 628456517910, 1040773378326]) (by decide +kernel)
private theorem c0_33 : Stop 33 (MarkerBand.band[0]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_33_0)
private theorem s0_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c0_34 : Stop 34 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_34_0)
private theorem s0_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c0_35 : Stop 35 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_35_0)
private theorem s0_36_0 : Checked 40 4 628456517910 628456517910 :=
  chunk (as:=[1040773378326, 353578610966, 216139657494, 628456517910]) (by decide +kernel)
private theorem c0_36 : Stop 36 (MarkerBand.band[0]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_36_0)
private theorem s0_37_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c0_37 : Stop 37 (MarkerBand.band[0]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_37_0)
private theorem s0_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c0_38 : Stop 38 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_38_0)
private theorem s0_39_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c0_39 : Stop 39 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_39_0)
private theorem s0_40_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c0_40 : Stop 40 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_40_0)
private theorem s0_41_0 : Checked 46 4 56772269011222 56772269011222 :=
  chunk (as:=[65568362033430, 39180082966806, 47976175989014, 56772269011222]) (by decide +kernel)
private theorem c0_41 : Stop 41 (MarkerBand.band[0]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_41_0)
private theorem s0_42_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c0_42 : Stop 42 (MarkerBand.band[0]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_42_0)
private theorem s0_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c0_43 : Stop 43 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_43_0)
private theorem s0_44_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c0_44 : Stop 44 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_44_0)
private theorem s0_45_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c0_45 : Stop 45 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_45_0)
private theorem s0_46_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c0_46 : Stop 46 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_46_0)
private theorem s0_47_0 : Checked 58 32 251347955773960470 251347955773960470 :=
  chunk (as:=[167468412714184982, 115114067046002966, 24479124545171734, 98225568443363606, 284562003025817878, 88092469281779990, 105543917837840662, 17160775150694678, 185482811223666966, 61070871517557014, 258666305168437526, 260355155028701462, 122432416440480022, 214193258848153878, 15471925290430742, 179290361736032534, 239526006752112918, 43056473008075030, 96536718583099670, 26167974405435670, 68389220912034070, 160150063319707926, 33486323799912726, 233333557264478486, 113425217185739030, 277243653631340822, 186608711130509590, 188297560990773526, 194490010478407958, 142135664810225942, 231644707404214550, 251347955773960470]) (by decide +kernel)
private theorem c0_47 : Stop 47 (MarkerBand.band[0]!) :=
  stop (d:=11) (n:=32) (by decide) (close (by decide) (by decide +kernel) s0_47_0)
private theorem s0_48_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c0_48 : Stop 48 (MarkerBand.band[0]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_48_0)
private theorem s0_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c0_49 : Stop 49 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_49_0)
private theorem s0_50_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c0_50 : Stop 50 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_50_0)
private theorem s0_51_0 : Checked 58 4 274147428887523606 274147428887523606 :=
  chunk (as:=[166061037830631702, 202089834849595670, 238118631868559638, 274147428887523606]) (by decide +kernel)
private theorem c0_51 : Stop 51 (MarkerBand.band[0]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_51_0)
private theorem s0_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c0_52 : Stop 52 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_52_0)
private theorem s0_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c0_53 : Stop 53 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_53_0)
private theorem s0_54_0 : Checked 58 4 166061037830631702 166061037830631702 :=
  chunk (as:=[202089834849595670, 238118631868559638, 274147428887523606, 166061037830631702]) (by decide +kernel)
private theorem c0_54 : Stop 54 (MarkerBand.band[0]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_54_0)
private theorem s0_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c0_55 : Stop 55 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_55_0)
private theorem s0_56_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c0_56 : Stop 56 (MarkerBand.band[0]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_56_0)
private theorem s0_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c0_57 : Stop 57 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_57_0)
private theorem s0_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c0_58 : Stop 58 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_58_0)
private theorem s0_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c0_59 : Stop 59 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_59_0)
private theorem s0_60_0 : Checked 64 4 10452282586744844566 10452282586744844566 :=
  chunk (as:=[12758125595958538518, 15063968605172232470, 17369811614385926422, 10452282586744844566]) (by decide +kernel)
private theorem c0_60 : Stop 60 (MarkerBand.band[0]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_60_0)
private theorem s0_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c0_61 : Stop 61 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_61_0)
private theorem s0_62_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c0_62 : Stop 62 (MarkerBand.band[0]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_62_0)
private theorem s0_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c0_63 : Stop 63 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_63_0)
private theorem s0_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c0_64 : Stop 64 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_64_0)
private theorem s0_65_0 : Checked 74 16 9191166223771067314454 9191166223771067314454 :=
  chunk (as:=[17012585711023917199638, 6534835077156891881750, 7272704840105273946390, 2107616499466599493910, 14651402469589094592790, 13618384801461359702294, 189155115800806125846, 4468799740901422100758, 12290219228154271985942, 1812468594287246668054, 2550338357235628732694, 16274715948075535134998, 484303020980158951702, 8896018318591714488598, 14356254564409741766934, 9191166223771067314454]) (by decide +kernel)
private theorem c0_65 : Stop 65 (MarkerBand.band[0]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s0_65_0)
private theorem s0_66_0 : Checked 76 4 56193470123583004832022 56193470123583004832022 :=
  chunk (as:=[65638203089322295259414, 37304004192104423977238, 8969805294886552695062, 56193470123583004832022]) (by decide +kernel)
private theorem c0_66 : Stop 66 (MarkerBand.band[0]!) :=
  stop (d:=10) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_66_0)
private theorem s0_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c0_67 : Stop 67 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_67_0)
private theorem s0_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c0_68 : Stop 68 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_68_0)
private theorem s0_69_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c0_69 : Stop 69 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_69_0)
private theorem s0_70_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c0_70 : Stop 70 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_70_0)
private theorem s0_71_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c0_71 : Stop 71 (MarkerBand.band[0]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_71_0)
private theorem s0_72_0 : Checked 77 4 122306600883758037823766 122306600883758037823766 :=
  chunk (as:=[93972401986540166541590, 27859271226365133549846, 150640799780975909105942, 122306600883758037823766]) (by decide +kernel)
private theorem c0_72 : Stop 72 (MarkerBand.band[0]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s0_72_0)
private theorem s0_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c0_73 : Stop 73 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_73_0)
private theorem s0_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c0_74 : Stop 74 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_74_0)
private theorem s0_75_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c0_75 : Stop 75 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_75_0)
private theorem s0_76_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c0_76 : Stop 76 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_76_0)
private theorem s0_77_0 : Checked 86 16 37745400369906221455339798 37745400369906221455339798 :=
  chunk (as:=[4499940330503919150919958, 70386397499501209172406550, 61319453852391490362110230, 66759620040657321648288022, 52856973115089086139166998, 60714990942584175774757142, 51648047295474456964460822, 57088213483740288250638614, 23842753444337985946218774, 51043584385667142377107734, 3291014510889289976213782, 47416806926823254852989206, 33514160001255019343868182, 2686551601081975388860694, 70990860409308523759759638, 37745400369906221455339798]) (by decide +kernel)
private theorem c0_77 : Stop 77 (MarkerBand.band[0]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s0_77_0)
private theorem s0_78_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c0_78 : Stop 78 (MarkerBand.band[0]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_78_0)
private theorem s0_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c0_79 : Stop 79 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_79_0)
private theorem s0_80_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c0_80 : Stop 80 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_80_0)
private theorem s0_81_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c0_81 : Stop 81 (MarkerBand.band[0]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_81_0)
private theorem s0_82_0 : Checked 88 1 279832795747735713690251542 279832795747735713690251542 :=
  chunk (as:=[279832795747735713690251542]) (by decide +kernel)
private theorem c0_82 : Stop 82 (MarkerBand.band[0]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_82_0)
private theorem s0_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c0_83 : Stop 83 (MarkerBand.band[0]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s0_83_0)
private theorem s1_0_0 : Checked 5 4 27 27 :=
  chunk (as:=[25, 7, 21, 27]) (by decide +kernel)
private theorem c1_0 : Stop 0 (MarkerBand.band[1]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s1_0_0)
private theorem s1_1_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c1_1 : Stop 1 (MarkerBand.band[1]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_1_0)
private theorem s1_2_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c1_2 : Stop 2 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_2_0)
private theorem s1_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c1_3 : Stop 3 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_3_0)
private theorem s1_4_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c1_4 : Stop 4 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_4_0)
private theorem s1_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c1_5 : Stop 5 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_5_0)
private theorem s1_6_0 : Checked 14 16 5846 5846 :=
  chunk (as:=[8534, 982, 4182, 7894, 14678, 3030, 2134, 1750, 4438, 13270, 8278, 11990, 10582, 7126, 6230, 5846]) (by decide +kernel)
private theorem c1_6 : Stop 6 (MarkerBand.band[1]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s1_6_0)
private theorem s1_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c1_7 : Stop 7 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_7_0)
private theorem s1_8_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c1_8 : Stop 8 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_8_0)
private theorem s1_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c1_9 : Stop 9 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_9_0)
private theorem s1_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c1_10 : Stop 10 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_10_0)
private theorem s1_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c1_11 : Stop 11 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_11_0)
private theorem s1_12_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c1_12 : Stop 12 (MarkerBand.band[1]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_12_0)
private theorem s1_13_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c1_13 : Stop 13 (MarkerBand.band[1]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_13_0)
private theorem s1_14_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c1_14 : Stop 14 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_14_0)
private theorem s1_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c1_15 : Stop 15 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_15_0)
private theorem s1_16_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c1_16 : Stop 16 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_16_0)
private theorem s1_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c1_17 : Stop 17 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_17_0)
private theorem s1_18_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c1_18 : Stop 18 (MarkerBand.band[1]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_18_0)
private theorem s1_19_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c1_19 : Stop 19 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_19_0)
private theorem s1_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c1_20 : Stop 20 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_20_0)
private theorem s1_21_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c1_21 : Stop 21 (MarkerBand.band[1]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_21_0)
private theorem s1_22_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c1_22 : Stop 22 (MarkerBand.band[1]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_22_0)
private theorem s1_23_0 : Checked 28 4 233664790 233664790 :=
  chunk (as:=[267219222, 32338198, 65892630, 233664790]) (by decide +kernel)
private theorem c1_23 : Stop 23 (MarkerBand.band[1]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s1_23_0)
private theorem s1_24_0 : Checked 32 16 1542287638 1542287638 :=
  chunk (as:=[4125978902, 938307862, 4193087766, 4226642198, 3589107990, 2548920598, 1508733206, 2616029462, 904753430, 4159533334, 3119345942, 3152900374, 2515366166, 3622662422, 2582475030, 1542287638]) (by decide +kernel)
private theorem c1_24 : Stop 24 (MarkerBand.band[1]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s1_24_0)
private theorem s1_25_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c1_25 : Stop 25 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_25_0)
private theorem s1_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c1_26 : Stop 26 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_26_0)
private theorem s1_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c1_27 : Stop 27 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_27_0)
private theorem s1_28_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c1_28 : Stop 28 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_28_0)
private theorem s1_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c1_29 : Stop 29 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_29_0)
private theorem s1_30_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c1_30 : Stop 30 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_30_0)
private theorem s1_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c1_31 : Stop 31 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_31_0)
private theorem s1_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c1_32 : Stop 32 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_32_0)
private theorem s1_33_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c1_33 : Stop 33 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_33_0)
private theorem s1_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c1_34 : Stop 34 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_34_0)
private theorem s1_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c1_35 : Stop 35 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_35_0)
private theorem s1_36_0 : Checked 52 32 1853442988273942 1923811732451606 :=
  chunk (as:=[1918726491173142, 1430955645301014, 5301380935958, 4138228150792470, 38561607676182, 993350017446166, 3816208682807574, 3625855732248854, 1967105002795286, 2930689505587478, 3792019426996502, 3007930197438742, 2980854723604758, 478778575646998, 3987732496740630, 2152510151029014, 564128165753110, 322647924502806, 3295040171241750, 2044758011506966, 2624612956205334, 2734976435843350, 1230157334278422, 2236073034739990, 2653200258527510, 2596437970743574, 4267008450195734, 1371856895308054, 4300268676935958, 848214482579734, 135043753013526, 1923811732451606]) (by decide +kernel)
private theorem s1_36_1 : Checked 52 32 1923811732451606 2134917964984598 :=
  chunk (as:=[3114995142193430, 4456811644940566, 497882590179606, 1112372151152918, 3627367560737046, 4159943505441046, 227402729746710, 318524755898646, 2037473746972950, 3282533226475798, 4284600636240150, 2796823964905750, 1643848584229142, 4067584528707862, 539664032035094, 956241500008726, 212284444864790, 2081866528944406, 4069096357196054, 2959551685816598, 3117194165448982, 2383132714955030, 1582001055166742, 54641965232406, 3427256444481814, 133531924525334, 959677473845526, 3975500429881622, 4370637421113622, 3029645552087318, 3864587194429718, 2134917964984598]) (by decide +kernel)
private theorem s1_36_2 : Checked 52 32 2134917964984598 3331186616004886 :=
  chunk (as:=[1637251514462486, 2838330528854294, 849726311067926, 1604953360396566, 2571836398072086, 148925087314198, 1845883845832982, 2781430802116886, 3937429839769878, 1523314622034198, 2947594496864534, 3289405174149398, 447579933208854, 1323203505778966, 3143307566608662, 4122834988003606, 845603142463766, 1167072854634774, 1887665287688470, 637383127953686, 2906087932915990, 1327601552290070, 385732404146454, 3080497964871958, 119925468131606, 1752013040611606, 3422583520063766, 1090381918597398, 78144026276118, 566739505869078, 416518729724182, 3331186616004886]) (by decide +kernel)
private theorem s1_36_3 : Checked 52 32 3331186616004886 727543081431318 :=
  chunk (as:=[1707620258640150, 797636947702038, 3031157380575510, 2519747034706198, 2782942630605078, 2752568621887766, 508877706457366, 1162949686030614, 67148909998358, 3564008203186454, 1751325845844246, 826499127931158, 3614173421203734, 4349059505418518, 821139008745750, 2926566336983318, 2182609281839382, 2363341505655062, 3224671427064086, 3803976615948566, 3961619095580950, 412807877980438, 3552325892141334, 2587916755628310, 4271681374613782, 977956854657302, 3492952264241430, 1442225639485718, 148512770453782, 4437020435640598, 205412497191190, 727543081431318]) (by decide +kernel)
private theorem s1_36_4 : Checked 52 32 727543081431318 797911825608982 :=
  chunk (as:=[792826584330518, 2556855552143638, 1131201287778582, 760528430264598, 1164461514518806, 4371049737974038, 2690308775964950, 2499955825406230, 3093004909637910, 1804789598744854, 2666119520153878, 1882030290596118, 1854954816762134, 3856478296174870, 2861832589898006, 1026610244186390, 3941827886280982, 3700347645030678, 4420940078084374, 918858104664342, 3750512863047958, 3860876342685974, 2356057241121046, 1110173127897366, 1527300351684886, 1470538063900950, 889308729667862, 2497756802150678, 922568956408086, 4225914203107606, 1260943659856150, 797911825608982]) (by decide +kernel)
private theorem s1_36_5 : Checked 52 32 797911825608982 3260817871827222 :=
  chunk (as:=[4240895049036054, 1079111924412694, 1623782497022230, 2238272057995542, 2501467653894422, 3034043598598422, 1353302636589334, 1444424662741270, 911573840130326, 2156633319633174, 906900915712278, 3922723871748374, 517948677386518, 689884808179990, 1665563938877718, 4333941220536598, 1338184351707414, 3207766435787030, 691396636668182, 1833651778973974, 4243094072291606, 3509032621797654, 456101148324118, 1180541872075030, 49556723953942, 1259431831367958, 2085577380688150, 597800709353750, 3244737514270998, 4155545458929942, 486887473901846, 3260817871827222]) (by decide +kernel)
private theorem s1_36_6 : Checked 52 32 3260817871827222 2205286709162262 :=
  chunk (as:=[511351607619862, 1712430622011670, 4227426031595798, 2730853267239190, 1445936491229462, 3526624807842070, 719983938990358, 1655530895274262, 2811529932927254, 2649214528876822, 4073494403707158, 2163505267306774, 3825279653736726, 197303598936342, 4269207473451286, 2996935081160982, 1971503049306390, 41172947792150, 3013565194531094, 4015082848481558, 4031987839758614, 201701645447446, 3763432124674326, 4206397871714582, 1245825374974230, 2877912947454230, 2296683613221142, 2216281825440022, 1204043933118742, 3944439226396950, 3794218450252054, 2205286709162262]) (by decide +kernel)
private theorem s1_36_7 : Checked 52 32 2205286709162262 1853442988273942 :=
  chunk (as:=[2833520165482774, 1923536854544662, 4157057287418134, 1393847127863574, 1657042723762454, 3878468528730390, 3886577426985238, 37049779187990, 1193048816840982, 2438108296343830, 2877225752686870, 4204198848459030, 236473700675862, 3223159598575894, 4198838729273622, 4052466243825942, 3308509188682006, 1237441598812438, 4350571333906710, 426276895420694, 2835719188738326, 3790507598508310, 174626171613462, 1462016848785686, 893981654085910, 2103856761499926, 2367052357398806, 316325732643094, 1274412677296406, 3311120528797974, 1331312404033814, 1853442988273942]) (by decide +kernel)
private theorem c1_36 : Stop 36 (MarkerBand.band[1]!) :=
  stop (d:=16) (n:=256) (by decide) (close (by decide) (by decide +kernel) (link (link (link s1_36_0 s1_36_1) (link s1_36_2 s1_36_3)) (link (link s1_36_4 s1_36_5) (link s1_36_6 s1_36_7))))
private theorem s1_37_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c1_37 : Stop 37 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_37_0)
private theorem s1_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c1_38 : Stop 38 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_38_0)
private theorem s1_39_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c1_39 : Stop 39 (MarkerBand.band[1]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_39_0)
private theorem s1_40_0 : Checked 52 32 2634027524518166 2634027524518166 :=
  chunk (as:=[144733199233302, 3179385291895062, 1710437757186326, 2211815059452182, 2255795524563222, 1912747896697110, 1006750315409686, 2915502501228822, 989158129365270, 83160548077846, 2554862687318294, 4182139896426774, 285470687588630, 3320122780250390, 1851175245541654, 3759927431360790, 1270633106075926, 4305285198737686, 2836337664028950, 1085915152609558, 1129895617720598, 786847989854486, 4384450035937558, 1789602594386198, 4366857849893142, 1209060454920470, 1428962780475670, 804440175898902, 1411370594431254, 4446022687093014, 2977075152384278, 2634027524518166]) (by decide +kernel)
private theorem c1_40 : Stop 40 (MarkerBand.band[1]!) :=
  stop (d:=12) (n:=32) (by decide) (close (by decide) (by decide +kernel) s1_40_0)
private theorem s1_41_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c1_41 : Stop 41 (MarkerBand.band[1]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_41_0)
private theorem s1_42_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c1_42 : Stop 42 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_42_0)
private theorem s1_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c1_43 : Stop 43 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_43_0)
private theorem s1_44_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c1_44 : Stop 44 (MarkerBand.band[1]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_44_0)
private theorem s1_45_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c1_45 : Stop 45 (MarkerBand.band[1]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_45_0)
private theorem s1_46_0 : Checked 62 32 1897976569531298070 3339128450289856790 :=
  chunk (as:=[1107031884974354710, 1869829071860232470, 808668409661059350, 3708423619734237462, 161275963226550550, 329597999299522838, 4240411325717377302, 979242245547716886, 2710313352318251286, 2284160237578318102, 3817072960744550678, 1600738994124845334, 899866302115311894, 1824793075586527510, 3934166551056183574, 2546494915872649494, 1611435043239850262, 788965161291313430, 3186569012912681238, 3348135649544597782, 953909497643757846, 4004535295233847574, 1862510722465755414, 1483645403813212438, 2926486134432035094, 3220908960071381270, 4609706495161757974, 3258063656997187862, 2701306153063510294, 599813976941752598, 4294454521245823254, 3339128450289856790]) (by decide +kernel)
private theorem s1_46_1 : Checked 62 32 3339128450289856790 3050898074138145046 :=
  chunk (as:=[1971723013429489942, 3310980952618791190, 520438033509347606, 2267271738975678742, 449506339378262294, 3500132136968352022, 1069877188048548118, 2420394126306275606, 2422082976166539542, 1995929861426606358, 2375921079985991958, 159587113366286614, 2341018182873870614, 3265944956345086230, 4222396927207895318, 3411186044327784726, 746743914784715030, 2806577794353295638, 2898338636760969494, 1906983768786039062, 89218369188622614, 4292765671385559318, 421358841707196694, 1771875779964924182, 3791177262887170326, 1203296327009399062, 4321476119010046230, 3546294033148899606, 683693520001528086, 3193887362307158294, 1123920383576994070, 3050898074138145046]) (by decide +kernel)
private theorem s1_46_2 : Checked 62 32 3050898074138145046 4492049954896703766 :=
  chunk (as:=[4565796398794895638, 716907567253385494, 4267432923481600278, 2555502115127390486, 1314197467833397526, 1482519503906369814, 3087489821110530326, 2132163750154563862, 1557391847711404310, 1131238732971471126, 2664151456137703702, 2753660498731692310, 4358630815935852822, 2977714580193374486, 2781245046449336598, 1393573411265802518, 458513538633003286, 1941886665898160406, 4339490517519528214, 4501057154151444758, 4412674011464298774, 2851613790627000598, 709589217858908438, 330723899206365462, 1773564629825188118, 4373830464678228246, 3456784990554910998, 4410985161604034838, 1548384648456663318, 1752735481548599574, 835690007425282326, 4492049954896703766]) (by decide +kernel)
private theorem s1_46_3 : Checked 62 32 4492049954896703766 1897976569531298070 :=
  chunk (as:=[3124644518036336918, 2158059448011944214, 3979202547329888534, 1114350234368831766, 1602427843985109270, 2347210632361505046, 2222798692655395094, 3573315630913122582, 3575004480773386518, 843008356819759382, 1222999575379144982, 1312508617973133590, 3493939687480717590, 4418866460951933206, 763632413387354390, 4564107548934631702, 4205508428605255958, 1653656289746448662, 1745417132154122518, 754062264179192086, 1242139873795469590, 3139844166778712342, 1574280346314043670, 2924797284571771158, 2638255758280323350, 50374822402552086, 3168554614403199254, 2393372528542052630, 4142458033822069014, 2040965857700311318, 4582684897397534998, 1897976569531298070]) (by decide +kernel)
private theorem c1_46 : Stop 46 (MarkerBand.band[1]!) :=
  stop (d:=16) (n:=128) (by decide) (close (by decide) (by decide +kernel) (link (link s1_46_0 s1_46_1) (link s1_46_2 s1_46_3)))
private theorem s1_47_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c1_47 : Stop 47 (MarkerBand.band[1]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_47_0)
private theorem s1_48_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c1_48 : Stop 48 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_48_0)
private theorem s1_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c1_49 : Stop 49 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_49_0)
private theorem s1_50_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c1_50 : Stop 50 (MarkerBand.band[1]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_50_0)
private theorem s1_51_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c1_51 : Stop 51 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_51_0)
private theorem s1_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c1_52 : Stop 52 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_52_0)
private theorem s1_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c1_53 : Stop 53 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_53_0)
private theorem s1_54_0 : Checked 58 4 202089834849595670 202089834849595670 :=
  chunk (as:=[238118631868559638, 274147428887523606, 166061037830631702, 202089834849595670]) (by decide +kernel)
private theorem c1_54 : Stop 54 (MarkerBand.band[1]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s1_54_0)
private theorem s1_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c1_55 : Stop 55 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_55_0)
private theorem s1_56_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c1_56 : Stop 56 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_56_0)
private theorem s1_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c1_57 : Stop 57 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_57_0)
private theorem s1_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c1_58 : Stop 58 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_58_0)
private theorem s1_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c1_59 : Stop 59 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_59_0)
private theorem s1_60_0 : Checked 64 4 12758125595958538518 12758125595958538518 :=
  chunk (as:=[15063968605172232470, 17369811614385926422, 10452282586744844566, 12758125595958538518]) (by decide +kernel)
private theorem c1_60 : Stop 60 (MarkerBand.band[1]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s1_60_0)
private theorem s1_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c1_61 : Stop 61 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_61_0)
private theorem s1_62_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c1_62 : Stop 62 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_62_0)
private theorem s1_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c1_63 : Stop 63 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_63_0)
private theorem s1_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c1_64 : Stop 64 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_64_0)
private theorem s1_65_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c1_65 : Stop 65 (MarkerBand.band[1]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_65_0)
private theorem s1_66_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c1_66 : Stop 66 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_66_0)
private theorem s1_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c1_67 : Stop 67 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_67_0)
private theorem s1_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c1_68 : Stop 68 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_68_0)
private theorem s1_69_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c1_69 : Stop 69 (MarkerBand.band[1]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_69_0)
private theorem s1_70_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c1_70 : Stop 70 (MarkerBand.band[1]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_70_0)
private theorem s1_71_0 : Checked 76 4 65638203089322295259414 65638203089322295259414 :=
  chunk (as:=[37304004192104423977238, 8969805294886552695062, 56193470123583004832022, 65638203089322295259414]) (by decide +kernel)
private theorem c1_71 : Stop 71 (MarkerBand.band[1]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s1_71_0)
private theorem s1_72_0 : Checked 76 4 56193470123583004832022 56193470123583004832022 :=
  chunk (as:=[65638203089322295259414, 37304004192104423977238, 8969805294886552695062, 56193470123583004832022]) (by decide +kernel)
private theorem c1_72 : Stop 72 (MarkerBand.band[1]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s1_72_0)
private theorem s1_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c1_73 : Stop 73 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_73_0)
private theorem s1_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c1_74 : Stop 74 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_74_0)
private theorem s1_75_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c1_75 : Stop 75 (MarkerBand.band[1]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_75_0)
private theorem s1_76_0 : Checked 82 4 2082088691274660801507606 2082088691274660801507606 :=
  chunk (as:=[268699961852717039448342, 873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606]) (by decide +kernel)
private theorem c1_76 : Stop 76 (MarkerBand.band[1]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s1_76_0)
private theorem s1_77_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c1_77 : Stop 77 (MarkerBand.band[1]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_77_0)
private theorem s1_78_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c1_78 : Stop 78 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_78_0)
private theorem s1_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c1_79 : Stop 79 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_79_0)
private theorem s1_80_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c1_80 : Stop 80 (MarkerBand.band[1]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_80_0)
private theorem s1_81_0 : Checked 94 32 5792534533190444750350414102 5792534533190444750350414102 :=
  chunk (as:=[18752219319459269503200620822, 7881558349484523964242686230, 105747477723229112532562198, 12601204749260036262295597334, 6991788946248156891658940694, 7262588329841833826793124118, 19293818086646623373468987670, 4554594493905064475451289878, 183118730178565379713757462, 16547138624482185888536555798, 6295447674150130487028183318, 8887384631403895437598224662, 5753848906962776616759816470, 6024648290556453551893999894, 5676477654507440349578621206, 840774376048923650753917206, 3896938848034706204411130134, 2929798192343002864646189334, 14961027949147792411322052886, 7649444592118515162699100438, 2040028789106635792062443798, 2310828172700312727196627222, 4438537615222060074679496982, 9506354651046585575047786774, 5134878887320086479310254358, 1691858153057622589747065110, 11247207831291651586624680214, 3935624474262374338001727766, 802088749821255517163319574, 1072888133414932452297502998, 724717497365919249982124310, 5792534533190444750350414102]) (by decide +kernel)
private theorem c1_81 : Stop 81 (MarkerBand.band[1]!) :=
  stop (d:=13) (n:=32) (by decide) (close (by decide) (by decide +kernel) s1_81_0)
private theorem s1_82_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c1_82 : Stop 82 (MarkerBand.band[1]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_82_0)
private theorem s1_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c1_83 : Stop 83 (MarkerBand.band[1]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s1_83_0)
private theorem s2_0_0 : Checked 5 4 25 25 :=
  chunk (as:=[7, 21, 27, 25]) (by decide +kernel)
private theorem c2_0 : Stop 0 (MarkerBand.band[2]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_0_0)
private theorem s2_1_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c2_1 : Stop 1 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_1_0)
private theorem s2_2_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c2_2 : Stop 2 (MarkerBand.band[2]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_2_0)
private theorem s2_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c2_3 : Stop 3 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_3_0)
private theorem s2_4_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c2_4 : Stop 4 (MarkerBand.band[2]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_4_0)
private theorem s2_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c2_5 : Stop 5 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_5_0)
private theorem s2_6_0 : Checked 10 4 598 598 :=
  chunk (as:=[214, 854, 470, 598]) (by decide +kernel)
private theorem c2_6 : Stop 6 (MarkerBand.band[2]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_6_0)
private theorem s2_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c2_7 : Stop 7 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_7_0)
private theorem s2_8_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c2_8 : Stop 8 (MarkerBand.band[2]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_8_0)
private theorem s2_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c2_9 : Stop 9 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_9_0)
private theorem s2_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c2_10 : Stop 10 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_10_0)
private theorem s2_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c2_11 : Stop 11 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_11_0)
private theorem s2_12_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c2_12 : Stop 12 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_12_0)
private theorem s2_13_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c2_13 : Stop 13 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_13_0)
private theorem s2_14_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c2_14 : Stop 14 (MarkerBand.band[2]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_14_0)
private theorem s2_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c2_15 : Stop 15 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_15_0)
private theorem s2_16_0 : Checked 22 4 3764502 3764502 :=
  chunk (as:=[1143062, 618774, 2191638, 3764502]) (by decide +kernel)
private theorem c2_16 : Stop 16 (MarkerBand.band[2]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_16_0)
private theorem s2_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c2_17 : Stop 17 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_17_0)
private theorem s2_18_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c2_18 : Stop 18 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_18_0)
private theorem s2_19_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c2_19 : Stop 19 (MarkerBand.band[2]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_19_0)
private theorem s2_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c2_20 : Stop 20 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_20_0)
private theorem s2_21_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c2_21 : Stop 21 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_21_0)
private theorem s2_22_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c2_22 : Stop 22 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_22_0)
private theorem s2_23_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c2_23 : Stop 23 (MarkerBand.band[2]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_23_0)
private theorem s2_24_0 : Checked 32 16 4193087766 4193087766 :=
  chunk (as:=[4226642198, 3589107990, 2548920598, 1508733206, 2616029462, 904753430, 4159533334, 3119345942, 3152900374, 2515366166, 3622662422, 2582475030, 1542287638, 4125978902, 938307862, 4193087766]) (by decide +kernel)
private theorem c2_24 : Stop 24 (MarkerBand.band[2]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s2_24_0)
private theorem s2_25_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c2_25 : Stop 25 (MarkerBand.band[2]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_25_0)
private theorem s2_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c2_26 : Stop 26 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_26_0)
private theorem s2_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c2_27 : Stop 27 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_27_0)
private theorem s2_28_0 : Checked 35 4 32529805590 32529805590 :=
  chunk (as:=[13202452758, 11054969110, 8907485462, 32529805590]) (by decide +kernel)
private theorem c2_28 : Stop 28 (MarkerBand.band[2]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_28_0)
private theorem s2_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c2_29 : Stop 29 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_29_0)
private theorem s2_30_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c2_30 : Stop 30 (MarkerBand.band[2]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_30_0)
private theorem s2_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c2_31 : Stop 31 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_31_0)
private theorem s2_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c2_32 : Stop 32 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_32_0)
private theorem s2_33_0 : Checked 40 4 1040773378326 1040773378326 :=
  chunk (as:=[353578610966, 216139657494, 628456517910, 1040773378326]) (by decide +kernel)
private theorem c2_33 : Stop 33 (MarkerBand.band[2]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_33_0)
private theorem s2_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c2_34 : Stop 34 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_34_0)
private theorem s2_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c2_35 : Stop 35 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_35_0)
private theorem s2_36_0 : Checked 40 4 628456517910 628456517910 :=
  chunk (as:=[1040773378326, 353578610966, 216139657494, 628456517910]) (by decide +kernel)
private theorem c2_36 : Stop 36 (MarkerBand.band[2]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_36_0)
private theorem s2_37_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c2_37 : Stop 37 (MarkerBand.band[2]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_37_0)
private theorem s2_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c2_38 : Stop 38 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_38_0)
private theorem s2_39_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c2_39 : Stop 39 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_39_0)
private theorem s2_40_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c2_40 : Stop 40 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_40_0)
private theorem s2_41_0 : Checked 46 4 56772269011222 56772269011222 :=
  chunk (as:=[65568362033430, 39180082966806, 47976175989014, 56772269011222]) (by decide +kernel)
private theorem c2_41 : Stop 41 (MarkerBand.band[2]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_41_0)
private theorem s2_42_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c2_42 : Stop 42 (MarkerBand.band[2]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_42_0)
private theorem s2_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c2_43 : Stop 43 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_43_0)
private theorem s2_44_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c2_44 : Stop 44 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_44_0)
private theorem s2_45_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c2_45 : Stop 45 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_45_0)
private theorem s2_46_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c2_46 : Stop 46 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_46_0)
private theorem s2_47_0 : Checked 56 16 71203970679140630 71203970679140630 :=
  chunk (as:=[59382021657293078, 7027675989111062, 60507921564135702, 62196771424399638, 32360423893070102, 52063672262816022, 69515120818876694, 53189572169658646, 5338826128847126, 25042074498593046, 6464726035689750, 8153575895953686, 14346025383588118, 34049273753334038, 51500722309394710, 71203970679140630]) (by decide +kernel)
private theorem c2_47 : Stop 47 (MarkerBand.band[2]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s2_47_0)
private theorem s2_48_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c2_48 : Stop 48 (MarkerBand.band[2]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_48_0)
private theorem s2_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c2_49 : Stop 49 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_49_0)
private theorem s2_50_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c2_50 : Stop 50 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_50_0)
private theorem s2_51_0 : Checked 58 4 274147428887523606 274147428887523606 :=
  chunk (as:=[166061037830631702, 202089834849595670, 238118631868559638, 274147428887523606]) (by decide +kernel)
private theorem c2_51 : Stop 51 (MarkerBand.band[2]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_51_0)
private theorem s2_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c2_52 : Stop 52 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_52_0)
private theorem s2_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c2_53 : Stop 53 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_53_0)
private theorem s2_54_0 : Checked 58 4 166061037830631702 166061037830631702 :=
  chunk (as:=[202089834849595670, 238118631868559638, 274147428887523606, 166061037830631702]) (by decide +kernel)
private theorem c2_54 : Stop 54 (MarkerBand.band[2]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_54_0)
private theorem s2_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c2_55 : Stop 55 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_55_0)
private theorem s2_56_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c2_56 : Stop 56 (MarkerBand.band[2]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_56_0)
private theorem s2_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c2_57 : Stop 57 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_57_0)
private theorem s2_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c2_58 : Stop 58 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_58_0)
private theorem s2_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c2_59 : Stop 59 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_59_0)
private theorem s2_60_0 : Checked 64 4 10452282586744844566 10452282586744844566 :=
  chunk (as:=[12758125595958538518, 15063968605172232470, 17369811614385926422, 10452282586744844566]) (by decide +kernel)
private theorem c2_60 : Stop 60 (MarkerBand.band[2]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_60_0)
private theorem s2_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c2_61 : Stop 61 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_61_0)
private theorem s2_62_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c2_62 : Stop 62 (MarkerBand.band[2]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_62_0)
private theorem s2_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c2_63 : Stop 63 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_63_0)
private theorem s2_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c2_64 : Stop 64 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_64_0)
private theorem s2_65_0 : Checked 76 32 18635899189510357741846 18635899189510357741846 :=
  chunk (as:=[64236250539720369336598, 72647965837331924873494, 35606903737323145228566, 68220747259641632485654, 42985601366806965874966, 23063117767200650129686, 28523354013018677408022, 32802998638119293382934, 21734952193893562413334, 11257201560026537095446, 49774003185932080869654, 44608914845293406417174, 9929035986719449379094, 56119683147288166625558, 23800987530149032194326, 75304296983946100306198, 7567852745284626772246, 15979568042896182309142, 16717437805844564373782, 11552349465205889921302, 61875067298285546729750, 41952583698679230984470, 9633888081540096553238, 13913532706640712528150, 2845486262414981558550, 30146667491505117950230, 30884537254453500014870, 63498380776771987271958, 66597433781155191943446, 75009149078766747480342, 42690453461627613049110, 18635899189510357741846]) (by decide +kernel)
private theorem c2_65 : Stop 65 (MarkerBand.band[2]!) :=
  stop (d:=11) (n:=32) (by decide) (close (by decide) (by decide +kernel) s2_65_0)
private theorem s2_66_0 : Checked 76 4 37304004192104423977238 37304004192104423977238 :=
  chunk (as:=[8969805294886552695062, 56193470123583004832022, 65638203089322295259414, 37304004192104423977238]) (by decide +kernel)
private theorem c2_66 : Stop 66 (MarkerBand.band[2]!) :=
  stop (d:=10) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_66_0)
private theorem s2_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c2_67 : Stop 67 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_67_0)
private theorem s2_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c2_68 : Stop 68 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_68_0)
private theorem s2_69_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c2_69 : Stop 69 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_69_0)
private theorem s2_70_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c2_70 : Stop 70 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_70_0)
private theorem s2_71_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c2_71 : Stop 71 (MarkerBand.band[2]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_71_0)
private theorem s2_72_0 : Checked 77 4 122306600883758037823766 122306600883758037823766 :=
  chunk (as:=[93972401986540166541590, 27859271226365133549846, 150640799780975909105942, 122306600883758037823766]) (by decide +kernel)
private theorem c2_72 : Stop 72 (MarkerBand.band[2]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s2_72_0)
private theorem s2_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c2_73 : Stop 73 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_73_0)
private theorem s2_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c2_74 : Stop 74 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_74_0)
private theorem s2_75_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c2_75 : Stop 75 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_75_0)
private theorem s2_76_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c2_76 : Stop 76 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_76_0)
private theorem s2_77_0 : Checked 88 32 76431026597574355045937430 76431026597574355045937430 :=
  chunk (as:=[197928071468844587103908118, 263814528637841877125394710, 177376332535395891133903126, 105445246268325455238885654, 246285104253429754092155158, 254143122080924843727745302, 167704925978478857736253718, 95773839711408421841236246, 62528379672006119536816406, 12357958157999008786510102, 119347893193893690748006678, 240844938065163922805977366, 72199786228923152934465814, 41372177828750108979458326, 187047739092312924531552534, 153802279052910622227132694, 275299323924180854285103382, 31700771271833075581808918, 254747584990732158315098390, 182816498723661722420080918, 168913851798093486910959894, 176771869625588576546550038, 90333673523142590555058454, 18402587256072154660040982, 294642137038014921080402198, 244471715524007810330095894, 41976640738557423566811414, 8731180699155121262391574, 304313543594931954478051606, 118743430284086376160653590, 109676486636976657350357270, 76431026597574355045937430]) (by decide +kernel)
private theorem c2_77 : Stop 77 (MarkerBand.band[2]!) :=
  stop (d:=11) (n:=32) (by decide) (close (by decide) (by decide +kernel) s2_77_0)
private theorem s2_78_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c2_78 : Stop 78 (MarkerBand.band[2]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_78_0)
private theorem s2_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c2_79 : Stop 79 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_79_0)
private theorem s2_80_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c2_80 : Stop 80 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_80_0)
private theorem s2_81_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c2_81 : Stop 81 (MarkerBand.band[2]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_81_0)
private theorem s2_82_0 : Checked 88 1 279832795747735713690251542 279832795747735713690251542 :=
  chunk (as:=[279832795747735713690251542]) (by decide +kernel)
private theorem c2_82 : Stop 82 (MarkerBand.band[2]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_82_0)
private theorem s2_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c2_83 : Stop 83 (MarkerBand.band[2]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s2_83_0)
private theorem s3_0_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c3_0 : Stop 0 (MarkerBand.band[3]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_0_0)
private theorem s3_1_0 : Checked 2 1 0 0 :=
  chunk (as:=[0]) (by decide +kernel)
private theorem c3_1 : Stop 1 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_1_0)
private theorem s3_2_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c3_2 : Stop 2 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_2_0)
private theorem s3_3_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c3_3 : Stop 3 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_3_0)
private theorem s3_4_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c3_4 : Stop 4 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_4_0)
private theorem s3_5_0 : Checked 10 4 214 214 :=
  chunk (as:=[854, 470, 598, 214]) (by decide +kernel)
private theorem c3_5 : Stop 5 (MarkerBand.band[3]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s3_5_0)
private theorem s3_6_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c3_6 : Stop 6 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_6_0)
private theorem s3_7_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c3_7 : Stop 7 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_7_0)
private theorem s3_8_0 : Checked 9 1 22 22 :=
  chunk (as:=[22]) (by decide +kernel)
private theorem c3_8 : Stop 8 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_8_0)
private theorem s3_9_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c3_9 : Stop 9 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_9_0)
private theorem s3_10_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c3_10 : Stop 10 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_10_0)
private theorem s3_11_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c3_11 : Stop 11 (MarkerBand.band[3]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_11_0)
private theorem s3_12_0 : Checked 20 16 24854 24854 :=
  chunk (as:=[590102, 598294, 803094, 418070, 196886, 729366, 147734, 286998, 852246, 336150, 540950, 680214, 983318, 991510, 934166, 24854]) (by decide +kernel)
private theorem c3_12 : Stop 12 (MarkerBand.band[3]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s3_12_0)
private theorem s3_13_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c3_13 : Stop 13 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_13_0)
private theorem s3_14_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c3_14 : Stop 14 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_14_0)
private theorem s3_15_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c3_15 : Stop 15 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_15_0)
private theorem s3_16_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c3_16 : Stop 16 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_16_0)
private theorem s3_17_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c3_17 : Stop 17 (MarkerBand.band[3]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_17_0)
private theorem s3_18_0 : Checked 36 32 26778104086 40468312342 :=
  chunk (as:=[46903947542, 20844212502, 51040579862, 16132960534, 33893216534, 31590019350, 26386460950, 14446850326, 12191887638, 51831730454, 5523992854, 46751379734, 14884630806, 67241603350, 18551501078, 11544391958, 37844250902, 12321386774, 29095981334, 25058439446, 42013389078, 51252916502, 2831249686, 15185047830, 25814987030, 33376792854, 67062821142, 31115014422, 67296653590, 60463608086, 21705617686, 40468312342]) (by decide +kernel)
private theorem s3_18_1 : Checked 36 32 40468312342 10671976726 :=
  chunk (as:=[25160675606, 17891422486, 42182209814, 2979623190, 66910777622, 10383618326, 40076669206, 37263864086, 30713934102, 51026424086, 27267264790, 3533271318, 55418384662, 61604458774, 2176938262, 57983725846, 33280848150, 10979209494, 33659384086, 18884423958, 14364537110, 13403517206, 10079006998, 55718801686, 47021388054, 26665906454, 25992196374, 8298000662, 42332156182, 61268914454, 18215956758, 10671976726]) (by decide +kernel)
private theorem s3_18_2 : Checked 36 32 10671976726 7182315798 :=
  chunk (as:=[43682722070, 32655372566, 47819354390, 58008891670, 37114442006, 34811244822, 51082522902, 30552977686, 11118145814, 50757988630, 4450251030, 47825121558, 58908045590, 31808123158, 2445373718, 10470650134, 26033090838, 510226710, 10842370326, 62639403286, 2284941590, 22261887254, 36117246230, 31291175190, 54806016278, 2238279958, 8007020822, 19303854358, 12535820566, 57242382614, 9894457622, 7182315798]) (by decide +kernel)
private theorem s3_18_3 : Checked 36 32 7182315798 65432809750 :=
  chunk (as:=[17644482838, 14670197014, 23928598806, 55592972566, 31477297430, 719941910, 62625247510, 14715285782, 3870388502, 15592943894, 39078424854, 26081849622, 35017290006, 8991109398, 31167967510, 18255278358, 66566844694, 48560173334, 19700740374, 34990551318, 64830402838, 14477259030, 32627585302, 9547903254, 11587907862, 62099386646, 33508389142, 39436513558, 30520996118, 47310270742, 10699763990, 65432809750]) (by decide +kernel)
private theorem s3_18_4 : Checked 36 32 65432809750 53353214230 :=
  chunk (as:=[25429111062, 68088852758, 55335547158, 46197731606, 38188183830, 10115182870, 47861297430, 35921686806, 68026462486, 47536763158, 1229025558, 8096674070, 53539336470, 2817093910, 14256533782, 15839359254, 50729152790, 33796223254, 7621144854, 12173537558, 3358683414, 64137818390, 32896020758, 28069949718, 21520019734, 63441563926, 2638311702, 61179785494, 54411751702, 64758575382, 60360323350, 53353214230]) (by decide +kernel)
private theorem s3_18_5 : Checked 36 32 53353214230 14966944022 :=
  chunk (as:=[20865708310, 65136062742, 55067111702, 41634328854, 36846006550, 31858454806, 1421963542, 67328635158, 649163030, 63911325974, 14382362902, 42187976982, 42533482774, 14359818518, 66601447702, 45098823958, 63345619222, 6684242198, 29364416790, 57539129622, 18659504406, 52058222870, 14373974294, 60013768982, 16956616982, 22370939158, 30287163670, 21182902550, 12267385110, 56973947158, 39690793238, 14966944022]) (by decide +kernel)
private theorem s3_18_6 : Checked 36 32 14966944022 54426956054 :=
  chunk (as:=[56567623958, 28360405270, 9164648726, 19354186006, 15639605526, 4746473750, 12427817238, 52027814166, 6823178518, 20693217558, 17335152918, 9170415894, 20253339926, 44693025046, 32510144790, 40535421206, 21738123542, 47754866966, 66676945174, 41164566806, 23759778070, 52326658326, 66182017302, 61355946262, 16151310614, 15123181846, 20891922710, 66548494614, 8240853270, 44357480726, 57139097878, 54426956054]) (by decide +kernel)
private theorem s3_18_7 : Checked 36 32 54426956054 26778104086 :=
  chunk (as:=[4759580950, 27555098902, 19633631510, 51298005270, 27182330134, 5014909206, 23970541846, 53369991446, 33935159574, 11297976598, 60553261334, 47556686102, 56492126486, 13286076694, 44052869398, 65499918614, 10732269846, 52855140630, 32585642262, 39285518614, 8995827990, 18772226326, 62692356374, 31022739734, 7292940566, 40624550166, 37803356438, 43731480854, 9046159638, 8655565078, 49354469654, 26778104086]) (by decide +kernel)
private theorem c3_18 : Stop 18 (MarkerBand.band[3]!) :=
  stop (d:=18) (n:=256) (by decide) (close (by decide) (by decide +kernel) (link (link (link s3_18_0 s3_18_1) (link s3_18_2 s3_18_3)) (link (link s3_18_4 s3_18_5) (link s3_18_6 s3_18_7))))
private theorem s3_19_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c3_19 : Stop 19 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_19_0)
private theorem s3_20_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c3_20 : Stop 20 (MarkerBand.band[3]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_20_0)
private theorem s3_21_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c3_21 : Stop 21 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_21_0)
private theorem s3_22_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c3_22 : Stop 22 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_22_0)
private theorem s3_23_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c3_23 : Stop 23 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_23_0)
private theorem s3_24_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c3_24 : Stop 24 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_24_0)
private theorem s3_25_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c3_25 : Stop 25 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_25_0)
private theorem s3_26_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c3_26 : Stop 26 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_26_0)
private theorem s3_27_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c3_27 : Stop 27 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_27_0)
private theorem s3_28_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c3_28 : Stop 28 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_28_0)
private theorem s3_29_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c3_29 : Stop 29 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_29_0)
private theorem s3_30_0 : Checked 34 4 6760001814 6760001814 :=
  chunk (as:=[4612518166, 2465034518, 317550870, 6760001814]) (by decide +kernel)
private theorem c3_30 : Stop 30 (MarkerBand.band[3]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s3_30_0)
private theorem s3_31_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c3_31 : Stop 31 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_31_0)
private theorem s3_32_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c3_32 : Stop 32 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_32_0)
private theorem s3_33_0 : Checked 34 1 1391292694 1391292694 :=
  chunk (as:=[1391292694]) (by decide +kernel)
private theorem c3_33 : Stop 33 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_33_0)
private theorem s3_34_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c3_34 : Stop 34 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_34_0)
private theorem s3_35_0 : Checked 40 4 216139657494 216139657494 :=
  chunk (as:=[628456517910, 1040773378326, 353578610966, 216139657494]) (by decide +kernel)
private theorem c3_35 : Stop 35 (MarkerBand.band[3]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s3_35_0)
private theorem s3_36_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c3_36 : Stop 36 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_36_0)
private theorem s3_37_0 : Checked 38 1 9981227286 9981227286 :=
  chunk (as:=[9981227286]) (by decide +kernel)
private theorem c3_37 : Stop 37 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_37_0)
private theorem s3_38_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c3_38 : Stop 38 (MarkerBand.band[3]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_38_0)
private theorem s3_39_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c3_39 : Stop 39 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_39_0)
private theorem s3_40_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c3_40 : Stop 40 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_40_0)
private theorem s3_41_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c3_41 : Stop 41 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_41_0)
private theorem s3_42_0 : Checked 47 4 30383989944598 30383989944598 :=
  chunk (as:=[74364455055638, 12791803900182, 91956641100054, 30383989944598]) (by decide +kernel)
private theorem c3_42 : Stop 42 (MarkerBand.band[3]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s3_42_0)
private theorem s3_43_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c3_43 : Stop 43 (MarkerBand.band[3]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_43_0)
private theorem s3_44_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c3_44 : Stop 44 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_44_0)
private theorem s3_45_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c3_45 : Stop 45 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_45_0)
private theorem s3_46_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c3_46 : Stop 46 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_46_0)
private theorem s3_47_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c3_47 : Stop 47 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_47_0)
private theorem s3_48_0 : Checked 53 4 1961126408319254 1961126408319254 :=
  chunk (as:=[3649976268583190, 835226501476630, 2524076361740566, 1961126408319254]) (by decide +kernel)
private theorem c3_48 : Stop 48 (MarkerBand.band[3]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s3_48_0)
private theorem s3_49_0 : Checked 57 1 3931451245293846 3931451245293846 :=
  chunk (as:=[3931451245293846]) (by decide +kernel)
private theorem c3_49 : Stop 49 (MarkerBand.band[3]!) :=
  stop (d:=8) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_49_0)
private theorem s3_50_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c3_50 : Stop 50 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_50_0)
private theorem s3_51_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c3_51 : Stop 51 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_51_0)
private theorem s3_52_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c3_52 : Stop 52 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_52_0)
private theorem s3_53_0 : Checked 59 4 57974646773739798 57974646773739798 :=
  chunk (as:=[382233819944415510, 418262616963379478, 21945849754775830, 57974646773739798]) (by decide +kernel)
private theorem c3_53 : Stop 53 (MarkerBand.band[3]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s3_53_0)
private theorem s3_54_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c3_54 : Stop 54 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_54_0)
private theorem s3_55_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c3_55 : Stop 55 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_55_0)
private theorem s3_56_0 : Checked 57 1 3931451245293846 3931451245293846 :=
  chunk (as:=[3931451245293846]) (by decide +kernel)
private theorem c3_56 : Stop 56 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_56_0)
private theorem s3_57_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c3_57 : Stop 57 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_57_0)
private theorem s3_58_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c3_58 : Stop 58 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_58_0)
private theorem s3_59_0 : Checked 78 32 58885541836839992520982 291462091118170019295510 :=
  chunk (as:=[124761170767066015035670, 38026885975492917031190, 177993862477773353611542, 38852377772791419466006, 76098659900620217872662, 16813130290726932672790, 200019274901782558241046, 221733398519547914187030, 113914485251724798685462, 238063378710799294755094, 271777109348512714027286, 97660597879777470017814, 241455273777352638558486, 145571403925219602952470, 149917917997587416051990, 207935233952413169578262, 15851593755884822294806, 138672321641652230648086, 278049002333573961576726, 232764551475626226053398, 79345286857593098957078, 55477505869222152859926, 16142129975045747732758, 112233525698008015794454, 132508803278024026714390, 18768485162540145144086, 277384919546920417718550, 25939656921194733334806, 192165573612400716640534, 171249271675823298801942, 85280526763309147189526, 291462091118170019295510]) (by decide +kernel)
private theorem s3_59_1 : Checked 78 32 291462091118170019295510 44718442388231056879894 :=
  chunk (as:=[95246380249130732450070, 39207477596210328334614, 113061323338315731923222, 132119115809466912436502, 51306235865554580500758, 145497616948924764746006, 213005782729674082578710, 10407498411131290874134, 242598971909922630758678, 279384085435908690374934, 41561743308617509859606, 254679283435193173373206, 228468765949461114220822, 83000048027196803870998, 226656373344219150774550, 190226359641652000026902, 300374174348780946419990, 168187112159587513233686, 291035510161465485914390, 14355101642905134919958, 85248244961180155474198, 125132411491549419761942, 109408868011721240703254, 214944996700422799192342, 202163708900351293616406, 230094385270956768456982, 125088600474374359576854, 138095860889348807160086, 120149484748638627131670, 16591769361842418053398, 1458521692372944646422, 44718442388231056879894]) (by decide +kernel)
private theorem s3_59_2 : Checked 78 32 44718442388231056879894 107289798286253855961366 :=
  chunk (as:=[271154531736025016660246, 61638718389841143099670, 69379433371771513696534, 90798409084357516816662, 14707895623314830094614, 144317025328207353442582, 204741641384652203454742, 302013628728331882819862, 5300056145722958770454, 223896279262190359114006, 59270617619378679410966, 244053958848736471642390, 57282980945436475224342, 301409497859917895004438, 145195551514717770838294, 193768134503804233937174, 285026483279454599475478, 96171023295825423724822, 263881902884965025935638, 105260656438145805283606, 112401852237680615452950, 12976207523395345936662, 58643428320872554656022, 3619096592006175879446, 118341703829415091073302, 136827647234281275486486, 291552018995529353359638, 285669813479025220088086, 140219542300834619289878, 260974234850346557862166, 137226558074875244540182, 107289798286253855961366]) (by decide +kernel)
private theorem s3_59_3 : Checked 78 32 107289798286253855961366 39996075905361411666198 :=
  chunk (as:=[251084474183829024502038, 242269236359605072523542, 193341553547099700556054, 297401942709904494915862, 122141733108599258706198, 206888381226230152524054, 227172882178283018219798, 289027120900440358482198, 96205610940963629134102, 57432860741035365331222, 55728842757226445500694, 240512183986584237732118, 270970064295287921144086, 68832948578587868229910, 146376143135435182141718, 15498799775475127120150, 210649211174257687359766, 295691007197067934003478, 135197416226767193862422, 113524797783167684407574, 4968014752396186841366, 224302107631811969249558, 38573370768676562497814, 276335760977728186970390, 27436149034174420709654, 83701024301997766832406, 177034631785940456927510, 180597159235175614083350, 190984981991683305337110, 30758868810451353694486, 232854479352985560117526, 39996075905361411666198]) (by decide +kernel)
private theorem s3_59_4 : Checked 78 32 39996075905361411666198 234793693323734276731158 :=
  chunk (as:=[68092772972630272471318, 208032079358800144724246, 196883328409251934466326, 246636503019055808868630, 57209193969141637017878, 224597255536991322075414, 143350877107346815676694, 89507136999197848203542, 57246087457289056121110, 105837117190449228771606, 139550847828162648043798, 267665791263084697710870, 147007944119959734284566, 51124074267826698678550, 168807383929065996906774, 75708972432063103594774, 223635719002149211697430, 44224991984259326374166, 296938468265052542431510, 24980426229361836650774, 249350480240900326650134, 225482699252529380552982, 148368391495395813716246, 17786196040615111520534, 226956132935416930988310, 226552610408804534546710, 182937589889527513444630, 82608054715630475899158, 22160380229093488947478, 76801942018430394528022, 104169992694787728044310, 234793693323734276731158]) (by decide +kernel)
private theorem s3_59_5 : Checked 78 32 234793693323734276731158 63607908319709637734678 :=
  chunk (as:=[38577982454694989885718, 209212670979517556027670, 169729721132751474487574, 188787513603902655000854, 221311429248861808193814, 51050287291531860472086, 80779521209324016595222, 67075896205567033438486, 72593778526615403065622, 33821028326687139262742, 60451209240096090714390, 9116226325971622261014, 285137163743896856785174, 101889513958675384725782, 132209043686826246500630, 284673689299044904300822, 54811117239559395307798, 300413373679937579217174, 272146044229986905059606, 259918158752126686032150, 179695574618573059748118, 30685081834156515488022, 90519402080242659848470, 7160871454158409789718, 258832106694787036180758, 97868123750606702473494, 106199134542895778722070, 232543190546741711434006, 63481086954202884567318, 262154826471063969165590, 133684783212723010629910, 63607908319709637734678]) (by decide +kernel)
private theorem s3_59_6 : Checked 78 32 63607908319709637734678 126179264217732436816150 :=
  chunk (as:=[138928270215674950676758, 156086048047234047373590, 239384626755078741389590, 71908943152878935961878, 109155225280707734368534, 163206491259685934297366, 72515379864302137471254, 169787367207981816836374, 213084181391987348173078, 91670017741840293130518, 40381151687900098556182, 36269833602472082239766, 151730310602829379498262, 244741100065482152440086, 126306085583239189983510, 250436532298239976501526, 152800221759104533491990, 266176216679132651417878, 169434573227572121661718, 237486917958495871267094, 93512386306202034598166, 182981400906702573629718, 77532894252351135510806, 286961085564184888701206, 175010101623850833637654, 155717113165759856341270, 83767893749264963957014, 40106756369803668975894, 234666871958227523563798, 242084768918867977007382, 118337092143396663685398, 126179264217732436816150]) (by decide +kernel)
private theorem s3_59_7 : Checked 78 32 126179264217732436816150 58885541836839992520982 :=
  chunk (as:=[232195008252350443647254, 185600838565169329959190, 174452087615621119701270, 127396749326597267222806, 292146926491906486399254, 187998915294751571669270, 19388756932018628817174, 43464063791218807370006, 77316145009485048279318, 227438054124342593024278, 187955104277576511484182, 259401649918062818586902, 138743802774937855160598, 238838141961895095922966, 278602404655785248125206, 298840788747653839941910, 40644017790950459666710, 50127950087846382891286, 78529018432331451298070, 207972127440560588681494, 137194276272746252824854, 243191573563290550104342, 57462836700155143352598, 257446295046249606115606, 84104546828610163274006, 178148353959390671106326, 44808370265590390944022, 123928761440739871518998, 96537652334290401063190, 11869402878972772839702, 25070354106721170714902, 58885541836839992520982]) (by decide +kernel)
private theorem c3_59 : Stop 59 (MarkerBand.band[3]!) :=
  stop (d:=19) (n:=256) (by decide) (close (by decide) (by decide +kernel) (link (link (link s3_59_0 s3_59_1) (link s3_59_2 s3_59_3)) (link (link s3_59_4 s3_59_5) (link s3_59_6 s3_59_7))))
private theorem s3_60_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c3_60 : Stop 60 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_60_0)
private theorem s3_61_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c3_61 : Stop 61 (MarkerBand.band[3]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_61_0)
private theorem s3_62_0 : Checked 63 1 75989045283221782 75989045283221782 :=
  chunk (as:=[75989045283221782]) (by decide +kernel)
private theorem c3_62 : Stop 62 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_62_0)
private theorem s3_63_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c3_63 : Stop 63 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_63_0)
private theorem s3_64_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c3_64 : Stop 64 (MarkerBand.band[3]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_64_0)
private theorem s3_65_0 : Checked 66 1 4687675063710609686 4687675063710609686 :=
  chunk (as:=[4687675063710609686]) (by decide +kernel)
private theorem c3_65 : Stop 65 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_65_0)
private theorem s3_66_0 : Checked 74 16 484303020980158951702 484303020980158951702 :=
  chunk (as:=[8896018318591714488598, 14356254564409741766934, 9191166223771067314454, 17012585711023917199638, 6534835077156891881750, 7272704840105273946390, 2107616499466599493910, 14651402469589094592790, 13618384801461359702294, 189155115800806125846, 4468799740901422100758, 12290219228154271985942, 1812468594287246668054, 2550338357235628732694, 16274715948075535134998, 484303020980158951702]) (by decide +kernel)
private theorem c3_66 : Stop 66 (MarkerBand.band[3]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s3_66_0)
private theorem s3_67_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c3_67 : Stop 67 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_67_0)
private theorem s3_68_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c3_68 : Stop 68 (MarkerBand.band[3]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_68_0)
private theorem s3_69_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c3_69 : Stop 69 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_69_0)
private theorem s3_70_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c3_70 : Stop 70 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_70_0)
private theorem s3_71_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c3_71 : Stop 71 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_71_0)
private theorem s3_72_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c3_72 : Stop 72 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_72_0)
private theorem s3_73_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c3_73 : Stop 73 (MarkerBand.band[3]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_73_0)
private theorem s3_74_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c3_74 : Stop 74 (MarkerBand.band[3]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_74_0)
private theorem s3_75_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c3_75 : Stop 75 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_75_0)
private theorem s3_76_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c3_76 : Stop 76 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_76_0)
private theorem s3_77_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c3_77 : Stop 77 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_77_0)
private theorem s3_78_0 : Checked 82 4 2082088691274660801507606 2082088691274660801507606 :=
  chunk (as:=[268699961852717039448342, 873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606]) (by decide +kernel)
private theorem c3_78 : Stop 78 (MarkerBand.band[3]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s3_78_0)
private theorem s3_79_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c3_79 : Stop 79 (MarkerBand.band[3]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_79_0)
private theorem s3_80_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c3_80 : Stop 80 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_80_0)
private theorem s3_81_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c3_81 : Stop 81 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_81_0)
private theorem s3_82_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c3_82 : Stop 82 (MarkerBand.band[3]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s3_82_0)
private theorem s3_83_0 : Checked 88 4 67061851495560978941964566 67061851495560978941964566 :=
  chunk (as:=[28376225267892845351366934, 299175608861569780485550358, 260489982633901646894952726, 67061851495560978941964566]) (by decide +kernel)
private theorem c3_83 : Stop 83 (MarkerBand.band[3]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s3_83_0)
private theorem s4_0_0 : Checked 4 4 3 3 :=
  chunk (as:=[1, 15, 13, 3]) (by decide +kernel)
private theorem c4_0 : Stop 0 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_0_0)
private theorem s4_1_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c4_1 : Stop 1 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_1_0)
private theorem s4_2_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c4_2 : Stop 2 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_2_0)
private theorem s4_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c4_3 : Stop 3 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_3_0)
private theorem s4_4_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c4_4 : Stop 4 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_4_0)
private theorem s4_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c4_5 : Stop 5 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_5_0)
private theorem s4_6_0 : Checked 10 4 214 214 :=
  chunk (as:=[854, 470, 598, 214]) (by decide +kernel)
private theorem c4_6 : Stop 6 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_6_0)
private theorem s4_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c4_7 : Stop 7 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_7_0)
private theorem s4_8_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c4_8 : Stop 8 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_8_0)
private theorem s4_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c4_9 : Stop 9 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_9_0)
private theorem s4_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c4_10 : Stop 10 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_10_0)
private theorem s4_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c4_11 : Stop 11 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_11_0)
private theorem s4_12_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c4_12 : Stop 12 (MarkerBand.band[4]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_12_0)
private theorem s4_13_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c4_13 : Stop 13 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_13_0)
private theorem s4_14_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c4_14 : Stop 14 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_14_0)
private theorem s4_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c4_15 : Stop 15 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_15_0)
private theorem s4_16_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c4_16 : Stop 16 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_16_0)
private theorem s4_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c4_17 : Stop 17 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_17_0)
private theorem s4_18_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c4_18 : Stop 18 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_18_0)
private theorem s4_19_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c4_19 : Stop 19 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_19_0)
private theorem s4_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c4_20 : Stop 20 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_20_0)
private theorem s4_21_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c4_21 : Stop 21 (MarkerBand.band[4]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_21_0)
private theorem s4_22_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c4_22 : Stop 22 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_22_0)
private theorem s4_23_0 : Checked 32 16 4193087766 4193087766 :=
  chunk (as:=[4226642198, 3589107990, 2548920598, 1508733206, 2616029462, 904753430, 4159533334, 3119345942, 3152900374, 2515366166, 3622662422, 2582475030, 1542287638, 4125978902, 938307862, 4193087766]) (by decide +kernel)
private theorem c4_23 : Stop 23 (MarkerBand.band[4]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s4_23_0)
private theorem s4_24_0 : Checked 28 4 65892630 65892630 :=
  chunk (as:=[233664790, 267219222, 32338198, 65892630]) (by decide +kernel)
private theorem c4_24 : Stop 24 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_24_0)
private theorem s4_25_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c4_25 : Stop 25 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_25_0)
private theorem s4_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c4_26 : Stop 26 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_26_0)
private theorem s4_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c4_27 : Stop 27 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_27_0)
private theorem s4_28_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c4_28 : Stop 28 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_28_0)
private theorem s4_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c4_29 : Stop 29 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_29_0)
private theorem s4_30_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c4_30 : Stop 30 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_30_0)
private theorem s4_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c4_31 : Stop 31 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_31_0)
private theorem s4_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c4_32 : Stop 32 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_32_0)
private theorem s4_33_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c4_33 : Stop 33 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_33_0)
private theorem s4_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c4_34 : Stop 34 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_34_0)
private theorem s4_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c4_35 : Stop 35 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_35_0)
private theorem s4_36_0 : Checked 40 4 216139657494 216139657494 :=
  chunk (as:=[628456517910, 1040773378326, 353578610966, 216139657494]) (by decide +kernel)
private theorem c4_36 : Stop 36 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_36_0)
private theorem s4_37_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c4_37 : Stop 37 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_37_0)
private theorem s4_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c4_38 : Stop 38 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_38_0)
private theorem s4_39_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c4_39 : Stop 39 (MarkerBand.band[4]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_39_0)
private theorem s4_40_0 : Checked 46 4 56772269011222 56772269011222 :=
  chunk (as:=[65568362033430, 39180082966806, 47976175989014, 56772269011222]) (by decide +kernel)
private theorem c4_40 : Stop 40 (MarkerBand.band[4]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_40_0)
private theorem s4_41_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c4_41 : Stop 41 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_41_0)
private theorem s4_42_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c4_42 : Stop 42 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_42_0)
private theorem s4_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c4_43 : Stop 43 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_43_0)
private theorem s4_44_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c4_44 : Stop 44 (MarkerBand.band[4]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_44_0)
private theorem s4_45_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c4_45 : Stop 45 (MarkerBand.band[4]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_45_0)
private theorem s4_46_0 : Checked 56 16 71203970679140630 71203970679140630 :=
  chunk (as:=[59382021657293078, 7027675989111062, 60507921564135702, 62196771424399638, 32360423893070102, 52063672262816022, 69515120818876694, 53189572169658646, 5338826128847126, 25042074498593046, 6464726035689750, 8153575895953686, 14346025383588118, 34049273753334038, 51500722309394710, 71203970679140630]) (by decide +kernel)
private theorem c4_46 : Stop 46 (MarkerBand.band[4]!) :=
  stop (d:=10) (n:=16) (by decide) (close (by decide) (by decide +kernel) s4_46_0)
private theorem s4_47_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c4_47 : Stop 47 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_47_0)
private theorem s4_48_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c4_48 : Stop 48 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_48_0)
private theorem s4_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c4_49 : Stop 49 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_49_0)
private theorem s4_50_0 : Checked 58 4 274147428887523606 274147428887523606 :=
  chunk (as:=[166061037830631702, 202089834849595670, 238118631868559638, 274147428887523606]) (by decide +kernel)
private theorem c4_50 : Stop 50 (MarkerBand.band[4]!) :=
  stop (d:=8) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_50_0)
private theorem s4_51_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c4_51 : Stop 51 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_51_0)
private theorem s4_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c4_52 : Stop 52 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_52_0)
private theorem s4_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c4_53 : Stop 53 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_53_0)
private theorem s4_54_0 : Checked 64 32 18216488344331579670 18216488344331579670 :=
  chunk (as:=[16234904508288561430, 8776943525363020054, 13568773528885227798, 2652048032139145494, 4129228709916668182, 8200482773059596566, 11839391271974957334, 5534351793656262934, 12776139994468020502, 5318179011542479126, 10110009015064686870, 8416655555173380374, 5282150214523515158, 2435875250025361686, 17603998795009192214, 4381430289049415958, 2399846453006397718, 13388629543790407958, 8957087510457839894, 7263734050566533398, 8740914728344056086, 3588796754632208662, 7227705253547569430, 922665775228875030, 8164453976040632598, 9929865029969867030, 14721695033492074774, 13028341573600768278, 670464196096127254, 7047561268452749590, 12992312776581804310, 18216488344331579670]) (by decide +kernel)
private theorem c4_54 : Stop 54 (MarkerBand.band[4]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s4_54_0)
private theorem s4_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c4_55 : Stop 55 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_55_0)
private theorem s4_56_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c4_56 : Stop 56 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_56_0)
private theorem s4_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c4_57 : Stop 57 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_57_0)
private theorem s4_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c4_58 : Stop 58 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_58_0)
private theorem s4_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c4_59 : Stop 59 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_59_0)
private theorem s4_60_0 : Checked 65 4 21981497632813314326 21981497632813314326 :=
  chunk (as:=[5840596568317456662, 8146439577531150614, 1228910549890068758, 21981497632813314326]) (by decide +kernel)
private theorem c4_60 : Stop 60 (MarkerBand.band[4]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_60_0)
private theorem s4_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c4_61 : Stop 61 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_61_0)
private theorem s4_62_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c4_62 : Stop 62 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_62_0)
private theorem s4_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c4_63 : Stop 63 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_63_0)
private theorem s4_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c4_64 : Stop 64 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_64_0)
private theorem s4_65_0 : Checked 77 4 150640799780975909105942 150640799780975909105942 :=
  chunk (as:=[122306600883758037823766, 93972401986540166541590, 27859271226365133549846, 150640799780975909105942]) (by decide +kernel)
private theorem c4_65 : Stop 65 (MarkerBand.band[4]!) :=
  stop (d:=12) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_65_0)
private theorem s4_66_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c4_66 : Stop 66 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_66_0)
private theorem s4_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c4_67 : Stop 67 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_67_0)
private theorem s4_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c4_68 : Stop 68 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_68_0)
private theorem s4_69_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c4_69 : Stop 69 (MarkerBand.band[4]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_69_0)
private theorem s4_70_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c4_70 : Stop 70 (MarkerBand.band[4]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_70_0)
private theorem s4_71_0 : Checked 77 4 122306600883758037823766 122306600883758037823766 :=
  chunk (as:=[93972401986540166541590, 27859271226365133549846, 150640799780975909105942, 122306600883758037823766]) (by decide +kernel)
private theorem c4_71 : Stop 71 (MarkerBand.band[4]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_71_0)
private theorem s4_72_0 : Checked 77 4 93972401986540166541590 93972401986540166541590 :=
  chunk (as:=[27859271226365133549846, 150640799780975909105942, 122306600883758037823766, 93972401986540166541590]) (by decide +kernel)
private theorem c4_72 : Stop 72 (MarkerBand.band[4]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s4_72_0)
private theorem s4_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c4_73 : Stop 73 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_73_0)
private theorem s4_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c4_74 : Stop 74 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_74_0)
private theorem s4_75_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c4_75 : Stop 75 (MarkerBand.band[4]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_75_0)
private theorem s4_76_0 : Checked 96 32 51683056414306864564903178518 74894432150907744719261757718 :=
  chunk (as:=[10643047152939240656565268758, 44133314670813505368863109398, 75614347476488256392799285526, 6527259200061235631278092566, 68410358517404681140725182742, 4664304512035092073055875350, 47286797671278265571084169494, 45976926545725814860290027798, 8805479907125004311011881238, 33823595281139947766968840470, 73544666473308011245702312214, 49371590247203693582864970006, 64212968071702688646145339670, 75787828331602955679369621782, 35545710111180987026337788182, 2397568600257662370481795350, 69677312776360812515817255190, 75623414420135366111609581846, 3117483925838174044019323158, 75465045137765849689723072790, 25159828394871707786437030166, 13407256039488090264530940182, 31889918432666348402026311958, 77312283790137003068674109718, 20333796522970108121009975574, 13474955885386509498314486038, 17914735957921235142422917398, 52698554102783153071656366358, 60267034196480539019904381206, 76019942088968964480913207574, 52335271893988957004657160470, 74894432150907744719261757718]) (by decide +kernel)
private theorem s4_76_1 : Checked 96 32 74894432150907744719261757718 67776276925016808138591793430 :=
  chunk (as:=[11571502182403275862739611926, 54965290014560582774230446358, 64782372132741178987431948566, 14264384445594862349397618966, 17964301916525434938585870614, 48920660916487436900699566358, 1792501227540540468541354262, 35763921221621427592372252950, 22113335329442842266177466646, 71271281469522701082667348246, 40429770422424088892150739222, 50919015296310418926488875286, 58951722904739822477824061718, 13581341357512596865688629526, 13572274413865487146878333206, 3326023629721697576656138518, 65654007648683326622395101462, 75932899429956711180334362902, 26328859662439054198377902358, 71441740010088363796300919062, 4424332736841588181876699414, 61377432561796575916872003862, 48911593972840327181889270038, 44197387739253080715122536726, 49115902436355199512414613782, 16879290993421305254287077654, 56600362185589368733020549398, 56102889210817948827628957974, 3012307379531701305819885846, 71377666941648788450041491734, 16744495764534274101307339030, 67776276925016808138591793430]) (by decide +kernel)
private theorem s4_76_2 : Checked 96 32 67776276925016808138591793430 51373571404485519496178397462 :=
  chunk (as:=[49019188370786029178438119702, 37943614474386603994367488278, 37238206258641467870926434582, 25096359789341939754764955926, 57268898163836258666633064726, 57895726201306443893718216982, 8910656453431477049211318550, 57118386899294237334382145814, 10043419946410384585911005462, 30109775163283806942271467798, 27740885019748941074434715926, 62988930679342876606755336470, 23360946775285139574474240278, 59694607820893012105681006870, 16976609521900282902850924822, 35821949660962929792758149398, 65963492658504671691119882518, 5060832180868690442359501078, 34065984907972680916497428758, 27185383605636018968657228054, 48680689141293933009520390422, 49307517178764118236605542678, 38079618629093249776521933078, 48839662886573256745994252566, 26523496719397009495505596694, 59278737338945579669582082326, 21628556075777375967120290070, 16798292963507125099581763862, 49125573842912116545812263190, 7933239928273049361461375254, 26338531068995971231775551766, 51373571404485519496178397462]) (by decide +kernel)
private theorem s4_76_3 : Checked 96 32 51373571404485519496178397462 76441857200014470062885662998 :=
  chunk (as:=[430041828834853388647493910, 31444429268138357551147086102, 1647430129186784967576613142, 37785245192017087572480979222, 48912802898659941811063976214, 8068639620069887829028466966, 30265122131104286791221211414, 34525981182336047317473128726, 3544234740162138142690603286, 60129821115954278608575230230, 2053629204577300370277888278, 17494634235605151504212521238, 18099701608322273406152962326, 19771041553939498240184250646, 19761974610292388521373954326, 59033325397563809947116728598, 59464307452256425247899480342, 57363798840676007056847499542, 27566799701724434473277026582, 75155560127944504620998291734, 27945193483263813404960059670, 65091252679652716741569376534, 65004814483550270755577884950, 60290608249963024288811151638, 77588523339918945835094470934, 786070482711361680598462742, 35555381517737904059735437590, 54864949171532568552729833750, 63671369304515334775876972822, 47856806195226563226958131478, 42741236589527259874188947734, 76441857200014470062885662998]) (by decide +kernel)
private theorem s4_76_4 : Checked 96 32 76441857200014470062885662998 69942671993766223619665260822 :=
  chunk (as:=[25498327624363803955354759446, 29278034199388942070073618710, 50855546690780650894816801046, 60996620928617967726839558422, 13940996788847949045163716886, 29423105297742697571038359830, 62142078142702828869873660182, 21218125760018209362307543318, 53371321321398694207380353302, 38775355438281468866565337366, 48785865687600405747719827734, 54323350404345214682461466902, 29550646971712040948969861398, 1511425974480139185422168342, 50400990582605550325127278870, 56866930328814394466043261206, 44918511990653207017834770710, 31057573005861676215241109782, 17972764397262737342808813846, 1188642780643033195775619350, 10304547923447144487647539478, 67876617768044822360092406038, 26938158275524827302429815062, 3035881433014186574726656278, 74803158251526840216571441430, 48137276985377157195489964310, 12962975800779714042826420502, 47746793945641631972059869462, 15701192782206849123535909142, 51261141303261358982930723094, 17672950793998309307481682198, 69942671993766223619665260822]) (by decide +kernel)
private theorem s4_76_5 : Checked 96 32 69942671993766223619665260822 33113955825026160441416315158 :=
  chunk (as:=[26426782653827839161529102614, 50013529857419061674633949462, 10313010404184446891870482710, 68733746174151594444959084822, 3109021445100871639796379926, 24161860130779831402717081878, 6744261384682061568137851158, 70426242321612075289547731222, 17161575172301321166580969750, 46512480683815095584684863766, 5767449322433441194975260950, 6353173882036729030120403222, 24289401804749174780648583446, 58147182771786286762057101590, 38331075199573092644860817686, 47891865043995387473024610582, 21088166234409636726026629398, 61077618958532147881544872214, 41184140133863617497167393046, 7068857967248589501546459414, 39086653836832235879052177686, 66329192718938097016468500758, 4345752558566637285520797974, 19438586953545475217140052246, 24357101650647594014432129302, 2024010521996741955497586966, 51648602028447847633424052502, 21440568110827301130453479702, 67385189422371475600574345494, 36715345841658140752866013462, 61310337178807963997675811094, 33113955825026160441416315158]) (by decide +kernel)
private theorem s4_76_6 : Checked 96 32 33113955825026160441416315158 6807729990211829599809925398 :=
  chunk (as:=[73777989156493634676420604182, 52798894945811167293156978966, 22382925787216904572136943894, 49855160575049545252747440406, 62220658320977779766229561622, 33136925415598838395735732502, 63380018181988209144772784406, 52166626742152716234785648918, 34802220732117990083893489942, 44965055634708370241060958486, 2982084234041335576452231446, 18423089265069186710386864406, 77830308503841871670035706134, 64646367978034533205277503766, 2121329050475719604061434134, 30870189503821408693161652502, 61011732501363150591523385622, 49626673595142380338727973142, 19210704436548117617707938070, 71751225019909708865025700118, 43728928984152411909923893526, 24548716393056512738623058198, 3417297529102602079346454806, 24080862100865651248011768086, 21571736562255488395909099798, 44423456867521016370792591638, 6773275604352812668330799382, 31653573434931688398371254550, 63980854314336679844601753878, 72306121971112823656215834902, 31290291226137492331372048662, 6807729990211829599809925398]) (by decide +kernel)
private theorem s4_76_7 : Checked 96 32 6807729990211829599809925398 51683056414306864564903178518 :=
  chunk (as:=[44995883243108543285015965974, 76010270682412047447515558166, 46213271543460474863945085206, 62544045977724693070463463702, 43961042741518420711467479318, 3116879462928366729431970070, 25313361973962765691624714518, 49381261653760610616262619414, 48110076154435828039059075350, 35371020330246673110592745750, 16908909676001863669067378966, 32349914707029714803002011926, 52762022708312921103328440598, 54433362653930145937359728918, 54424295710283036218549432598, 14467483983290120050748256534, 64416067609397946347495977238, 2894437112119274961286033686, 52325600487432039971259511062, 60300279656519941322208801046, 22993433326122292305363562774, 10621890951095984646007910678, 10535452754993538660016419094, 45435327778538460990021660950, 3312120982796129341147017494, 75062472839834178174545916182, 60314182303445509557717922070, 49913189014391047453133336854, 58719609147373813676280475926, 3290964780952873330589659414, 37789476432385738774592450838, 51683056414306864564903178518]) (by decide +kernel)
private theorem c4_76 : Stop 76 (MarkerBand.band[4]!) :=
  stop (d:=20) (n:=256) (by decide) (close (by decide) (by decide +kernel) (link (link (link s4_76_0 s4_76_1) (link s4_76_2 s4_76_3)) (link (link s4_76_4 s4_76_5) (link s4_76_6 s4_76_7))))
private theorem s4_77_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c4_77 : Stop 77 (MarkerBand.band[4]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_77_0)
private theorem s4_78_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c4_78 : Stop 78 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_78_0)
private theorem s4_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c4_79 : Stop 79 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_79_0)
private theorem s4_80_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c4_80 : Stop 80 (MarkerBand.band[4]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_80_0)
private theorem s4_81_0 : Checked 88 1 279832795747735713690251542 279832795747735713690251542 :=
  chunk (as:=[279832795747735713690251542]) (by decide +kernel)
private theorem c4_81 : Stop 81 (MarkerBand.band[4]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_81_0)
private theorem s4_82_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c4_82 : Stop 82 (MarkerBand.band[4]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_82_0)
private theorem s4_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c4_83 : Stop 83 (MarkerBand.band[4]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s4_83_0)
private theorem s5_0_0 : Checked 8 16 23 23 :=
  chunk (as:=[133, 11, 233, 247, 101, 107, 137, 215, 197, 75, 169, 183, 165, 171, 73, 23]) (by decide +kernel)
private theorem c5_0 : Stop 0 (MarkerBand.band[5]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s5_0_0)
private theorem s5_1_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c5_1 : Stop 1 (MarkerBand.band[5]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_1_0)
private theorem s5_2_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c5_2 : Stop 2 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_2_0)
private theorem s5_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c5_3 : Stop 3 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_3_0)
private theorem s5_4_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c5_4 : Stop 4 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_4_0)
private theorem s5_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c5_5 : Stop 5 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_5_0)
private theorem s5_6_0 : Checked 10 4 470 470 :=
  chunk (as:=[598, 214, 854, 470]) (by decide +kernel)
private theorem c5_6 : Stop 6 (MarkerBand.band[5]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_6_0)
private theorem s5_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c5_7 : Stop 7 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_7_0)
private theorem s5_8_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c5_8 : Stop 8 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_8_0)
private theorem s5_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c5_9 : Stop 9 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_9_0)
private theorem s5_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c5_10 : Stop 10 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_10_0)
private theorem s5_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c5_11 : Stop 11 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_11_0)
private theorem s5_12_0 : Checked 22 4 2191638 2191638 :=
  chunk (as:=[3764502, 1143062, 618774, 2191638]) (by decide +kernel)
private theorem c5_12 : Stop 12 (MarkerBand.band[5]!) :=
  stop (d:=10) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_12_0)
private theorem s5_13_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c5_13 : Stop 13 (MarkerBand.band[5]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_13_0)
private theorem s5_14_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c5_14 : Stop 14 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_14_0)
private theorem s5_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c5_15 : Stop 15 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_15_0)
private theorem s5_16_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c5_16 : Stop 16 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_16_0)
private theorem s5_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c5_17 : Stop 17 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_17_0)
private theorem s5_18_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c5_18 : Stop 18 (MarkerBand.band[5]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_18_0)
private theorem s5_19_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c5_19 : Stop 19 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_19_0)
private theorem s5_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c5_20 : Stop 20 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_20_0)
private theorem s5_21_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c5_21 : Stop 21 (MarkerBand.band[5]!) :=
  stop (d:=8) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_21_0)
private theorem s5_22_0 : Checked 29 4 99447062 99447062 :=
  chunk (as:=[133001494, 166555926, 200110358, 99447062]) (by decide +kernel)
private theorem c5_22 : Stop 22 (MarkerBand.band[5]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_22_0)
private theorem s5_23_0 : Checked 29 4 200110358 200110358 :=
  chunk (as:=[99447062, 133001494, 166555926, 200110358]) (by decide +kernel)
private theorem c5_23 : Stop 23 (MarkerBand.band[5]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_23_0)
private theorem s5_24_0 : Checked 34 32 8991371542 8991371542 :=
  chunk (as:=[16541118742, 13353447702, 11642171670, 14896951574, 13856764182, 9595351318, 13252784406, 14360080662, 4729958678, 12279705878, 6273462550, 3085791510, 2045604118, 10669093142, 5736591638, 4696404246, 12246151446, 9058480406, 15937138966, 10601984278, 971862294, 5300384022, 8957817110, 1475178774, 9024925974, 16574673174, 1978495254, 15970693398, 14930506006, 14964060438, 10031558934, 8991371542]) (by decide +kernel)
private theorem c5_24 : Stop 24 (MarkerBand.band[5]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s5_24_0)
private theorem s5_25_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c5_25 : Stop 25 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_25_0)
private theorem s5_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c5_26 : Stop 26 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_26_0)
private theorem s5_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c5_27 : Stop 27 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_27_0)
private theorem s5_28_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c5_28 : Stop 28 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_28_0)
private theorem s5_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c5_29 : Stop 29 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_29_0)
private theorem s5_30_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c5_30 : Stop 30 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_30_0)
private theorem s5_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c5_31 : Stop 31 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_31_0)
private theorem s5_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c5_32 : Stop 32 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_32_0)
private theorem s5_33_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c5_33 : Stop 33 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_33_0)
private theorem s5_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c5_34 : Stop 34 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_34_0)
private theorem s5_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c5_35 : Stop 35 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_35_0)
private theorem s5_36_0 : Checked 44 16 1590529192214 1590529192214 :=
  chunk (as:=[903334424854, 8462476865814, 16571375120662, 12585645469974, 3102357680406, 15059546632470, 9974305354006, 14784668725526, 14097473958166, 12860523376918, 12173328609558, 16983691981078, 7500404191510, 10661500121366, 5576258842902, 1590529192214]) (by decide +kernel)
private theorem c5_36 : Stop 36 (MarkerBand.band[5]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s5_36_0)
private theorem s5_37_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c5_37 : Stop 37 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_37_0)
private theorem s5_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c5_38 : Stop 38 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_38_0)
private theorem s5_39_0 : Checked 47 4 12791803900182 12791803900182 :=
  chunk (as:=[91956641100054, 30383989944598, 74364455055638, 12791803900182]) (by decide +kernel)
private theorem c5_39 : Stop 39 (MarkerBand.band[5]!) :=
  stop (d:=8) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_39_0)
private theorem s5_40_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c5_40 : Stop 40 (MarkerBand.band[5]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_40_0)
private theorem s5_41_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c5_41 : Stop 41 (MarkerBand.band[5]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_41_0)
private theorem s5_42_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c5_42 : Stop 42 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_42_0)
private theorem s5_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c5_43 : Stop 43 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_43_0)
private theorem s5_44_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c5_44 : Stop 44 (MarkerBand.band[5]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_44_0)
private theorem s5_45_0 : Checked 53 4 835226501476630 835226501476630 :=
  chunk (as:=[2524076361740566, 1961126408319254, 3649976268583190, 835226501476630]) (by decide +kernel)
private theorem c5_45 : Stop 45 (MarkerBand.band[5]!) :=
  stop (d:=8) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_45_0)
private theorem s5_46_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c5_46 : Stop 46 (MarkerBand.band[5]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_46_0)
private theorem s5_47_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c5_47 : Stop 47 (MarkerBand.band[5]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_47_0)
private theorem s5_48_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c5_48 : Stop 48 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_48_0)
private theorem s5_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c5_49 : Stop 49 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_49_0)
private theorem s5_50_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c5_50 : Stop 50 (MarkerBand.band[5]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_50_0)
private theorem s5_51_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c5_51 : Stop 51 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_51_0)
private theorem s5_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c5_52 : Stop 52 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_52_0)
private theorem s5_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c5_53 : Stop 53 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_53_0)
private theorem s5_54_0 : Checked 59 4 418262616963379478 418262616963379478 :=
  chunk (as:=[21945849754775830, 57974646773739798, 382233819944415510, 418262616963379478]) (by decide +kernel)
private theorem c5_54 : Stop 54 (MarkerBand.band[5]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_54_0)
private theorem s5_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c5_55 : Stop 55 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_55_0)
private theorem s5_56_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c5_56 : Stop 56 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_56_0)
private theorem s5_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c5_57 : Stop 57 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_57_0)
private theorem s5_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c5_58 : Stop 58 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_58_0)
private theorem s5_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c5_59 : Stop 59 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_59_0)
private theorem s5_60_0 : Checked 68 16 26593183651240702230 26593183651240702230 :=
  chunk (as:=[93462630918437826838, 114215218001361072406, 171861293231703421206, 211060624388336218390, 130356119065856930070, 3534753559103762710, 61180828789446111510, 100380159946078908694, 167249607213276033302, 40428241706522865942, 98074316936865214742, 137273648093498011926, 56569142771018723606, 224895682443618382102, 134967805084284317974, 26593183651240702230]) (by decide +kernel)
private theorem c5_60 : Stop 60 (MarkerBand.band[5]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s5_60_0)
private theorem s5_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c5_61 : Stop 61 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_61_0)
private theorem s5_62_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c5_62 : Stop 62 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_62_0)
private theorem s5_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c5_63 : Stop 63 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_63_0)
private theorem s5_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c5_64 : Stop 64 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_64_0)
private theorem s5_65_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c5_65 : Stop 65 (MarkerBand.band[5]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_65_0)
private theorem s5_66_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c5_66 : Stop 66 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_66_0)
private theorem s5_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c5_67 : Stop 67 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_67_0)
private theorem s5_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c5_68 : Stop 68 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_68_0)
private theorem s5_69_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c5_69 : Stop 69 (MarkerBand.band[5]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_69_0)
private theorem s5_70_0 : Checked 77 4 27859271226365133549846 27859271226365133549846 :=
  chunk (as:=[150640799780975909105942, 122306600883758037823766, 93972401986540166541590, 27859271226365133549846]) (by decide +kernel)
private theorem c5_70 : Stop 70 (MarkerBand.band[5]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_70_0)
private theorem s5_71_0 : Checked 76 4 56193470123583004832022 56193470123583004832022 :=
  chunk (as:=[65638203089322295259414, 37304004192104423977238, 8969805294886552695062, 56193470123583004832022]) (by decide +kernel)
private theorem c5_71 : Stop 71 (MarkerBand.band[5]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_71_0)
private theorem s5_72_0 : Checked 76 4 37304004192104423977238 37304004192104423977238 :=
  chunk (as:=[8969805294886552695062, 56193470123583004832022, 65638203089322295259414, 37304004192104423977238]) (by decide +kernel)
private theorem c5_72 : Stop 72 (MarkerBand.band[5]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_72_0)
private theorem s5_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c5_73 : Stop 73 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_73_0)
private theorem s5_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c5_74 : Stop 74 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_74_0)
private theorem s5_75_0 : Checked 82 4 873162871660031626801430 873162871660031626801430 :=
  chunk (as:=[1477625781467346214154518, 2082088691274660801507606, 268699961852717039448342, 873162871660031626801430]) (by decide +kernel)
private theorem c5_75 : Stop 75 (MarkerBand.band[5]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_75_0)
private theorem s5_76_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c5_76 : Stop 76 (MarkerBand.band[5]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_76_0)
private theorem s5_77_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c5_77 : Stop 77 (MarkerBand.band[5]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_77_0)
private theorem s5_78_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c5_78 : Stop 78 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_78_0)
private theorem s5_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c5_79 : Stop 79 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_79_0)
private theorem s5_80_0 : Checked 88 4 28376225267892845351366934 28376225267892845351366934 :=
  chunk (as:=[299175608861569780485550358, 260489982633901646894952726, 67061851495560978941964566, 28376225267892845351366934]) (by decide +kernel)
private theorem c5_80 : Stop 80 (MarkerBand.band[5]!) :=
  stop (d:=8) (n:=4) (by decide) (close (by decide) (by decide +kernel) s5_80_0)
private theorem s5_81_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c5_81 : Stop 81 (MarkerBand.band[5]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_81_0)
private theorem s5_82_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c5_82 : Stop 82 (MarkerBand.band[5]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_82_0)
private theorem s5_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c5_83 : Stop 83 (MarkerBand.band[5]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s5_83_0)
private theorem s6_0_0 : Checked 4 4 3 3 :=
  chunk (as:=[1, 15, 13, 3]) (by decide +kernel)
private theorem c6_0 : Stop 0 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_0_0)
private theorem s6_1_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c6_1 : Stop 1 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_1_0)
private theorem s6_2_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c6_2 : Stop 2 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_2_0)
private theorem s6_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c6_3 : Stop 3 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_3_0)
private theorem s6_4_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c6_4 : Stop 4 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_4_0)
private theorem s6_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c6_5 : Stop 5 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_5_0)
private theorem s6_6_0 : Checked 10 4 214 214 :=
  chunk (as:=[854, 470, 598, 214]) (by decide +kernel)
private theorem c6_6 : Stop 6 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_6_0)
private theorem s6_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c6_7 : Stop 7 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_7_0)
private theorem s6_8_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c6_8 : Stop 8 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_8_0)
private theorem s6_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c6_9 : Stop 9 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_9_0)
private theorem s6_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c6_10 : Stop 10 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_10_0)
private theorem s6_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c6_11 : Stop 11 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_11_0)
private theorem s6_12_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c6_12 : Stop 12 (MarkerBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_12_0)
private theorem s6_13_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c6_13 : Stop 13 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_13_0)
private theorem s6_14_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c6_14 : Stop 14 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_14_0)
private theorem s6_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c6_15 : Stop 15 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_15_0)
private theorem s6_16_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c6_16 : Stop 16 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_16_0)
private theorem s6_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c6_17 : Stop 17 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_17_0)
private theorem s6_18_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c6_18 : Stop 18 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_18_0)
private theorem s6_19_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c6_19 : Stop 19 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_19_0)
private theorem s6_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c6_20 : Stop 20 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_20_0)
private theorem s6_21_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c6_21 : Stop 21 (MarkerBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_21_0)
private theorem s6_22_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c6_22 : Stop 22 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_22_0)
private theorem s6_23_0 : Checked 28 4 32338198 32338198 :=
  chunk (as:=[65892630, 233664790, 267219222, 32338198]) (by decide +kernel)
private theorem c6_23 : Stop 23 (MarkerBand.band[6]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_23_0)
private theorem s6_24_0 : Checked 28 4 65892630 65892630 :=
  chunk (as:=[233664790, 267219222, 32338198, 65892630]) (by decide +kernel)
private theorem c6_24 : Stop 24 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_24_0)
private theorem s6_25_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c6_25 : Stop 25 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_25_0)
private theorem s6_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c6_26 : Stop 26 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_26_0)
private theorem s6_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c6_27 : Stop 27 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_27_0)
private theorem s6_28_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c6_28 : Stop 28 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_28_0)
private theorem s6_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c6_29 : Stop 29 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_29_0)
private theorem s6_30_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c6_30 : Stop 30 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_30_0)
private theorem s6_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c6_31 : Stop 31 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_31_0)
private theorem s6_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c6_32 : Stop 32 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_32_0)
private theorem s6_33_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c6_33 : Stop 33 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_33_0)
private theorem s6_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c6_34 : Stop 34 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_34_0)
private theorem s6_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c6_35 : Stop 35 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_35_0)
private theorem s6_36_0 : Checked 40 4 216139657494 216139657494 :=
  chunk (as:=[628456517910, 1040773378326, 353578610966, 216139657494]) (by decide +kernel)
private theorem c6_36 : Stop 36 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_36_0)
private theorem s6_37_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c6_37 : Stop 37 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_37_0)
private theorem s6_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c6_38 : Stop 38 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_38_0)
private theorem s6_39_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c6_39 : Stop 39 (MarkerBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_39_0)
private theorem s6_40_0 : Checked 46 4 39180082966806 39180082966806 :=
  chunk (as:=[47976175989014, 56772269011222, 65568362033430, 39180082966806]) (by decide +kernel)
private theorem c6_40 : Stop 40 (MarkerBand.band[6]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_40_0)
private theorem s6_41_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c6_41 : Stop 41 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_41_0)
private theorem s6_42_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c6_42 : Stop 42 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_42_0)
private theorem s6_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c6_43 : Stop 43 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_43_0)
private theorem s6_44_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c6_44 : Stop 44 (MarkerBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_44_0)
private theorem s6_45_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c6_45 : Stop 45 (MarkerBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_45_0)
private theorem s6_46_0 : Checked 53 4 2524076361740566 2524076361740566 :=
  chunk (as:=[1961126408319254, 3649976268583190, 835226501476630, 2524076361740566]) (by decide +kernel)
private theorem c6_46 : Stop 46 (MarkerBand.band[6]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_46_0)
private theorem s6_47_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c6_47 : Stop 47 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_47_0)
private theorem s6_48_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c6_48 : Stop 48 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_48_0)
private theorem s6_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c6_49 : Stop 49 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_49_0)
private theorem s6_50_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c6_50 : Stop 50 (MarkerBand.band[6]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_50_0)
private theorem s6_51_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c6_51 : Stop 51 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_51_0)
private theorem s6_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c6_52 : Stop 52 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_52_0)
private theorem s6_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c6_53 : Stop 53 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_53_0)
private theorem s6_54_0 : Checked 59 4 57974646773739798 57974646773739798 :=
  chunk (as:=[382233819944415510, 418262616963379478, 21945849754775830, 57974646773739798]) (by decide +kernel)
private theorem c6_54 : Stop 54 (MarkerBand.band[6]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_54_0)
private theorem s6_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c6_55 : Stop 55 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_55_0)
private theorem s6_56_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c6_56 : Stop 56 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_56_0)
private theorem s6_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c6_57 : Stop 57 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_57_0)
private theorem s6_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c6_58 : Stop 58 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_58_0)
private theorem s6_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c6_59 : Stop 59 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_59_0)
private theorem s6_60_0 : Checked 70 32 483150099475552104726 483150099475552104726 :=
  chunk (as:=[1131091985064600105238, 875143411041880076566, 1089586810898753614102, 372469635033294795030, 1167985473212019208470, 174167136240917115158, 831332393866819891478, 261789170591037485334, 24287340642027008278, 948930387336718283030, 573077976834886168854, 741404516507485827350, 1094198496917181002006, 1133397828073813799190, 19675654623599620374, 778298004654904930582, 835944079885247279382, 579995505862527250710, 204143095360695136534, 667617540212647620886, 872837568032666382614, 469315041420269941014, 536184488687467065622, 556937075770390311190, 319435245821379834134, 653782482157365457174, 868225882014238994710, 446256611328133001494, 208754781379122524438, 838249922894460973334, 314823559802952446230, 483150099475552104726]) (by decide +kernel)
private theorem c6_60 : Stop 60 (MarkerBand.band[6]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s6_60_0)
private theorem s6_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c6_61 : Stop 61 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_61_0)
private theorem s6_62_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c6_62 : Stop 62 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_62_0)
private theorem s6_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c6_63 : Stop 63 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_63_0)
private theorem s6_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c6_64 : Stop 64 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_64_0)
private theorem s6_65_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c6_65 : Stop 65 (MarkerBand.band[6]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_65_0)
private theorem s6_66_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c6_66 : Stop 66 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_66_0)
private theorem s6_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c6_67 : Stop 67 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_67_0)
private theorem s6_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c6_68 : Stop 68 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_68_0)
private theorem s6_69_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c6_69 : Stop 69 (MarkerBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_69_0)
private theorem s6_70_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c6_70 : Stop 70 (MarkerBand.band[6]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_70_0)
private theorem s6_71_0 : Checked 76 4 8969805294886552695062 8969805294886552695062 :=
  chunk (as:=[56193470123583004832022, 65638203089322295259414, 37304004192104423977238, 8969805294886552695062]) (by decide +kernel)
private theorem c6_71 : Stop 71 (MarkerBand.band[6]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_71_0)
private theorem s6_72_0 : Checked 86 32 35832841944344015143792918 60011358336636598637916438 :=
  chunk (as:=[77021322407933060697649430, 30600459881324448247017750, 59435229625726501921845526, 65602640252354258570932502, 43020283731271615159038230, 68228276016829781309747478, 14251627117629736517202198, 64544830160191458043064598, 55562889109773392846614806, 61730299736401149495701782, 62759775629666732152287510, 25405856750167838511952150, 69314420307889799708897558, 18964548867533642440470806, 4277989105809045825876246, 24952509567812352571437334, 63723138392172139775881494, 39062940618626852469960982, 58226303806111872747139350, 30543791483530012504453398, 17632841519364402490208534, 67019350197215152135041302, 25131959494161399089557782, 41575239587513503723647254, 59189666568617280370733334, 41178560802952453525696790, 56715146531593586278756630, 55629002240533567879606550, 53598384652899620437717270, 70948359110962696952836374, 17576173121569966747644182, 60011358336636598637916438]) (by decide +kernel)
private theorem s6_72_1 : Checked 86 32 60011358336636598637916438 55175655058178081939091734 :=
  chunk (as:=[43171399458723443805876502, 64450382830534065138790678, 73942339461102052018319638, 2738497632393541486211350, 76870206680481232050811158, 24706946510703131020325142, 38430143509922320011325718, 21023500654064807753642262, 50727185831314876147790102, 66566003014859666194526486, 19238446123540081862865174, 30241560028626355210776854, 35464497358680182817124630, 43143065259826225934594326, 38127912055018662717649174, 20116806289353835872612630, 20201808886045489486459158, 43898643897085369168785686, 24376380856902255855366422, 25708088205071495805628694, 70825577582408086177280278, 13826614134171468447969558, 20296256215702882390733078, 36739536309054987024822550, 44682556733241730274259222, 7328637853742836633923862, 71222256366969136375230742, 60464705518992084578431254, 19748461703690003545944342, 66112655832504180254011670, 32083282956945516844118294, 55175655058178081939091734]) (by decide +kernel)
private theorem s6_72_2 : Checked 86 32 55175655058178081939091734 1982918995134398252019990 :=
  chunk (as:=[18992883066430860311752982, 11257646767490381451718934, 1406790284224301535949078, 7574200910852058185036054, 23677470617437548363739414, 10199836675327580923851030, 72280066459131936903098646, 45202017046357391247765782, 36220075995939326051315990, 3701860394898949109805334, 4731336288164531766391062, 6063043636333771716653334, 11285980966387599323001110, 38307361981367709235769622, 62306428447311246211772694, 5609696453978285776138518, 5694699050669939389985046, 19720127504792785674662166, 38883490692277805951840534, 11200978369695945709154582, 75661280860866602876104982, 47676537083381085339742486, 44474772607995465884856598, 60918052701347570518946070, 1161227227115079984836886, 21835747689118386730397974, 76057959645427653074055446, 36286189126699501084307734, 72941197766733687233016086, 12919919769460496566939926, 36918986235404033542942998, 1982918995134398252019990]) (by decide +kernel)
private theorem s6_72_3 : Checked 86 32 1982918995134398252019990 35832841944344015143792918 :=
  chunk (as:=[62514212572557510601175318, 6421943489031864752894230, 54599526347267985223020822, 60766936973895741872107798, 18841767338979031664914710, 44049759624537197815623958, 19087330396088253216026902, 1680687540230740958343446, 70069998945148942943088918, 47223189901025599399227670, 38581259237374148658163990, 49584373142460422006075670, 54807310472514249612423446, 62485878373660292729893142, 57470725168852729512947990, 773993175519769077313814, 858995772211422691160342, 63241457010919435964084502, 43719193970736322650665238, 6365275091237429010329878, 51482764468574019381981462, 71855053475673668833866006, 953443101868815595434262, 17396723195220920229523734, 25339743619407663478960406, 65357077195245037019820310, 13193817025466935989334294, 2436266177489884192534806, 405648589855936750645526, 46769842718670113458712854, 12740469843111450048819478, 35832841944344015143792918]) (by decide +kernel)
private theorem c6_72 : Stop 72 (MarkerBand.band[6]!) :=
  stop (d:=14) (n:=128) (by decide) (close (by decide) (by decide +kernel) (link (link s6_72_0 s6_72_1) (link s6_72_2 s6_72_3)))
private theorem s6_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c6_73 : Stop 73 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_73_0)
private theorem s6_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c6_74 : Stop 74 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_74_0)
private theorem s6_75_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c6_75 : Stop 75 (MarkerBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_75_0)
private theorem s6_76_0 : Checked 88 32 263814528637841877125394710 263814528637841877125394710 :=
  chunk (as:=[177376332535395891133903126, 105445246268325455238885654, 246285104253429754092155158, 254143122080924843727745302, 167704925978478857736253718, 95773839711408421841236246, 62528379672006119536816406, 12357958157999008786510102, 119347893193893690748006678, 240844938065163922805977366, 72199786228923152934465814, 41372177828750108979458326, 187047739092312924531552534, 153802279052910622227132694, 275299323924180854285103382, 31700771271833075581808918, 254747584990732158315098390, 182816498723661722420080918, 168913851798093486910959894, 176771869625588576546550038, 90333673523142590555058454, 18402587256072154660040982, 294642137038014921080402198, 244471715524007810330095894, 41976640738557423566811414, 8731180699155121262391574, 304313543594931954478051606, 118743430284086376160653590, 109676486636976657350357270, 76431026597574355045937430, 197928071468844587103908118, 263814528637841877125394710]) (by decide +kernel)
private theorem c6_76 : Stop 76 (MarkerBand.band[6]!) :=
  stop (d:=12) (n:=32) (by decide) (close (by decide) (by decide +kernel) s6_76_0)
private theorem s6_77_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c6_77 : Stop 77 (MarkerBand.band[6]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_77_0)
private theorem s6_78_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c6_78 : Stop 78 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_78_0)
private theorem s6_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c6_79 : Stop 79 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_79_0)
private theorem s6_80_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c6_80 : Stop 80 (MarkerBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_80_0)
private theorem s6_81_0 : Checked 86 1 9033412154058778556068118 9033412154058778556068118 :=
  chunk (as:=[9033412154058778556068118]) (by decide +kernel)
private theorem c6_81 : Stop 81 (MarkerBand.band[6]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_81_0)
private theorem s6_82_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c6_82 : Stop 82 (MarkerBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_82_0)
private theorem s6_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c6_83 : Stop 83 (MarkerBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_83_0)
private theorem s7_0_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c7_0 : Stop 0 (MarkerBand.band[7]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_0_0)
private theorem s7_1_0 : Checked 2 1 0 0 :=
  chunk (as:=[0]) (by decide +kernel)
private theorem c7_1 : Stop 1 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_1_0)
private theorem s7_2_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c7_2 : Stop 2 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_2_0)
private theorem s7_3_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c7_3 : Stop 3 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_3_0)
private theorem s7_4_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c7_4 : Stop 4 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_4_0)
private theorem s7_5_0 : Checked 14 16 11990 11990 :=
  chunk (as:=[10582, 7126, 6230, 5846, 8534, 982, 4182, 7894, 14678, 3030, 2134, 1750, 4438, 13270, 8278, 11990]) (by decide +kernel)
private theorem c7_5 : Stop 5 (MarkerBand.band[7]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s7_5_0)
private theorem s7_6_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c7_6 : Stop 6 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_6_0)
private theorem s7_7_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c7_7 : Stop 7 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_7_0)
private theorem s7_8_0 : Checked 9 1 22 22 :=
  chunk (as:=[22]) (by decide +kernel)
private theorem c7_8 : Stop 8 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_8_0)
private theorem s7_9_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c7_9 : Stop 9 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_9_0)
private theorem s7_10_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c7_10 : Stop 10 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_10_0)
private theorem s7_11_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c7_11 : Stop 11 (MarkerBand.band[7]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_11_0)
private theorem s7_12_0 : Checked 17 4 90390 90390 :=
  chunk (as:=[278, 8470, 82198, 90390]) (by decide +kernel)
private theorem c7_12 : Stop 12 (MarkerBand.band[7]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s7_12_0)
private theorem s7_13_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c7_13 : Stop 13 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_13_0)
private theorem s7_14_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c7_14 : Stop 14 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_14_0)
private theorem s7_15_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c7_15 : Stop 15 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_15_0)
private theorem s7_16_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c7_16 : Stop 16 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_16_0)
private theorem s7_17_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c7_17 : Stop 17 (MarkerBand.band[7]!) :=
  stop (d:=11) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_17_0)
private theorem s7_18_0 : Checked 23 4 5861654 5861654 :=
  chunk (as:=[7434518, 2715926, 94486, 5861654]) (by decide +kernel)
private theorem c7_18 : Stop 18 (MarkerBand.band[7]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s7_18_0)
private theorem s7_19_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c7_19 : Stop 19 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_19_0)
private theorem s7_20_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c7_20 : Stop 20 (MarkerBand.band[7]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_20_0)
private theorem s7_21_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c7_21 : Stop 21 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_21_0)
private theorem s7_22_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c7_22 : Stop 22 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_22_0)
private theorem s7_23_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c7_23 : Stop 23 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_23_0)
private theorem s7_24_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c7_24 : Stop 24 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_24_0)
private theorem s7_25_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c7_25 : Stop 25 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_25_0)
private theorem s7_26_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c7_26 : Stop 26 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_26_0)
private theorem s7_27_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c7_27 : Stop 27 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_27_0)
private theorem s7_28_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c7_28 : Stop 28 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_28_0)
private theorem s7_29_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c7_29 : Stop 29 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_29_0)
private theorem s7_30_0 : Checked 34 4 6760001814 6760001814 :=
  chunk (as:=[4612518166, 2465034518, 317550870, 6760001814]) (by decide +kernel)
private theorem c7_30 : Stop 30 (MarkerBand.band[7]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s7_30_0)
private theorem s7_31_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c7_31 : Stop 31 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_31_0)
private theorem s7_32_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c7_32 : Stop 32 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_32_0)
private theorem s7_33_0 : Checked 34 1 1391292694 1391292694 :=
  chunk (as:=[1391292694]) (by decide +kernel)
private theorem c7_33 : Stop 33 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_33_0)
private theorem s7_34_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c7_34 : Stop 34 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_34_0)
private theorem s7_35_0 : Checked 44 16 12860523376918 12860523376918 :=
  chunk (as:=[12173328609558, 16983691981078, 7500404191510, 10661500121366, 5576258842902, 1590529192214, 903334424854, 8462476865814, 16571375120662, 12585645469974, 3102357680406, 15059546632470, 9974305354006, 14784668725526, 14097473958166, 12860523376918]) (by decide +kernel)
private theorem c7_35 : Stop 35 (MarkerBand.band[7]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s7_35_0)
private theorem s7_36_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c7_36 : Stop 36 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_36_0)
private theorem s7_37_0 : Checked 38 1 9981227286 9981227286 :=
  chunk (as:=[9981227286]) (by decide +kernel)
private theorem c7_37 : Stop 37 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_37_0)
private theorem s7_38_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c7_38 : Stop 38 (MarkerBand.band[7]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_38_0)
private theorem s7_39_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c7_39 : Stop 39 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_39_0)
private theorem s7_40_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c7_40 : Stop 40 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_40_0)
private theorem s7_41_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c7_41 : Stop 41 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_41_0)
private theorem s7_42_0 : Checked 50 16 522965199188246 522965199188246 :=
  chunk (as:=[566945664299286, 223898036433174, 443800361988374, 100752734122262, 426208175943958, 646110501499158, 866012827054358, 241490222477590, 848420641009942, 505373013143830, 162325385277718, 945177664254230, 707683152654614, 364635524788502, 21587896922390, 522965199188246]) (by decide +kernel)
private theorem c7_42 : Stop 42 (MarkerBand.band[7]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s7_42_0)
private theorem s7_43_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c7_43 : Stop 43 (MarkerBand.band[7]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_43_0)
private theorem s7_44_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c7_44 : Stop 44 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_44_0)
private theorem s7_45_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c7_45 : Stop 45 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_45_0)
private theorem s7_46_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c7_46 : Stop 46 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_46_0)
private theorem s7_47_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c7_47 : Stop 47 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_47_0)
private theorem s7_48_0 : Checked 58 32 105543917837840662 105543917837840662 :=
  chunk (as:=[17160775150694678, 185482811223666966, 61070871517557014, 258666305168437526, 260355155028701462, 122432416440480022, 214193258848153878, 15471925290430742, 179290361736032534, 239526006752112918, 43056473008075030, 96536718583099670, 26167974405435670, 68389220912034070, 160150063319707926, 33486323799912726, 233333557264478486, 113425217185739030, 277243653631340822, 186608711130509590, 188297560990773526, 194490010478407958, 142135664810225942, 231644707404214550, 251347955773960470, 167468412714184982, 115114067046002966, 24479124545171734, 98225568443363606, 284562003025817878, 88092469281779990, 105543917837840662]) (by decide +kernel)
private theorem c7_48 : Stop 48 (MarkerBand.band[7]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s7_48_0)
private theorem s7_49_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c7_49 : Stop 49 (MarkerBand.band[7]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_49_0)
private theorem s7_50_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c7_50 : Stop 50 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_50_0)
private theorem s7_51_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c7_51 : Stop 51 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_51_0)
private theorem s7_52_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c7_52 : Stop 52 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_52_0)
private theorem s7_53_0 : Checked 58 4 202089834849595670 202089834849595670 :=
  chunk (as:=[238118631868559638, 274147428887523606, 166061037830631702, 202089834849595670]) (by decide +kernel)
private theorem c7_53 : Stop 53 (MarkerBand.band[7]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s7_53_0)
private theorem s7_54_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c7_54 : Stop 54 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_54_0)
private theorem s7_55_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c7_55 : Stop 55 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_55_0)
private theorem s7_56_0 : Checked 57 1 3931451245293846 3931451245293846 :=
  chunk (as:=[3931451245293846]) (by decide +kernel)
private theorem c7_56 : Stop 56 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_56_0)
private theorem s7_57_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c7_57 : Stop 57 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_57_0)
private theorem s7_58_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c7_58 : Stop 58 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_58_0)
private theorem s7_59_0 : Checked 64 4 12758125595958538518 12758125595958538518 :=
  chunk (as:=[15063968605172232470, 17369811614385926422, 10452282586744844566, 12758125595958538518]) (by decide +kernel)
private theorem c7_59 : Stop 59 (MarkerBand.band[7]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s7_59_0)
private theorem s7_60_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c7_60 : Stop 60 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_60_0)
private theorem s7_61_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c7_61 : Stop 61 (MarkerBand.band[7]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_61_0)
private theorem s7_62_0 : Checked 63 1 75989045283221782 75989045283221782 :=
  chunk (as:=[75989045283221782]) (by decide +kernel)
private theorem c7_62 : Stop 62 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_62_0)
private theorem s7_63_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c7_63 : Stop 63 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_63_0)
private theorem s7_64_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c7_64 : Stop 64 (MarkerBand.band[7]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_64_0)
private theorem s7_65_0 : Checked 66 1 4687675063710609686 4687675063710609686 :=
  chunk (as:=[4687675063710609686]) (by decide +kernel)
private theorem c7_65 : Stop 65 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_65_0)
private theorem s7_66_0 : Checked 71 4 1664894641697570255126 1664894641697570255126 :=
  chunk (as:=[631876973569835364630, 1369746736518217429270, 927024878749188190486, 1664894641697570255126]) (by decide +kernel)
private theorem c7_66 : Stop 66 (MarkerBand.band[7]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s7_66_0)
private theorem s7_67_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c7_67 : Stop 67 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_67_0)
private theorem s7_68_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c7_68 : Stop 68 (MarkerBand.band[7]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_68_0)
private theorem s7_69_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c7_69 : Stop 69 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_69_0)
private theorem s7_70_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c7_70 : Stop 70 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_70_0)
private theorem s7_71_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c7_71 : Stop 71 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_71_0)
private theorem s7_72_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c7_72 : Stop 72 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_72_0)
private theorem s7_73_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c7_73 : Stop 73 (MarkerBand.band[7]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_73_0)
private theorem s7_74_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c7_74 : Stop 74 (MarkerBand.band[7]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_74_0)
private theorem s7_75_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c7_75 : Stop 75 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_75_0)
private theorem s7_76_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c7_76 : Stop 76 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_76_0)
private theorem s7_77_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c7_77 : Stop 77 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_77_0)
private theorem s7_78_0 : Checked 82 4 2082088691274660801507606 2082088691274660801507606 :=
  chunk (as:=[268699961852717039448342, 873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606]) (by decide +kernel)
private theorem c7_78 : Stop 78 (MarkerBand.band[7]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s7_78_0)
private theorem s7_79_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c7_79 : Stop 79 (MarkerBand.band[7]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_79_0)
private theorem s7_80_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c7_80 : Stop 80 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_80_0)
private theorem s7_81_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c7_81 : Stop 81 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_81_0)
private theorem s7_82_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c7_82 : Stop 82 (MarkerBand.band[7]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s7_82_0)
private theorem s7_83_0 : Checked 89 4 531289366227578582029136150 531289366227578582029136150 :=
  chunk (as:=[492603739999910448438538518, 144433103950897246123159830, 415232487544574181257343254, 531289366227578582029136150]) (by decide +kernel)
private theorem c7_83 : Stop 83 (MarkerBand.band[7]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s7_83_0)
private theorem s8_0_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c8_0 : Stop 0 (MarkerBand.band[8]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_0_0)
private theorem s8_1_0 : Checked 2 1 0 0 :=
  chunk (as:=[0]) (by decide +kernel)
private theorem c8_1 : Stop 1 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_1_0)
private theorem s8_2_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c8_2 : Stop 2 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_2_0)
private theorem s8_3_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c8_3 : Stop 3 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_3_0)
private theorem s8_4_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c8_4 : Stop 4 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_4_0)
private theorem s8_5_0 : Checked 10 4 214 214 :=
  chunk (as:=[854, 470, 598, 214]) (by decide +kernel)
private theorem c8_5 : Stop 5 (MarkerBand.band[8]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s8_5_0)
private theorem s8_6_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c8_6 : Stop 6 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_6_0)
private theorem s8_7_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c8_7 : Stop 7 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_7_0)
private theorem s8_8_0 : Checked 9 1 22 22 :=
  chunk (as:=[22]) (by decide +kernel)
private theorem c8_8 : Stop 8 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_8_0)
private theorem s8_9_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c8_9 : Stop 9 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_9_0)
private theorem s8_10_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c8_10 : Stop 10 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_10_0)
private theorem s8_11_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c8_11 : Stop 11 (MarkerBand.band[8]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_11_0)
private theorem s8_12_0 : Checked 20 16 286998 286998 :=
  chunk (as:=[852246, 336150, 540950, 680214, 983318, 991510, 934166, 24854, 590102, 598294, 803094, 418070, 196886, 729366, 147734, 286998]) (by decide +kernel)
private theorem c8_12 : Stop 12 (MarkerBand.band[8]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s8_12_0)
private theorem s8_13_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c8_13 : Stop 13 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_13_0)
private theorem s8_14_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c8_14 : Stop 14 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_14_0)
private theorem s8_15_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c8_15 : Stop 15 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_15_0)
private theorem s8_16_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c8_16 : Stop 16 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_16_0)
private theorem s8_17_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c8_17 : Stop 17 (MarkerBand.band[8]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_17_0)
private theorem s8_18_0 : Checked 28 32 18444566 18444566 :=
  chunk (as:=[179400982, 225014038, 88174870, 110719254, 53571862, 199848214, 96563478, 68776214, 61960470, 40464662, 172060950, 161050902, 204566806, 48853270, 214003990, 85553430, 246509846, 157905174, 21066006, 177828118, 254898454, 266957078, 163672342, 135885078, 129069334, 107573526, 239169814, 228159766, 3240214, 115962134, 12677398, 18444566]) (by decide +kernel)
private theorem c8_18 : Stop 18 (MarkerBand.band[8]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s8_18_0)
private theorem s8_19_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c8_19 : Stop 19 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_19_0)
private theorem s8_20_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c8_20 : Stop 20 (MarkerBand.band[8]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_20_0)
private theorem s8_21_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c8_21 : Stop 21 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_21_0)
private theorem s8_22_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c8_22 : Stop 22 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_22_0)
private theorem s8_23_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c8_23 : Stop 23 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_23_0)
private theorem s8_24_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c8_24 : Stop 24 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_24_0)
private theorem s8_25_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c8_25 : Stop 25 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_25_0)
private theorem s8_26_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c8_26 : Stop 26 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_26_0)
private theorem s8_27_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c8_27 : Stop 27 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_27_0)
private theorem s8_28_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c8_28 : Stop 28 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_28_0)
private theorem s8_29_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c8_29 : Stop 29 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_29_0)
private theorem s8_30_0 : Checked 34 4 6760001814 6760001814 :=
  chunk (as:=[4612518166, 2465034518, 317550870, 6760001814]) (by decide +kernel)
private theorem c8_30 : Stop 30 (MarkerBand.band[8]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s8_30_0)
private theorem s8_31_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c8_31 : Stop 31 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_31_0)
private theorem s8_32_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c8_32 : Stop 32 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_32_0)
private theorem s8_33_0 : Checked 34 1 1391292694 1391292694 :=
  chunk (as:=[1391292694]) (by decide +kernel)
private theorem c8_33 : Stop 33 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_33_0)
private theorem s8_34_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c8_34 : Stop 34 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_34_0)
private theorem s8_35_0 : Checked 40 4 216139657494 216139657494 :=
  chunk (as:=[628456517910, 1040773378326, 353578610966, 216139657494]) (by decide +kernel)
private theorem c8_35 : Stop 35 (MarkerBand.band[8]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s8_35_0)
private theorem s8_36_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c8_36 : Stop 36 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_36_0)
private theorem s8_37_0 : Checked 38 1 9981227286 9981227286 :=
  chunk (as:=[9981227286]) (by decide +kernel)
private theorem c8_37 : Stop 37 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_37_0)
private theorem s8_38_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c8_38 : Stop 38 (MarkerBand.band[8]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_38_0)
private theorem s8_39_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c8_39 : Stop 39 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_39_0)
private theorem s8_40_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c8_40 : Stop 40 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_40_0)
private theorem s8_41_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c8_41 : Stop 41 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_41_0)
private theorem s8_42_0 : Checked 47 4 30383989944598 30383989944598 :=
  chunk (as:=[74364455055638, 12791803900182, 91956641100054, 30383989944598]) (by decide +kernel)
private theorem c8_42 : Stop 42 (MarkerBand.band[8]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s8_42_0)
private theorem s8_43_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c8_43 : Stop 43 (MarkerBand.band[8]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_43_0)
private theorem s8_44_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c8_44 : Stop 44 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_44_0)
private theorem s8_45_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c8_45 : Stop 45 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_45_0)
private theorem s8_46_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c8_46 : Stop 46 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_46_0)
private theorem s8_47_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c8_47 : Stop 47 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_47_0)
private theorem s8_48_0 : Checked 53 4 1961126408319254 1961126408319254 :=
  chunk (as:=[3649976268583190, 835226501476630, 2524076361740566, 1961126408319254]) (by decide +kernel)
private theorem c8_48 : Stop 48 (MarkerBand.band[8]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s8_48_0)
private theorem s8_49_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c8_49 : Stop 49 (MarkerBand.band[8]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_49_0)
private theorem s8_50_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c8_50 : Stop 50 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_50_0)
private theorem s8_51_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c8_51 : Stop 51 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_51_0)
private theorem s8_52_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c8_52 : Stop 52 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_52_0)
private theorem s8_53_0 : Checked 59 4 57974646773739798 57974646773739798 :=
  chunk (as:=[382233819944415510, 418262616963379478, 21945849754775830, 57974646773739798]) (by decide +kernel)
private theorem c8_53 : Stop 53 (MarkerBand.band[8]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s8_53_0)
private theorem s8_54_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c8_54 : Stop 54 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_54_0)
private theorem s8_55_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c8_55 : Stop 55 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_55_0)
private theorem s8_56_0 : Checked 57 1 3931451245293846 3931451245293846 :=
  chunk (as:=[3931451245293846]) (by decide +kernel)
private theorem c8_56 : Stop 56 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_56_0)
private theorem s8_57_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c8_57 : Stop 57 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_57_0)
private theorem s8_58_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c8_58 : Stop 58 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_58_0)
private theorem s8_59_0 : Checked 68 16 40428241706522865942 40428241706522865942 :=
  chunk (as:=[98074316936865214742, 137273648093498011926, 56569142771018723606, 224895682443618382102, 134967805084284317974, 26593183651240702230, 93462630918437826838, 114215218001361072406, 171861293231703421206, 211060624388336218390, 130356119065856930070, 3534753559103762710, 61180828789446111510, 100380159946078908694, 167249607213276033302, 40428241706522865942]) (by decide +kernel)
private theorem c8_59 : Stop 59 (MarkerBand.band[8]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s8_59_0)
private theorem s8_60_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c8_60 : Stop 60 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_60_0)
private theorem s8_61_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c8_61 : Stop 61 (MarkerBand.band[8]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_61_0)
private theorem s8_62_0 : Checked 63 1 75989045283221782 75989045283221782 :=
  chunk (as:=[75989045283221782]) (by decide +kernel)
private theorem c8_62 : Stop 62 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_62_0)
private theorem s8_63_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c8_63 : Stop 63 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_63_0)
private theorem s8_64_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c8_64 : Stop 64 (MarkerBand.band[8]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_64_0)
private theorem s8_65_0 : Checked 66 1 4687675063710609686 4687675063710609686 :=
  chunk (as:=[4687675063710609686]) (by decide +kernel)
private theorem c8_65 : Stop 65 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_65_0)
private theorem s8_66_0 : Checked 81 32 836343170488907361775894 307438124407507097841942 :=
  chunk (as:=[211957777081986458677526, 2181922470201576894853398, 1883970659923020217151766, 2326249795834280426696982, 1711309135393098814026006, 1674268073293090034381078, 989082211419222449156374, 803286605108819845280022, 396130069913902622011670, 1194947875281821045190934, 2379819140624332964589846, 272020375785984758739222, 2320494411683283046592790, 961190734379773607112982, 1636046419572363843432726, 1006348363872214589468950, 1515330926354008537657622, 2238590867996012637417750, 1789523330265627312877846, 1249550237740001317974294, 1654640737598663071461654, 370894924021067955400982, 1083529541076615353430294, 784397139177341264425238, 2077292537815496318087446, 2196089569650185830494486, 887551332037525077061910, 2066519639276449939943702, 2301604945751804465738006, 2340121747377710009512214, 483788997752170411290902, 307438124407507097841942]) (by decide +kernel)
private theorem s8_66_1 : Checked 81 32 307438124407507097841942 1743037535199879242805526 :=
  chunk (as:=[136399913356072135258390, 292975877053718809374998, 2261759978552591834247446, 2401807659560194750116118, 2240214181474499077959958, 389784389952546536255766, 1366871530048794066252054, 2390001743353020637081878, 925035115995302885945622, 666042829200420781256982, 793104002380132172787990, 2160966968933842844217622, 1489357910698225488982294, 1187864325557516577370390, 1560488555846449520013590, 779674772694471619211542, 986425880272608273723670, 1709685821914612373483798, 1562849739087884342620438, 418413736754943760363798, 1125735691517262807527702, 597568515198810925658390, 1914666042061672911040790, 859955002903255587844374, 1850618946637753347830038, 4911521598670451339542, 1265340650667096694157590, 2142077503002364263362838, 2377162809477718789157142, 904522336585337864548630, 1466041226189056615739670, 1743037535199879242805526]) (by decide +kernel)
private theorem s8_66_2 : Checked 81 32 1743037535199879242805526 609669579311164391518486 :=
  chunk (as:=[1118652141792958339707158, 670765195683290426470678, 977276295212048336122134, 815092521315993958314262, 2013540590296756107702550, 1976499528196747328057622, 686850756515565155479830, 501055150205162551603478, 1302824434624874503041302, 1497179330185478338867478, 868661866106046496207126, 1783177650304271227121942, 2018262956779625752916246, 54496369668801726083350, 1938277874476021137109270, 1308579818775871883145494, 1213099471450351243981078, 122970683670411581681942, 882828965554655431848214, 342855873029029436944662, 143483463080376603078934, 1882052198539354423783702, 781298086172958059753750, 1691091503888313145454870, 1170598173104524437057814, 684932295131899362111766, 585319877133867783385366, 1159825274565478058914070, 185984761426203410002198, 828964472859423541129494, 1994946272270456879673622, 609669579311164391518486]) (by decide +kernel)
private theorem s8_66_3 : Checked 81 32 609669579311164391518486 836343170488907361775894 :=
  chunk (as:=[1043094278067044016288022, 595207331957376103051542, 146139794226990778511638, 1495113294849222869086486, 124593997148898022224150, 692015844856203829932310, 2273565894759765947281686, 2087770288449363343405334, 622803661091645592269078, 2177200103718707249639702, 1699798367091104053817622, 649809694415556375834902, 1187126455794568195305750, 2094558690268488458400022, 1258257100942792226337046, 477443317790814325534998, 1893120244983580154753302, 1407454367010955079807254, 51692464569597874237718, 116182281851286466687254, 1427967146420920101204246, 295337060295153631981846, 403508767543386442658070, 1162186457806912881520918, 943924581926781466800406, 1516068796116956919722262, 2172035015378068575187222, 26457318676763207627030, 866005534959432320774422, 1206753791488995158225174, 559346861478084734710038, 836343170488907361775894]) (by decide +kernel)
private theorem c8_66 : Stop 66 (MarkerBand.band[8]!) :=
  stop (d:=15) (n:=128) (by decide) (close (by decide) (by decide +kernel) (link (link s8_66_0 s8_66_1) (link s8_66_2 s8_66_3)))
private theorem s8_67_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c8_67 : Stop 67 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_67_0)
private theorem s8_68_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c8_68 : Stop 68 (MarkerBand.band[8]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_68_0)
private theorem s8_69_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c8_69 : Stop 69 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_69_0)
private theorem s8_70_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c8_70 : Stop 70 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_70_0)
private theorem s8_71_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c8_71 : Stop 71 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_71_0)
private theorem s8_72_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c8_72 : Stop 72 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_72_0)
private theorem s8_73_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c8_73 : Stop 73 (MarkerBand.band[8]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_73_0)
private theorem s8_74_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c8_74 : Stop 74 (MarkerBand.band[8]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_74_0)
private theorem s8_75_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c8_75 : Stop 75 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_75_0)
private theorem s8_76_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c8_76 : Stop 76 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_76_0)
private theorem s8_77_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c8_77 : Stop 77 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_77_0)
private theorem s8_78_0 : Checked 82 4 2082088691274660801507606 2082088691274660801507606 :=
  chunk (as:=[268699961852717039448342, 873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606]) (by decide +kernel)
private theorem c8_78 : Stop 78 (MarkerBand.band[8]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s8_78_0)
private theorem s8_79_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c8_79 : Stop 79 (MarkerBand.band[8]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_79_0)
private theorem s8_80_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c8_80 : Stop 80 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_80_0)
private theorem s8_81_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c8_81 : Stop 81 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_81_0)
private theorem s8_82_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c8_82 : Stop 82 (MarkerBand.band[8]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s8_82_0)
private theorem s8_83_0 : Checked 88 4 67061851495560978941964566 67061851495560978941964566 :=
  chunk (as:=[28376225267892845351366934, 299175608861569780485550358, 260489982633901646894952726, 67061851495560978941964566]) (by decide +kernel)
private theorem c8_83 : Stop 83 (MarkerBand.band[8]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s8_83_0)
private theorem s9_0_0 : Checked 4 4 3 3 :=
  chunk (as:=[1, 15, 13, 3]) (by decide +kernel)
private theorem c9_0 : Stop 0 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s9_0_0)
private theorem s9_1_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c9_1 : Stop 1 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_1_0)
private theorem s9_2_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c9_2 : Stop 2 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_2_0)
private theorem s9_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c9_3 : Stop 3 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_3_0)
private theorem s9_4_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c9_4 : Stop 4 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_4_0)
private theorem s9_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c9_5 : Stop 5 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_5_0)
private theorem s9_6_0 : Checked 10 4 214 214 :=
  chunk (as:=[854, 470, 598, 214]) (by decide +kernel)
private theorem c9_6 : Stop 6 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s9_6_0)
private theorem s9_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c9_7 : Stop 7 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_7_0)
private theorem s9_8_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c9_8 : Stop 8 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_8_0)
private theorem s9_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c9_9 : Stop 9 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_9_0)
private theorem s9_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c9_10 : Stop 10 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_10_0)
private theorem s9_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c9_11 : Stop 11 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_11_0)
private theorem s9_12_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c9_12 : Stop 12 (MarkerBand.band[9]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_12_0)
private theorem s9_13_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c9_13 : Stop 13 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_13_0)
private theorem s9_14_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c9_14 : Stop 14 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_14_0)
private theorem s9_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c9_15 : Stop 15 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_15_0)
private theorem s9_16_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c9_16 : Stop 16 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_16_0)
private theorem s9_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c9_17 : Stop 17 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_17_0)
private theorem s9_18_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c9_18 : Stop 18 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_18_0)
private theorem s9_19_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c9_19 : Stop 19 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_19_0)
private theorem s9_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c9_20 : Stop 20 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_20_0)
private theorem s9_21_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c9_21 : Stop 21 (MarkerBand.band[9]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_21_0)
private theorem s9_22_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c9_22 : Stop 22 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_22_0)
private theorem s9_23_0 : Checked 28 4 32338198 32338198 :=
  chunk (as:=[65892630, 233664790, 267219222, 32338198]) (by decide +kernel)
private theorem c9_23 : Stop 23 (MarkerBand.band[9]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s9_23_0)
private theorem s9_24_0 : Checked 28 4 65892630 65892630 :=
  chunk (as:=[233664790, 267219222, 32338198, 65892630]) (by decide +kernel)
private theorem c9_24 : Stop 24 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s9_24_0)
private theorem s9_25_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c9_25 : Stop 25 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_25_0)
private theorem s9_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c9_26 : Stop 26 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_26_0)
private theorem s9_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c9_27 : Stop 27 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_27_0)
private theorem s9_28_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c9_28 : Stop 28 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_28_0)
private theorem s9_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c9_29 : Stop 29 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_29_0)
private theorem s9_30_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c9_30 : Stop 30 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_30_0)
private theorem s9_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c9_31 : Stop 31 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_31_0)
private theorem s9_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c9_32 : Stop 32 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_32_0)
private theorem s9_33_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c9_33 : Stop 33 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_33_0)
private theorem s9_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c9_34 : Stop 34 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_34_0)
private theorem s9_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c9_35 : Stop 35 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_35_0)
private theorem s9_36_0 : Checked 40 4 216139657494 216139657494 :=
  chunk (as:=[628456517910, 1040773378326, 353578610966, 216139657494]) (by decide +kernel)
private theorem c9_36 : Stop 36 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s9_36_0)
private theorem s9_37_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c9_37 : Stop 37 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_37_0)
private theorem s9_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c9_38 : Stop 38 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_38_0)
private theorem s9_39_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c9_39 : Stop 39 (MarkerBand.band[9]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_39_0)
private theorem s9_40_0 : Checked 50 16 426208175943958 426208175943958 :=
  chunk (as:=[646110501499158, 866012827054358, 241490222477590, 848420641009942, 505373013143830, 162325385277718, 945177664254230, 707683152654614, 364635524788502, 21587896922390, 522965199188246, 566945664299286, 223898036433174, 443800361988374, 100752734122262, 426208175943958]) (by decide +kernel)
private theorem c9_40 : Stop 40 (MarkerBand.band[9]!) :=
  stop (d:=10) (n:=16) (by decide) (close (by decide) (by decide +kernel) s9_40_0)
private theorem s9_41_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c9_41 : Stop 41 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_41_0)
private theorem s9_42_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c9_42 : Stop 42 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_42_0)
private theorem s9_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c9_43 : Stop 43 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_43_0)
private theorem s9_44_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c9_44 : Stop 44 (MarkerBand.band[9]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_44_0)
private theorem s9_45_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c9_45 : Stop 45 (MarkerBand.band[9]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_45_0)
private theorem s9_46_0 : Checked 52 4 272276548055318 272276548055318 :=
  chunk (as:=[4212926222004502, 1398176454897942, 3087026315161878, 272276548055318]) (by decide +kernel)
private theorem c9_46 : Stop 46 (MarkerBand.band[9]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s9_46_0)
private theorem s9_47_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c9_47 : Stop 47 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_47_0)
private theorem s9_48_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c9_48 : Stop 48 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_48_0)
private theorem s9_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c9_49 : Stop 49 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_49_0)
private theorem s9_50_0 : Checked 57 1 3931451245293846 3931451245293846 :=
  chunk (as:=[3931451245293846]) (by decide +kernel)
private theorem c9_50 : Stop 50 (MarkerBand.band[9]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_50_0)
private theorem s9_51_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c9_51 : Stop 51 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_51_0)
private theorem s9_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c9_52 : Stop 52 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_52_0)
private theorem s9_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c9_53 : Stop 53 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_53_0)
private theorem s9_54_0 : Checked 59 4 57974646773739798 57974646773739798 :=
  chunk (as:=[382233819944415510, 418262616963379478, 21945849754775830, 57974646773739798]) (by decide +kernel)
private theorem c9_54 : Stop 54 (MarkerBand.band[9]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s9_54_0)
private theorem s9_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c9_55 : Stop 55 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_55_0)
private theorem s9_56_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c9_56 : Stop 56 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_56_0)
private theorem s9_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c9_57 : Stop 57 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_57_0)
private theorem s9_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c9_58 : Stop 58 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_58_0)
private theorem s9_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c9_59 : Stop 59 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_59_0)
private theorem s9_60_0 : Checked 70 32 446256611328133001494 446256611328133001494 :=
  chunk (as:=[208754781379122524438, 838249922894460973334, 314823559802952446230, 483150099475552104726, 1131091985064600105238, 875143411041880076566, 1089586810898753614102, 372469635033294795030, 1167985473212019208470, 174167136240917115158, 831332393866819891478, 261789170591037485334, 24287340642027008278, 948930387336718283030, 573077976834886168854, 741404516507485827350, 1094198496917181002006, 1133397828073813799190, 19675654623599620374, 778298004654904930582, 835944079885247279382, 579995505862527250710, 204143095360695136534, 667617540212647620886, 872837568032666382614, 469315041420269941014, 536184488687467065622, 556937075770390311190, 319435245821379834134, 653782482157365457174, 868225882014238994710, 446256611328133001494]) (by decide +kernel)
private theorem c9_60 : Stop 60 (MarkerBand.band[9]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s9_60_0)
private theorem s9_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c9_61 : Stop 61 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_61_0)
private theorem s9_62_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c9_62 : Stop 62 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_62_0)
private theorem s9_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c9_63 : Stop 63 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_63_0)
private theorem s9_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c9_64 : Stop 64 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_64_0)
private theorem s9_65_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c9_65 : Stop 65 (MarkerBand.band[9]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_65_0)
private theorem s9_66_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c9_66 : Stop 66 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_66_0)
private theorem s9_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c9_67 : Stop 67 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_67_0)
private theorem s9_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c9_68 : Stop 68 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_68_0)
private theorem s9_69_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c9_69 : Stop 69 (MarkerBand.band[9]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_69_0)
private theorem s9_70_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c9_70 : Stop 70 (MarkerBand.band[9]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_70_0)
private theorem s9_71_0 : Checked 76 4 8969805294886552695062 8969805294886552695062 :=
  chunk (as:=[56193470123583004832022, 65638203089322295259414, 37304004192104423977238, 8969805294886552695062]) (by decide +kernel)
private theorem c9_71 : Stop 71 (MarkerBand.band[9]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s9_71_0)
private theorem s9_72_0 : Checked 80 16 622877448067940430475542 622877448067940430475542 :=
  chunk (as:=[1010111499663251337998614, 226198663506890232525078, 46748737157843714404630, 169530265712454489960726, 254532862404108103807254, 981777300766033466716438, 802327374416986948595990, 925108902971597724152086, 103417134952279456968982, 1132893028217862113554710, 348980192061501008081174, 1076224630423426370990358, 556764317307765397483798, 679545845862376173039894, 500095919513329654919446, 622877448067940430475542]) (by decide +kernel)
private theorem c9_72 : Stop 72 (MarkerBand.band[9]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s9_72_0)
private theorem s9_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c9_73 : Stop 73 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_73_0)
private theorem s9_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c9_74 : Stop 74 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_74_0)
private theorem s9_75_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c9_75 : Stop 75 (MarkerBand.band[9]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_75_0)
private theorem s9_76_0 : Checked 82 4 268699961852717039448342 268699961852717039448342 :=
  chunk (as:=[873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606, 268699961852717039448342]) (by decide +kernel)
private theorem c9_76 : Stop 76 (MarkerBand.band[9]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s9_76_0)
private theorem s9_77_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c9_77 : Stop 77 (MarkerBand.band[9]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_77_0)
private theorem s9_78_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c9_78 : Stop 78 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_78_0)
private theorem s9_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c9_79 : Stop 79 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_79_0)
private theorem s9_80_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c9_80 : Stop 80 (MarkerBand.band[9]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_80_0)
private theorem s9_81_0 : Checked 86 1 9033412154058778556068118 9033412154058778556068118 :=
  chunk (as:=[9033412154058778556068118]) (by decide +kernel)
private theorem c9_81 : Stop 81 (MarkerBand.band[9]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_81_0)
private theorem s9_82_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c9_82 : Stop 82 (MarkerBand.band[9]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_82_0)
private theorem s9_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c9_83 : Stop 83 (MarkerBand.band[9]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s9_83_0)
private theorem s10_0_0 : Checked 4 4 3 3 :=
  chunk (as:=[1, 15, 13, 3]) (by decide +kernel)
private theorem c10_0 : Stop 0 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_0_0)
private theorem s10_1_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c10_1 : Stop 1 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_1_0)
private theorem s10_2_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c10_2 : Stop 2 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_2_0)
private theorem s10_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c10_3 : Stop 3 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_3_0)
private theorem s10_4_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c10_4 : Stop 4 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_4_0)
private theorem s10_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c10_5 : Stop 5 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_5_0)
private theorem s10_6_0 : Checked 10 4 214 214 :=
  chunk (as:=[854, 470, 598, 214]) (by decide +kernel)
private theorem c10_6 : Stop 6 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_6_0)
private theorem s10_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c10_7 : Stop 7 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_7_0)
private theorem s10_8_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c10_8 : Stop 8 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_8_0)
private theorem s10_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c10_9 : Stop 9 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_9_0)
private theorem s10_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c10_10 : Stop 10 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_10_0)
private theorem s10_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c10_11 : Stop 11 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_11_0)
private theorem s10_12_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c10_12 : Stop 12 (MarkerBand.band[10]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_12_0)
private theorem s10_13_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c10_13 : Stop 13 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_13_0)
private theorem s10_14_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c10_14 : Stop 14 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_14_0)
private theorem s10_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c10_15 : Stop 15 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_15_0)
private theorem s10_16_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c10_16 : Stop 16 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_16_0)
private theorem s10_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c10_17 : Stop 17 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_17_0)
private theorem s10_18_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c10_18 : Stop 18 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_18_0)
private theorem s10_19_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c10_19 : Stop 19 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_19_0)
private theorem s10_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c10_20 : Stop 20 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_20_0)
private theorem s10_21_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c10_21 : Stop 21 (MarkerBand.band[10]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_21_0)
private theorem s10_22_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c10_22 : Stop 22 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_22_0)
private theorem s10_23_0 : Checked 28 4 32338198 32338198 :=
  chunk (as:=[65892630, 233664790, 267219222, 32338198]) (by decide +kernel)
private theorem c10_23 : Stop 23 (MarkerBand.band[10]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_23_0)
private theorem s10_24_0 : Checked 28 4 65892630 65892630 :=
  chunk (as:=[233664790, 267219222, 32338198, 65892630]) (by decide +kernel)
private theorem c10_24 : Stop 24 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_24_0)
private theorem s10_25_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c10_25 : Stop 25 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_25_0)
private theorem s10_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c10_26 : Stop 26 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_26_0)
private theorem s10_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c10_27 : Stop 27 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_27_0)
private theorem s10_28_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c10_28 : Stop 28 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_28_0)
private theorem s10_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c10_29 : Stop 29 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_29_0)
private theorem s10_30_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c10_30 : Stop 30 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_30_0)
private theorem s10_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c10_31 : Stop 31 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_31_0)
private theorem s10_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c10_32 : Stop 32 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_32_0)
private theorem s10_33_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c10_33 : Stop 33 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_33_0)
private theorem s10_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c10_34 : Stop 34 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_34_0)
private theorem s10_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c10_35 : Stop 35 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_35_0)
private theorem s10_36_0 : Checked 40 4 216139657494 216139657494 :=
  chunk (as:=[628456517910, 1040773378326, 353578610966, 216139657494]) (by decide +kernel)
private theorem c10_36 : Stop 36 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_36_0)
private theorem s10_37_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c10_37 : Stop 37 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_37_0)
private theorem s10_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c10_38 : Stop 38 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_38_0)
private theorem s10_39_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c10_39 : Stop 39 (MarkerBand.band[10]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_39_0)
private theorem s10_40_0 : Checked 47 4 74364455055638 74364455055638 :=
  chunk (as:=[12791803900182, 91956641100054, 30383989944598, 74364455055638]) (by decide +kernel)
private theorem c10_40 : Stop 40 (MarkerBand.band[10]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_40_0)
private theorem s10_41_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c10_41 : Stop 41 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_41_0)
private theorem s10_42_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c10_42 : Stop 42 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_42_0)
private theorem s10_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c10_43 : Stop 43 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_43_0)
private theorem s10_44_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c10_44 : Stop 44 (MarkerBand.band[10]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_44_0)
private theorem s10_45_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c10_45 : Stop 45 (MarkerBand.band[10]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_45_0)
private theorem s10_46_0 : Checked 52 4 272276548055318 272276548055318 :=
  chunk (as:=[4212926222004502, 1398176454897942, 3087026315161878, 272276548055318]) (by decide +kernel)
private theorem c10_46 : Stop 46 (MarkerBand.band[10]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_46_0)
private theorem s10_47_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c10_47 : Stop 47 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_47_0)
private theorem s10_48_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c10_48 : Stop 48 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_48_0)
private theorem s10_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c10_49 : Stop 49 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_49_0)
private theorem s10_50_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c10_50 : Stop 50 (MarkerBand.band[10]!) :=
  stop (d:=10) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_50_0)
private theorem s10_51_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c10_51 : Stop 51 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_51_0)
private theorem s10_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c10_52 : Stop 52 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_52_0)
private theorem s10_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c10_53 : Stop 53 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_53_0)
private theorem s10_54_0 : Checked 59 4 57974646773739798 57974646773739798 :=
  chunk (as:=[382233819944415510, 418262616963379478, 21945849754775830, 57974646773739798]) (by decide +kernel)
private theorem c10_54 : Stop 54 (MarkerBand.band[10]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_54_0)
private theorem s10_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c10_55 : Stop 55 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_55_0)
private theorem s10_56_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c10_56 : Stop 56 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_56_0)
private theorem s10_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c10_57 : Stop 57 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_57_0)
private theorem s10_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c10_58 : Stop 58 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_58_0)
private theorem s10_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c10_59 : Stop 59 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_59_0)
private theorem s10_60_0 : Checked 70 32 667617540212647620886 667617540212647620886 :=
  chunk (as:=[872837568032666382614, 469315041420269941014, 536184488687467065622, 556937075770390311190, 319435245821379834134, 653782482157365457174, 868225882014238994710, 446256611328133001494, 208754781379122524438, 838249922894460973334, 314823559802952446230, 483150099475552104726, 1131091985064600105238, 875143411041880076566, 1089586810898753614102, 372469635033294795030, 1167985473212019208470, 174167136240917115158, 831332393866819891478, 261789170591037485334, 24287340642027008278, 948930387336718283030, 573077976834886168854, 741404516507485827350, 1094198496917181002006, 1133397828073813799190, 19675654623599620374, 778298004654904930582, 835944079885247279382, 579995505862527250710, 204143095360695136534, 667617540212647620886]) (by decide +kernel)
private theorem c10_60 : Stop 60 (MarkerBand.band[10]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s10_60_0)
private theorem s10_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c10_61 : Stop 61 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_61_0)
private theorem s10_62_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c10_62 : Stop 62 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_62_0)
private theorem s10_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c10_63 : Stop 63 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_63_0)
private theorem s10_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c10_64 : Stop 64 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_64_0)
private theorem s10_65_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c10_65 : Stop 65 (MarkerBand.band[10]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_65_0)
private theorem s10_66_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c10_66 : Stop 66 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_66_0)
private theorem s10_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c10_67 : Stop 67 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_67_0)
private theorem s10_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c10_68 : Stop 68 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_68_0)
private theorem s10_69_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c10_69 : Stop 69 (MarkerBand.band[10]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_69_0)
private theorem s10_70_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c10_70 : Stop 70 (MarkerBand.band[10]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_70_0)
private theorem s10_71_0 : Checked 76 4 8969805294886552695062 8969805294886552695062 :=
  chunk (as:=[56193470123583004832022, 65638203089322295259414, 37304004192104423977238, 8969805294886552695062]) (by decide +kernel)
private theorem c10_71 : Stop 71 (MarkerBand.band[10]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_71_0)
private theorem s10_72_0 : Checked 87 32 99452563201563875462705430 26917014024686124980334870 :=
  chunk (as:=[57527393566647165255512342, 82735385852205331406221590, 135144209079092653987819798, 117737566223235141730136342, 108755625172817076533686550, 85908816128693732989825302, 77266885465042282248761622, 88269999370128555596673302, 93492936700182383203021078, 101171504601328426320490774, 18785098941184595922350358, 116830871858524169849106710, 39544621999879556281757974, 24555830783251302373486870, 5033567743068189060067606, 122422153774241829782122774, 12797138240905885791383830, 110540679703341802424463638, 39639069329536949186031894, 56082349422889053820121366, 64025369847075797069558038, 26671450967576903429222678, 129250695708471336761127190, 118493144860494284964327702, 116462527272860337522438422, 8084216491001979868115222, 128797348526115850820612374, 151889720627348415915585814, 115706948635601194288247062, 69286086108992581837615382, 98120855853394635512443158, 26917014024686124980334870]) (by decide +kernel)
private theorem s10_72_1 : Checked 87 32 26917014024686124980334870 118795376315397942258004246 :=
  chunk (as:=[4334657503603481568440598, 106913902244497914900345110, 130308505800634137288995094, 25859203932523324452466966, 94248515337441526437212438, 100415925964069283086299414, 24074149401998598561689878, 64091482977835972102549782, 108000046535557933299495190, 57650175095201776031068438, 42963615333477179416473878, 63638135795480486162034966, 25037512164504006185283862, 77748566846294986060558614, 96911930033780006337736982, 69229417711198146095051030, 133689720202368803262001430, 28333723969547018544443670, 141188838177165799861350678, 80260865815181637314244886, 20504040340949146780135702, 2492934575284319935099158, 95400772759261719869354262, 16943376012865434289008918, 92284010880567754028314902, 32262732883294563362238742, 56261799349238100338241814, 98696984564304732228514070, 4485773231055310215278870, 103136009058202198729388310, 112627965688770185608917270, 118795376315397942258004246]) (by decide +kernel)
private theorem s10_72_2 : Checked 87 32 118795376315397942258004246 46259827138520191775633686 :=
  chunk (as:=[115555832908149365641408790, 63392572738371264610922774, 154487022192926720783118614, 59709126881732941344239894, 89412812058983009738387734, 105251629242527799785124118, 57924072351208215453462806, 146298438711630755982569750, 151521376041684583588917526, 81828691487494359525191958, 154184790738023063489442070, 136173684972358236644405526, 136258687569049890258252054, 82584270124753502759383318, 140433259539906656627159318, 64393714432739629396226326, 32139951354739952586682646, 129883492817175869219762454, 136353134898707283162525974, 75425162536723120615420182, 83368182960909863864856854, 123385516536747237405716758, 109907882594637269965828374, 21779079291323950987833622, 135805340386694404317737238, 104798282060172313844609302, 70768909184613650434715926, 16490028830509948348494102, 57678509294098993902350614, 127314525450494782223511830, 117463668967228702307741974, 46259827138520191775633686]) (by decide +kernel)
private theorem s10_72_3 : Checked 87 32 46259827138520191775633686 99452563201563875462705430 :=
  chunk (as:=[139734349300441949135532310, 126256715358331981695643926, 33594440231463803312501014, 83887643274025524838363414, 74905702223607459641913622, 42387486622567082700402966, 43416962515832665356988694, 44748669864001905307250966, 49971607194055732913598742, 76992988209035842826367254, 100992054674979379802370326, 44295322681646419366736150, 44380325278338072980582678, 58405753732460919265259798, 197864464609672361242902, 127257857052700346480947478, 114346907088534736466702614, 8990910855712951749144854, 5789146380327332294258966, 99603678929015704109543702, 117218105910119480756629782, 137892626372122787502190870, 37372333417759519483457814, 74971815354367634674905366, 34255571539065553642418454, 128976798452464897338732822, 75604612463072167133540630, 40668545222802531842617622, 23828586344889377010577686, 45107569716699998343491862, 15913900119599851632423190, 99452563201563875462705430]) (by decide +kernel)
private theorem c10_72 : Stop 72 (MarkerBand.band[10]!) :=
  stop (d:=15) (n:=128) (by decide) (close (by decide) (by decide +kernel) (link (link s10_72_0 s10_72_1) (link s10_72_2 s10_72_3)))
private theorem s10_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c10_73 : Stop 73 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_73_0)
private theorem s10_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c10_74 : Stop 74 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_74_0)
private theorem s10_75_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c10_75 : Stop 75 (MarkerBand.band[10]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_75_0)
private theorem s10_76_0 : Checked 82 4 268699961852717039448342 268699961852717039448342 :=
  chunk (as:=[873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606, 268699961852717039448342]) (by decide +kernel)
private theorem c10_76 : Stop 76 (MarkerBand.band[10]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s10_76_0)
private theorem s10_77_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c10_77 : Stop 77 (MarkerBand.band[10]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_77_0)
private theorem s10_78_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c10_78 : Stop 78 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_78_0)
private theorem s10_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c10_79 : Stop 79 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_79_0)
private theorem s10_80_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c10_80 : Stop 80 (MarkerBand.band[10]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_80_0)
private theorem s10_81_0 : Checked 86 1 9033412154058778556068118 9033412154058778556068118 :=
  chunk (as:=[9033412154058778556068118]) (by decide +kernel)
private theorem c10_81 : Stop 81 (MarkerBand.band[10]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_81_0)
private theorem s10_82_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c10_82 : Stop 82 (MarkerBand.band[10]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_82_0)
private theorem s10_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c10_83 : Stop 83 (MarkerBand.band[10]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s10_83_0)
private theorem s11_0_0 : Checked 8 16 169 169 :=
  chunk (as:=[183, 165, 171, 73, 23, 133, 11, 233, 247, 101, 107, 137, 215, 197, 75, 169]) (by decide +kernel)
private theorem c11_0 : Stop 0 (MarkerBand.band[11]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s11_0_0)
private theorem s11_1_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c11_1 : Stop 1 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_1_0)
private theorem s11_2_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c11_2 : Stop 2 (MarkerBand.band[11]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_2_0)
private theorem s11_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c11_3 : Stop 3 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_3_0)
private theorem s11_4_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c11_4 : Stop 4 (MarkerBand.band[11]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_4_0)
private theorem s11_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c11_5 : Stop 5 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_5_0)
private theorem s11_6_0 : Checked 10 4 598 598 :=
  chunk (as:=[214, 854, 470, 598]) (by decide +kernel)
private theorem c11_6 : Stop 6 (MarkerBand.band[11]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_6_0)
private theorem s11_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c11_7 : Stop 7 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_7_0)
private theorem s11_8_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c11_8 : Stop 8 (MarkerBand.band[11]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_8_0)
private theorem s11_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c11_9 : Stop 9 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_9_0)
private theorem s11_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c11_10 : Stop 10 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_10_0)
private theorem s11_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c11_11 : Stop 11 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_11_0)
private theorem s11_12_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c11_12 : Stop 12 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_12_0)
private theorem s11_13_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c11_13 : Stop 13 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_13_0)
private theorem s11_14_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c11_14 : Stop 14 (MarkerBand.band[11]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_14_0)
private theorem s11_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c11_15 : Stop 15 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_15_0)
private theorem s11_16_0 : Checked 23 4 2715926 2715926 :=
  chunk (as:=[94486, 5861654, 7434518, 2715926]) (by decide +kernel)
private theorem c11_16 : Stop 16 (MarkerBand.band[11]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_16_0)
private theorem s11_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c11_17 : Stop 17 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_17_0)
private theorem s11_18_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c11_18 : Stop 18 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_18_0)
private theorem s11_19_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c11_19 : Stop 19 (MarkerBand.band[11]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_19_0)
private theorem s11_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c11_20 : Stop 20 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_20_0)
private theorem s11_21_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c11_21 : Stop 21 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_21_0)
private theorem s11_22_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c11_22 : Stop 22 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_22_0)
private theorem s11_23_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c11_23 : Stop 23 (MarkerBand.band[11]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_23_0)
private theorem s11_24_0 : Checked 29 4 166555926 166555926 :=
  chunk (as:=[200110358, 99447062, 133001494, 166555926]) (by decide +kernel)
private theorem c11_24 : Stop 24 (MarkerBand.band[11]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_24_0)
private theorem s11_25_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c11_25 : Stop 25 (MarkerBand.band[11]!) :=
  stop (d:=8) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_25_0)
private theorem s11_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c11_26 : Stop 26 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_26_0)
private theorem s11_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c11_27 : Stop 27 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_27_0)
private theorem s11_28_0 : Checked 35 4 11054969110 11054969110 :=
  chunk (as:=[8907485462, 32529805590, 13202452758, 11054969110]) (by decide +kernel)
private theorem c11_28 : Stop 28 (MarkerBand.band[11]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_28_0)
private theorem s11_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c11_29 : Stop 29 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_29_0)
private theorem s11_30_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c11_30 : Stop 30 (MarkerBand.band[11]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_30_0)
private theorem s11_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c11_31 : Stop 31 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_31_0)
private theorem s11_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c11_32 : Stop 32 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_32_0)
private theorem s11_33_0 : Checked 40 4 353578610966 353578610966 :=
  chunk (as:=[216139657494, 628456517910, 1040773378326, 353578610966]) (by decide +kernel)
private theorem c11_33 : Stop 33 (MarkerBand.band[11]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_33_0)
private theorem s11_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c11_34 : Stop 34 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_34_0)
private theorem s11_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c11_35 : Stop 35 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_35_0)
private theorem s11_36_0 : Checked 40 4 628456517910 628456517910 :=
  chunk (as:=[1040773378326, 353578610966, 216139657494, 628456517910]) (by decide +kernel)
private theorem c11_36 : Stop 36 (MarkerBand.band[11]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_36_0)
private theorem s11_37_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c11_37 : Stop 37 (MarkerBand.band[11]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_37_0)
private theorem s11_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c11_38 : Stop 38 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_38_0)
private theorem s11_39_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c11_39 : Stop 39 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_39_0)
private theorem s11_40_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c11_40 : Stop 40 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_40_0)
private theorem s11_41_0 : Checked 47 4 91956641100054 91956641100054 :=
  chunk (as:=[30383989944598, 74364455055638, 12791803900182, 91956641100054]) (by decide +kernel)
private theorem c11_41 : Stop 41 (MarkerBand.band[11]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_41_0)
private theorem s11_42_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c11_42 : Stop 42 (MarkerBand.band[11]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_42_0)
private theorem s11_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c11_43 : Stop 43 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_43_0)
private theorem s11_44_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c11_44 : Stop 44 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_44_0)
private theorem s11_45_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c11_45 : Stop 45 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_45_0)
private theorem s11_46_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c11_46 : Stop 46 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_46_0)
private theorem s11_47_0 : Checked 52 4 1398176454897942 1398176454897942 :=
  chunk (as:=[3087026315161878, 272276548055318, 4212926222004502, 1398176454897942]) (by decide +kernel)
private theorem c11_47 : Stop 47 (MarkerBand.band[11]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_47_0)
private theorem s11_48_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c11_48 : Stop 48 (MarkerBand.band[11]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_48_0)
private theorem s11_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c11_49 : Stop 49 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_49_0)
private theorem s11_50_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c11_50 : Stop 50 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_50_0)
private theorem s11_51_0 : Checked 59 4 382233819944415510 382233819944415510 :=
  chunk (as:=[418262616963379478, 21945849754775830, 57974646773739798, 382233819944415510]) (by decide +kernel)
private theorem c11_51 : Stop 51 (MarkerBand.band[11]!) :=
  stop (d:=8) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_51_0)
private theorem s11_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c11_52 : Stop 52 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_52_0)
private theorem s11_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c11_53 : Stop 53 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_53_0)
private theorem s11_54_0 : Checked 58 4 166061037830631702 166061037830631702 :=
  chunk (as:=[202089834849595670, 238118631868559638, 274147428887523606, 166061037830631702]) (by decide +kernel)
private theorem c11_54 : Stop 54 (MarkerBand.band[11]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_54_0)
private theorem s11_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c11_55 : Stop 55 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_55_0)
private theorem s11_56_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c11_56 : Stop 56 (MarkerBand.band[11]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_56_0)
private theorem s11_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c11_57 : Stop 57 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_57_0)
private theorem s11_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c11_58 : Stop 58 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_58_0)
private theorem s11_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c11_59 : Stop 59 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_59_0)
private theorem s11_60_0 : Checked 64 4 10452282586744844566 10452282586744844566 :=
  chunk (as:=[12758125595958538518, 15063968605172232470, 17369811614385926422, 10452282586744844566]) (by decide +kernel)
private theorem c11_60 : Stop 60 (MarkerBand.band[11]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_60_0)
private theorem s11_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c11_61 : Stop 61 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_61_0)
private theorem s11_62_0 : Checked 70 4 779450926159511777558 779450926159511777558 :=
  chunk (as:=[336729068390482538774, 1074598831338864603414, 41581163211129712918, 779450926159511777558]) (by decide +kernel)
private theorem c11_62 : Stop 62 (MarkerBand.band[11]!) :=
  stop (d:=8) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_62_0)
private theorem s11_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c11_63 : Stop 63 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_63_0)
private theorem s11_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c11_64 : Stop 64 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_64_0)
private theorem s11_65_0 : Checked 70 4 336729068390482538774 336729068390482538774 :=
  chunk (as:=[1074598831338864603414, 41581163211129712918, 779450926159511777558, 336729068390482538774]) (by decide +kernel)
private theorem c11_65 : Stop 65 (MarkerBand.band[11]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_65_0)
private theorem s11_66_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c11_66 : Stop 66 (MarkerBand.band[11]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_66_0)
private theorem s11_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c11_67 : Stop 67 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_67_0)
private theorem s11_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c11_68 : Stop 68 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_68_0)
private theorem s11_69_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c11_69 : Stop 69 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_69_0)
private theorem s11_70_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c11_70 : Stop 70 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_70_0)
private theorem s11_71_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c11_71 : Stop 71 (MarkerBand.band[11]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_71_0)
private theorem s11_72_0 : Checked 80 16 802327374416986948595990 802327374416986948595990 :=
  chunk (as:=[925108902971597724152086, 103417134952279456968982, 1132893028217862113554710, 348980192061501008081174, 1076224630423426370990358, 556764317307765397483798, 679545845862376173039894, 500095919513329654919446, 622877448067940430475542, 1010111499663251337998614, 226198663506890232525078, 46748737157843714404630, 169530265712454489960726, 254532862404108103807254, 981777300766033466716438, 802327374416986948595990]) (by decide +kernel)
private theorem c11_72 : Stop 72 (MarkerBand.band[11]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s11_72_0)
private theorem s11_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c11_73 : Stop 73 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_73_0)
private theorem s11_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c11_74 : Stop 74 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_74_0)
private theorem s11_75_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c11_75 : Stop 75 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_75_0)
private theorem s11_76_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c11_76 : Stop 76 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_76_0)
private theorem s11_77_0 : Checked 82 4 1477625781467346214154518 1477625781467346214154518 :=
  chunk (as:=[2082088691274660801507606, 268699961852717039448342, 873162871660031626801430, 1477625781467346214154518]) (by decide +kernel)
private theorem c11_77 : Stop 77 (MarkerBand.band[11]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s11_77_0)
private theorem s11_78_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c11_78 : Stop 78 (MarkerBand.band[11]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_78_0)
private theorem s11_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c11_79 : Stop 79 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_79_0)
private theorem s11_80_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c11_80 : Stop 80 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_80_0)
private theorem s11_81_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c11_81 : Stop 81 (MarkerBand.band[11]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_81_0)
private theorem s11_82_0 : Checked 87 1 47719038381726912146665750 47719038381726912146665750 :=
  chunk (as:=[47719038381726912146665750]) (by decide +kernel)
private theorem c11_82 : Stop 82 (MarkerBand.band[11]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_82_0)
private theorem s11_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c11_83 : Stop 83 (MarkerBand.band[11]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s11_83_0)
private theorem s12_0_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c12_0 : Stop 0 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_0_0)
private theorem s12_1_0 : Checked 2 1 0 0 :=
  chunk (as:=[0]) (by decide +kernel)
private theorem c12_1 : Stop 1 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_1_0)
private theorem s12_2_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c12_2 : Stop 2 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_2_0)
private theorem s12_3_0 : Checked 10 4 214 214 :=
  chunk (as:=[854, 470, 598, 214]) (by decide +kernel)
private theorem c12_3 : Stop 3 (MarkerBand.band[12]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_3_0)
private theorem s12_4_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c12_4 : Stop 4 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_4_0)
private theorem s12_5_0 : Checked 10 4 854 854 :=
  chunk (as:=[470, 598, 214, 854]) (by decide +kernel)
private theorem c12_5 : Stop 5 (MarkerBand.band[12]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_5_0)
private theorem s12_6_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c12_6 : Stop 6 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_6_0)
private theorem s12_7_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c12_7 : Stop 7 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_7_0)
private theorem s12_8_0 : Checked 9 1 22 22 :=
  chunk (as:=[22]) (by decide +kernel)
private theorem c12_8 : Stop 8 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_8_0)
private theorem s12_9_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c12_9 : Stop 9 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_9_0)
private theorem s12_10_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c12_10 : Stop 10 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_10_0)
private theorem s12_11_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c12_11 : Stop 11 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_11_0)
private theorem s12_12_0 : Checked 16 4 41238 41238 :=
  chunk (as:=[49430, 57622, 33046, 41238]) (by decide +kernel)
private theorem c12_12 : Stop 12 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_12_0)
private theorem s12_13_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c12_13 : Stop 13 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_13_0)
private theorem s12_14_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c12_14 : Stop 14 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_14_0)
private theorem s12_15_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c12_15 : Stop 15 (MarkerBand.band[12]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_15_0)
private theorem s12_16_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c12_16 : Stop 16 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_16_0)
private theorem s12_17_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c12_17 : Stop 17 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_17_0)
private theorem s12_18_0 : Checked 28 32 40464662 40464662 :=
  chunk (as:=[172060950, 161050902, 204566806, 48853270, 214003990, 85553430, 246509846, 157905174, 21066006, 177828118, 254898454, 266957078, 163672342, 135885078, 129069334, 107573526, 239169814, 228159766, 3240214, 115962134, 12677398, 18444566, 179400982, 225014038, 88174870, 110719254, 53571862, 199848214, 96563478, 68776214, 61960470, 40464662]) (by decide +kernel)
private theorem c12_18 : Stop 18 (MarkerBand.band[12]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s12_18_0)
private theorem s12_19_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c12_19 : Stop 19 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_19_0)
private theorem s12_20_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c12_20 : Stop 20 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_20_0)
private theorem s12_21_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c12_21 : Stop 21 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_21_0)
private theorem s12_22_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c12_22 : Stop 22 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_22_0)
private theorem s12_23_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c12_23 : Stop 23 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_23_0)
private theorem s12_24_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c12_24 : Stop 24 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_24_0)
private theorem s12_25_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c12_25 : Stop 25 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_25_0)
private theorem s12_26_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c12_26 : Stop 26 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_26_0)
private theorem s12_27_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c12_27 : Stop 27 (MarkerBand.band[12]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_27_0)
private theorem s12_28_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c12_28 : Stop 28 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_28_0)
private theorem s12_29_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c12_29 : Stop 29 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_29_0)
private theorem s12_30_0 : Checked 40 32 165673791766 165673791766 :=
  chunk (as:=[1056879505686, 530746011926, 373979705622, 818508820758, 885080813846, 15349936406, 1095534211350, 1059026989334, 163526308118, 324587581718, 167821275414, 887228297494, 266605523222, 633825227030, 1026814734614, 440551698710, 232245784854, 805623918870, 648857612566, 543630913814, 60447093014, 839983657238, 820656304406, 234393268502, 438404215062, 49709674774, 442699182358, 612350390550, 541483430166, 908703133974, 202181013782, 165673791766]) (by decide +kernel)
private theorem c12_30 : Stop 30 (MarkerBand.band[12]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s12_30_0)
private theorem s12_31_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c12_31 : Stop 31 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_31_0)
private theorem s12_32_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c12_32 : Stop 32 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_32_0)
private theorem s12_33_0 : Checked 34 1 1391292694 1391292694 :=
  chunk (as:=[1391292694]) (by decide +kernel)
private theorem c12_33 : Stop 33 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_33_0)
private theorem s12_34_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c12_34 : Stop 34 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_34_0)
private theorem s12_35_0 : Checked 46 32 40485753024790 40485753024790 :=
  chunk (as:=[21656616399126, 3377235587350, 43371971047702, 51480869302550, 1865407099158, 31964537909526, 10386622214422, 27291613491478, 17258569888022, 60551840231702, 21381738492182, 11898450702614, 6263453610262, 36362584420630, 5988575703318, 22893566980374, 39248802443542, 56153793720598, 25779785003286, 69073055346966, 19457593143574, 14372351865110, 27978808258838, 9699427447062, 70035128021270, 42959654187286, 38973924536598, 29490636747030, 59040011743510, 53954770465046, 58765133836566, 40485753024790]) (by decide +kernel)
private theorem c12_35 : Stop 35 (MarkerBand.band[12]!) :=
  stop (d:=11) (n:=32) (by decide) (close (by decide) (by decide +kernel) s12_35_0)
private theorem s12_36_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c12_36 : Stop 36 (MarkerBand.band[12]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_36_0)
private theorem s12_37_0 : Checked 38 1 9981227286 9981227286 :=
  chunk (as:=[9981227286]) (by decide +kernel)
private theorem c12_37 : Stop 37 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_37_0)
private theorem s12_38_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c12_38 : Stop 38 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_38_0)
private theorem s12_39_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c12_39 : Stop 39 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_39_0)
private theorem s12_40_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c12_40 : Stop 40 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_40_0)
private theorem s12_41_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c12_41 : Stop 41 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_41_0)
private theorem s12_42_0 : Checked 46 4 47976175989014 47976175989014 :=
  chunk (as:=[56772269011222, 65568362033430, 39180082966806, 47976175989014]) (by decide +kernel)
private theorem c12_42 : Stop 42 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_42_0)
private theorem s12_43_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c12_43 : Stop 43 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_43_0)
private theorem s12_44_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c12_44 : Stop 44 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_44_0)
private theorem s12_45_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c12_45 : Stop 45 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_45_0)
private theorem s12_46_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c12_46 : Stop 46 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_46_0)
private theorem s12_47_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c12_47 : Stop 47 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_47_0)
private theorem s12_48_0 : Checked 52 4 3087026315161878 3087026315161878 :=
  chunk (as:=[272276548055318, 4212926222004502, 1398176454897942, 3087026315161878]) (by decide +kernel)
private theorem c12_48 : Stop 48 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_48_0)
private theorem s12_49_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c12_49 : Stop 49 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_49_0)
private theorem s12_50_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c12_50 : Stop 50 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_50_0)
private theorem s12_51_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c12_51 : Stop 51 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_51_0)
private theorem s12_52_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c12_52 : Stop 52 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_52_0)
private theorem s12_53_0 : Checked 58 4 238118631868559638 238118631868559638 :=
  chunk (as:=[274147428887523606, 166061037830631702, 202089834849595670, 238118631868559638]) (by decide +kernel)
private theorem c12_53 : Stop 53 (MarkerBand.band[12]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_53_0)
private theorem s12_54_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c12_54 : Stop 54 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_54_0)
private theorem s12_55_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c12_55 : Stop 55 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_55_0)
private theorem s12_56_0 : Checked 57 1 3931451245293846 3931451245293846 :=
  chunk (as:=[3931451245293846]) (by decide +kernel)
private theorem c12_56 : Stop 56 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_56_0)
private theorem s12_57_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c12_57 : Stop 57 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_57_0)
private theorem s12_58_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c12_58 : Stop 58 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_58_0)
private theorem s12_59_0 : Checked 64 4 15063968605172232470 15063968605172232470 :=
  chunk (as:=[17369811614385926422, 10452282586744844566, 12758125595958538518, 15063968605172232470]) (by decide +kernel)
private theorem c12_59 : Stop 59 (MarkerBand.band[12]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_59_0)
private theorem s12_60_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c12_60 : Stop 60 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_60_0)
private theorem s12_61_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c12_61 : Stop 61 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_61_0)
private theorem s12_62_0 : Checked 63 1 75989045283221782 75989045283221782 :=
  chunk (as:=[75989045283221782]) (by decide +kernel)
private theorem c12_62 : Stop 62 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_62_0)
private theorem s12_63_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c12_63 : Stop 63 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_63_0)
private theorem s12_64_0 : Checked 83 32 6028585118404082274234646 4441869980159881482432790 :=
  chunk (as:=[5866991640318386602078486, 8852265127254950759198998, 7411500628121939939782934, 1181075923738391462375702, 4551812574839190410064150, 6710671927273566654787862, 2002029821994761347494166, 5787744427777730368336150, 2698283730312854663688470, 7232493423630662450901270, 5187266014690337044132118, 1988600592309100793917718, 9448906617575012496666902, 7754314919987758247014678, 7607478837161030216151318, 6463042834828089633894678, 4752513150361150331646230, 6642197613271956799189270, 3123591861676302085746966, 2068880822517884762550550, 641693127023124173123862, 6049540619671816324870422, 4892118109510984218276118, 8186706601075510136893718, 8421791907550864662688022, 4531299795429225388667158, 5092818685032944139858198, 534111715585250068099350, 4745429600636845863825686, 6715394293756436300001558, 9439757032514452559065366, 4441869980159881482432790]) (by decide +kernel)
private theorem s12_64_1 : Checked 83 32 4441869980159881482432790 7539742392922368742617366 :=
  chunk (as:=[804614770682126932996374, 3185425347811376502763798, 9149331493817969378423062, 8963535887507566774546710, 7347453532698020376572182, 7541808428258624212398358, 2077587685720675670913302, 574251830689642052415766, 809337137164996578210070, 3681273828512689250201878, 5565055333319908661227798, 4935357277619759407264022, 2422025291064980418687254, 6167599781743557455212822, 2091754785169284606554390, 1551781692643658611650838, 8605964200382780826022166, 7926681296612500297314582, 1990223905787587234459926, 7735720601961459018985750, 2379523992719153611763990, 9147413032434303585054998, 6629948975207013656916246, 4786602733409365583032598, 3812762220270090934120726, 4455741931703311065248022, 3203872091885086054379798, 9072150316613568614461718, 4669871736910931540406550, 6639836430030521976582422, 1355065613841619953217814, 7539742392922368742617366]) (by decide +kernel)
private theorem s12_64_2 : Checked 83 32 7539742392922368742617366 1117323976219651251990806 :=
  chunk (as:=[8587074734451302245167382, 1900941664470833004638486, 3482491714374395121987862, 8132399386522509216936214, 9085284398394049815212310, 8221829201791853123170582, 490872547476474879111446, 9112290431717960598778134, 2396052275409197370011926, 885632870653859283693846, 7302886199015938099867926, 6522072415863960199065878, 684194425368950980047126, 2616380186625584254513430, 3678469923413485398356246, 1325108101465915641393430, 219041326806290926498070, 1504262879909782806688022, 6448137865616532316188950, 4788963916650800405639446, 6988553679999927340331286, 7560697894190102793253142, 5798812474221956099305750, 6071086416749909081157910, 6910634633032578194305302, 9669234528791399381168406, 1768272681092713909416214, 9298823907791311584719126, 8674438514384390681620758, 972996650586947720147222, 5510748118766907741270294, 1117323976219651251990806]) (by decide +kernel)
private theorem s12_64_3 : Checked 83 32 1117323976219651251990806 3610733479174823924822294 :=
  chunk (as:=[2920234955007727988732182, 465342253678460859674902, 7033711309492368322687254, 9265767342411224068223254, 1605055889528531796717846, 2403873694896450219897110, 1170893321009703789883670, 6316649473859130632270102, 3529420231297912221298966, 9423671471682177830056214, 427120599957734668726550, 7050977461945360462999830, 7559960024427154411188502, 5865368326839900161536278, 5416300789109514836996374, 40624418125372143268118, 5281418196442550595580182, 8833375661323472178344214, 7128158639149761226961174, 4411174598021228788543766, 868366718200867143381270, 5822867028494073354613014, 4514328790881412601180438, 3275445458891079114649878, 1092679126137175291031830, 5966899206221597533630742, 6528418095825316284821782, 8769918861709911320785174, 3763177372199959659376918, 6337604975126864682905878, 5888537437396479358365974, 3610733479174823924822294]) (by decide +kernel)
private theorem s12_64_4 : Checked 83 32 3610733479174823924822294 6859721619389139831845142 :=
  chunk (as:=[8284843279547644951490838, 6434413488025692409786646, 4993648988892681590370582, 8434630841426166510612758, 2133960935609932060651798, 9128523566502825004200214, 9255584739682536395731222, 8205596067006988717748502, 280432091083596314276118, 4814641784401404101488918, 2769414375461078694719766, 4406452231538359143330070, 7031054978345754147254550, 500760002299983198777622, 5189627197931771866738966, 4045191195598831284482326, 7170364789590408681058582, 9060049252501215148601622, 705740222447043736334614, 4486732461747143111962902, 7895248044710899221360918, 3631688980442557975458070, 7309969748740242567688470, 933151683387735088656662, 6003940268321606313275670, 2113448156199967039254806, 2674967045803685790445846, 2951963354814508417511702, 2327577961407587514413334, 4297542654527177950589206, 7021905393285194209653014, 6859721619389139831845142]) (by decide +kernel)
private theorem s12_64_5 : Checked 83 32 6859721619389139831845142 5121890753693110393205014 :=
  chunk (as:=[3222466409911385282408726, 5603276987040634852176150, 1895776576130194330186006, 6545684248278308425134358, 4929601893468762027159830, 288253510570849164161302, 9331142603408450719150358, 7827806748377417100652822, 3227188776394254927622422, 6099125467741947599614230, 3147203694090650311815446, 2517505638390501057851670, 4173651835722069274902, 8585451420972815804625174, 4509606424398542955966742, 3969633331872916961063190, 1352409282695005777785110, 5508829657383241947902230, 9243778823475362282696982, 482165684273683970748694, 4797375631948411961176342, 6729561393205045235642646, 9047800614436272006328598, 7204454372638623932444950, 6230613859499349283533078, 2037890292474052715835670, 786020452655827704967446, 6654298677384310265049366, 2252020097681673190994198, 9057688069259780325994774, 3772917253070878302630166, 5121890753693110393205014]) (by decide +kernel)
private theorem s12_64_6 : Checked 83 32 5121890753693110393205014 3535175615448909601403158 :=
  chunk (as:=[6169223095222043895755030, 9154496582158608052875542, 5900343353603653471400214, 878844468834734168699158, 6667432759164791465799958, 5803977562562594773758230, 7744427465164249927348502, 6694438792488702249365782, 9649607193096972418248982, 3303484509883117633106198, 4885034559786679750455574, 4104220776634701849653526, 7937749343056726028284182, 5034231825854842603925782, 1260618284184227048943894, 3742959740695173990805782, 2636892966035549275910422, 3922114519139041156100374, 4030286226387273966776598, 2371112277421542056227094, 4570702040770668990918934, 307142976502327745016086, 3380960834992697749893398, 3653234777520650731745558, 4492782993803319844892950, 7251382889562141031756054, 4186124320321972258828566, 6880972268562053235306774, 1420883596696615633383702, 8226551568274722768384278, 3092896479537649391857942, 3535175615448909601403158]) (by decide +kernel)
private theorem s12_64_7 : Checked 83 32 3535175615448909601403158 6028585118404082274234646 :=
  chunk (as:=[5338086594236986338144534, 2883193892907719209087254, 4615859670263109973274902, 2012212424723449019986198, 8858610807216306844954902, 4821725334125708569309462, 3588744960238962139296022, 8734501113088388981682454, 1111568592068653871886614, 2170116553994402781819158, 7680675517645509716963606, 4633125822716102113587478, 5142108385197896061776150, 8283219966069158510948630, 2998449149880256487584022, 7294179335813147191505174, 2863566557213292246167830, 1579820743635697130107158, 4710306999920502877548822, 1993322958791970439131414, 8121921635888642191618326, 8240718667723331704025366, 2096477151652154251768086, 857593819661820765237526, 8346234043824950339268886, 3549047566992339184218390, 8946269735054574634234134, 6352067222480652971372822, 1345325732970701309964566, 8755456614356123032318230, 8306389076625737707778326, 6028585118404082274234646]) (by decide +kernel)
private theorem c12_64 : Stop 64 (MarkerBand.band[12]!) :=
  stop (d:=19) (n:=256) (by decide) (close (by decide) (by decide +kernel) (link (link (link s12_64_0 s12_64_1) (link s12_64_2 s12_64_3)) (link (link s12_64_4 s12_64_5) (link s12_64_6 s12_64_7))))
private theorem s12_65_0 : Checked 66 1 4687675063710609686 4687675063710609686 :=
  chunk (as:=[4687675063710609686]) (by decide +kernel)
private theorem c12_65 : Stop 65 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_65_0)
private theorem s12_66_0 : Checked 70 4 779450926159511777558 779450926159511777558 :=
  chunk (as:=[336729068390482538774, 1074598831338864603414, 41581163211129712918, 779450926159511777558]) (by decide +kernel)
private theorem c12_66 : Stop 66 (MarkerBand.band[12]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_66_0)
private theorem s12_67_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c12_67 : Stop 67 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_67_0)
private theorem s12_68_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c12_68 : Stop 68 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_68_0)
private theorem s12_69_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c12_69 : Stop 69 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_69_0)
private theorem s12_70_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c12_70 : Stop 70 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_70_0)
private theorem s12_71_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c12_71 : Stop 71 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_71_0)
private theorem s12_72_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c12_72 : Stop 72 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_72_0)
private theorem s12_73_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c12_73 : Stop 73 (MarkerBand.band[12]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_73_0)
private theorem s12_74_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c12_74 : Stop 74 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_74_0)
private theorem s12_75_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c12_75 : Stop 75 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_75_0)
private theorem s12_76_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c12_76 : Stop 76 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_76_0)
private theorem s12_77_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c12_77 : Stop 77 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_77_0)
private theorem s12_78_0 : Checked 83 4 8126717789347806675038486 8126717789347806675038486 :=
  chunk (as:=[3895477420696604563566870, 9335643608962435849744662, 7522254879540492087685398, 8126717789347806675038486]) (by decide +kernel)
private theorem c12_78 : Stop 78 (MarkerBand.band[12]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_78_0)
private theorem s12_79_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c12_79 : Stop 79 (MarkerBand.band[12]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_79_0)
private theorem s12_80_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c12_80 : Stop 80 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_80_0)
private theorem s12_81_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c12_81 : Stop 81 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_81_0)
private theorem s12_82_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c12_82 : Stop 82 (MarkerBand.band[12]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s12_82_0)
private theorem s12_83_0 : Checked 88 4 260489982633901646894952726 260489982633901646894952726 :=
  chunk (as:=[67061851495560978941964566, 28376225267892845351366934, 299175608861569780485550358, 260489982633901646894952726]) (by decide +kernel)
private theorem c12_83 : Stop 83 (MarkerBand.band[12]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s12_83_0)
private theorem s13_0_0 : Checked 5 4 7 7 :=
  chunk (as:=[21, 27, 25, 7]) (by decide +kernel)
private theorem c13_0 : Stop 0 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_0_0)
private theorem s13_1_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c13_1 : Stop 1 (MarkerBand.band[13]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_1_0)
private theorem s13_2_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c13_2 : Stop 2 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_2_0)
private theorem s13_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c13_3 : Stop 3 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_3_0)
private theorem s13_4_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c13_4 : Stop 4 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_4_0)
private theorem s13_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c13_5 : Stop 5 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_5_0)
private theorem s13_6_0 : Checked 10 4 470 470 :=
  chunk (as:=[598, 214, 854, 470]) (by decide +kernel)
private theorem c13_6 : Stop 6 (MarkerBand.band[13]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_6_0)
private theorem s13_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c13_7 : Stop 7 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_7_0)
private theorem s13_8_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c13_8 : Stop 8 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_8_0)
private theorem s13_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c13_9 : Stop 9 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_9_0)
private theorem s13_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c13_10 : Stop 10 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_10_0)
private theorem s13_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c13_11 : Stop 11 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_11_0)
private theorem s13_12_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c13_12 : Stop 12 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_12_0)
private theorem s13_13_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c13_13 : Stop 13 (MarkerBand.band[13]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_13_0)
private theorem s13_14_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c13_14 : Stop 14 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_14_0)
private theorem s13_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c13_15 : Stop 15 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_15_0)
private theorem s13_16_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c13_16 : Stop 16 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_16_0)
private theorem s13_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c13_17 : Stop 17 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_17_0)
private theorem s13_18_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c13_18 : Stop 18 (MarkerBand.band[13]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_18_0)
private theorem s13_19_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c13_19 : Stop 19 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_19_0)
private theorem s13_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c13_20 : Stop 20 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_20_0)
private theorem s13_21_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c13_21 : Stop 21 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_21_0)
private theorem s13_22_0 : Checked 28 4 32338198 32338198 :=
  chunk (as:=[65892630, 233664790, 267219222, 32338198]) (by decide +kernel)
private theorem c13_22 : Stop 22 (MarkerBand.band[13]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_22_0)
private theorem s13_23_0 : Checked 28 4 65892630 65892630 :=
  chunk (as:=[233664790, 267219222, 32338198, 65892630]) (by decide +kernel)
private theorem c13_23 : Stop 23 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_23_0)
private theorem s13_24_0 : Checked 29 4 133001494 133001494 :=
  chunk (as:=[166555926, 200110358, 99447062, 133001494]) (by decide +kernel)
private theorem c13_24 : Stop 24 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_24_0)
private theorem s13_25_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c13_25 : Stop 25 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_25_0)
private theorem s13_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c13_26 : Stop 26 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_26_0)
private theorem s13_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c13_27 : Stop 27 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_27_0)
private theorem s13_28_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c13_28 : Stop 28 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_28_0)
private theorem s13_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c13_29 : Stop 29 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_29_0)
private theorem s13_30_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c13_30 : Stop 30 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_30_0)
private theorem s13_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c13_31 : Stop 31 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_31_0)
private theorem s13_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c13_32 : Stop 32 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_32_0)
private theorem s13_33_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c13_33 : Stop 33 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_33_0)
private theorem s13_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c13_34 : Stop 34 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_34_0)
private theorem s13_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c13_35 : Stop 35 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_35_0)
private theorem s13_36_0 : Checked 41 4 491017564438 491017564438 :=
  chunk (as:=[2002846052630, 765895471382, 78700704022, 491017564438]) (by decide +kernel)
private theorem c13_36 : Stop 36 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_36_0)
private theorem s13_37_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c13_37 : Stop 37 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_37_0)
private theorem s13_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c13_38 : Stop 38 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_38_0)
private theorem s13_39_0 : Checked 50 16 566945664299286 566945664299286 :=
  chunk (as:=[223898036433174, 443800361988374, 100752734122262, 426208175943958, 646110501499158, 866012827054358, 241490222477590, 848420641009942, 505373013143830, 162325385277718, 945177664254230, 707683152654614, 364635524788502, 21587896922390, 522965199188246, 566945664299286]) (by decide +kernel)
private theorem c13_39 : Stop 39 (MarkerBand.band[13]!) :=
  stop (d:=11) (n:=16) (by decide) (close (by decide) (by decide +kernel) s13_39_0)
private theorem s13_40_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c13_40 : Stop 40 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_40_0)
private theorem s13_41_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c13_41 : Stop 41 (MarkerBand.band[13]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_41_0)
private theorem s13_42_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c13_42 : Stop 42 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_42_0)
private theorem s13_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c13_43 : Stop 43 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_43_0)
private theorem s13_44_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c13_44 : Stop 44 (MarkerBand.band[13]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_44_0)
private theorem s13_45_0 : Checked 52 4 272276548055318 272276548055318 :=
  chunk (as:=[4212926222004502, 1398176454897942, 3087026315161878, 272276548055318]) (by decide +kernel)
private theorem c13_45 : Stop 45 (MarkerBand.band[13]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_45_0)
private theorem s13_46_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c13_46 : Stop 46 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_46_0)
private theorem s13_47_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c13_47 : Stop 47 (MarkerBand.band[13]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_47_0)
private theorem s13_48_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c13_48 : Stop 48 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_48_0)
private theorem s13_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c13_49 : Stop 49 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_49_0)
private theorem s13_50_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c13_50 : Stop 50 (MarkerBand.band[13]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_50_0)
private theorem s13_51_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c13_51 : Stop 51 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_51_0)
private theorem s13_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c13_52 : Stop 52 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_52_0)
private theorem s13_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c13_53 : Stop 53 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_53_0)
private theorem s13_54_0 : Checked 62 16 130032240811667734 130032240811667734 :=
  chunk (as:=[1463097730513334550, 2075587279835722006, 94003443792703766, 1859414497721938198, 2039558482816758038, 346205022925451542, 1823385700702974230, 1282953745418514710, 310176225906487574, 3228508784442568982, 1246924948399550742, 3012336002328785174, 3192479987423605014, 1499126527532298518, 2976307205309821206, 130032240811667734]) (by decide +kernel)
private theorem c13_54 : Stop 54 (MarkerBand.band[13]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s13_54_0)
private theorem s13_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c13_55 : Stop 55 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_55_0)
private theorem s13_56_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c13_56 : Stop 56 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_56_0)
private theorem s13_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c13_57 : Stop 57 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_57_0)
private theorem s13_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c13_58 : Stop 58 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_58_0)
private theorem s13_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c13_59 : Stop 59 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_59_0)
private theorem s13_60_0 : Checked 65 4 8146439577531150614 8146439577531150614 :=
  chunk (as:=[1228910549890068758, 21981497632813314326, 5840596568317456662, 8146439577531150614]) (by decide +kernel)
private theorem c13_60 : Stop 60 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_60_0)
private theorem s13_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c13_61 : Stop 61 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_61_0)
private theorem s13_62_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c13_62 : Stop 62 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_62_0)
private theorem s13_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c13_63 : Stop 63 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_63_0)
private theorem s13_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c13_64 : Stop 64 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_64_0)
private theorem s13_65_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c13_65 : Stop 65 (MarkerBand.band[13]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_65_0)
private theorem s13_66_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c13_66 : Stop 66 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_66_0)
private theorem s13_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c13_67 : Stop 67 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_67_0)
private theorem s13_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c13_68 : Stop 68 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_68_0)
private theorem s13_69_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c13_69 : Stop 69 (MarkerBand.band[13]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_69_0)
private theorem s13_70_0 : Checked 76 4 8969805294886552695062 8969805294886552695062 :=
  chunk (as:=[56193470123583004832022, 65638203089322295259414, 37304004192104423977238, 8969805294886552695062]) (by decide +kernel)
private theorem c13_70 : Stop 70 (MarkerBand.band[13]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_70_0)
private theorem s13_71_0 : Checked 86 32 60464705518992084578431254 36286189126699501084307734 :=
  chunk (as:=[19748461703690003545944342, 66112655832504180254011670, 32083282956945516844118294, 55175655058178081939091734, 18992883066430860311752982, 11257646767490381451718934, 1406790284224301535949078, 7574200910852058185036054, 23677470617437548363739414, 10199836675327580923851030, 72280066459131936903098646, 45202017046357391247765782, 36220075995939326051315990, 3701860394898949109805334, 4731336288164531766391062, 6063043636333771716653334, 11285980966387599323001110, 38307361981367709235769622, 62306428447311246211772694, 5609696453978285776138518, 5694699050669939389985046, 19720127504792785674662166, 38883490692277805951840534, 11200978369695945709154582, 75661280860866602876104982, 47676537083381085339742486, 44474772607995465884856598, 60918052701347570518946070, 1161227227115079984836886, 21835747689118386730397974, 76057959645427653074055446, 36286189126699501084307734]) (by decide +kernel)
private theorem s13_71_1 : Checked 86 32 36286189126699501084307734 2436266177489884192534806 :=
  chunk (as:=[72941197766733687233016086, 12919919769460496566939926, 36918986235404033542942998, 1982918995134398252019990, 62514212572557510601175318, 6421943489031864752894230, 54599526347267985223020822, 60766936973895741872107798, 18841767338979031664914710, 44049759624537197815623958, 19087330396088253216026902, 1680687540230740958343446, 70069998945148942943088918, 47223189901025599399227670, 38581259237374148658163990, 49584373142460422006075670, 54807310472514249612423446, 62485878373660292729893142, 57470725168852729512947990, 773993175519769077313814, 858995772211422691160342, 63241457010919435964084502, 43719193970736322650665238, 6365275091237429010329878, 51482764468574019381981462, 71855053475673668833866006, 953443101868815595434262, 17396723195220920229523734, 25339743619407663478960406, 65357077195245037019820310, 13193817025466935989334294, 2436266177489884192534806]) (by decide +kernel)
private theorem s13_71_2 : Checked 86 32 2436266177489884192534806 55629002240533567879606550 :=
  chunk (as:=[405648589855936750645526, 46769842718670113458712854, 12740469843111450048819478, 35832841944344015143792918, 77021322407933060697649430, 30600459881324448247017750, 59435229625726501921845526, 65602640252354258570932502, 43020283731271615159038230, 68228276016829781309747478, 14251627117629736517202198, 64544830160191458043064598, 55562889109773392846614806, 61730299736401149495701782, 62759775629666732152287510, 25405856750167838511952150, 69314420307889799708897558, 18964548867533642440470806, 4277989105809045825876246, 24952509567812352571437334, 63723138392172139775881494, 39062940618626852469960982, 58226303806111872747139350, 30543791483530012504453398, 17632841519364402490208534, 67019350197215152135041302, 25131959494161399089557782, 41575239587513503723647254, 59189666568617280370733334, 41178560802952453525696790, 56715146531593586278756630, 55629002240533567879606550]) (by decide +kernel)
private theorem s13_71_3 : Checked 86 32 55629002240533567879606550 60464705518992084578431254 :=
  chunk (as:=[53598384652899620437717270, 70948359110962696952836374, 17576173121569966747644182, 60011358336636598637916438, 43171399458723443805876502, 64450382830534065138790678, 73942339461102052018319638, 2738497632393541486211350, 76870206680481232050811158, 24706946510703131020325142, 38430143509922320011325718, 21023500654064807753642262, 50727185831314876147790102, 66566003014859666194526486, 19238446123540081862865174, 30241560028626355210776854, 35464497358680182817124630, 43143065259826225934594326, 38127912055018662717649174, 20116806289353835872612630, 20201808886045489486459158, 43898643897085369168785686, 24376380856902255855366422, 25708088205071495805628694, 70825577582408086177280278, 13826614134171468447969558, 20296256215702882390733078, 36739536309054987024822550, 44682556733241730274259222, 7328637853742836633923862, 71222256366969136375230742, 60464705518992084578431254]) (by decide +kernel)
private theorem c13_71 : Stop 71 (MarkerBand.band[13]!) :=
  stop (d:=15) (n:=128) (by decide) (close (by decide) (by decide +kernel) (link (link s13_71_0 s13_71_1) (link s13_71_2 s13_71_3)))
private theorem s13_72_0 : Checked 76 4 37304004192104423977238 37304004192104423977238 :=
  chunk (as:=[8969805294886552695062, 56193470123583004832022, 65638203089322295259414, 37304004192104423977238]) (by decide +kernel)
private theorem c13_72 : Stop 72 (MarkerBand.band[13]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_72_0)
private theorem s13_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c13_73 : Stop 73 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_73_0)
private theorem s13_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c13_74 : Stop 74 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_74_0)
private theorem s13_75_0 : Checked 82 4 268699961852717039448342 268699961852717039448342 :=
  chunk (as:=[873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606, 268699961852717039448342]) (by decide +kernel)
private theorem c13_75 : Stop 75 (MarkerBand.band[13]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s13_75_0)
private theorem s13_76_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c13_76 : Stop 76 (MarkerBand.band[13]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_76_0)
private theorem s13_77_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c13_77 : Stop 77 (MarkerBand.band[13]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_77_0)
private theorem s13_78_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c13_78 : Stop 78 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_78_0)
private theorem s13_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c13_79 : Stop 79 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_79_0)
private theorem s13_80_0 : Checked 86 1 9033412154058778556068118 9033412154058778556068118 :=
  chunk (as:=[9033412154058778556068118]) (by decide +kernel)
private theorem c13_80 : Stop 80 (MarkerBand.band[13]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_80_0)
private theorem s13_81_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c13_81 : Stop 81 (MarkerBand.band[13]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_81_0)
private theorem s13_82_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c13_82 : Stop 82 (MarkerBand.band[13]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_82_0)
private theorem s13_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c13_83 : Stop 83 (MarkerBand.band[13]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s13_83_0)
private theorem s14_0_0 : Checked 5 4 27 27 :=
  chunk (as:=[25, 7, 21, 27]) (by decide +kernel)
private theorem c14_0 : Stop 0 (MarkerBand.band[14]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_0_0)
private theorem s14_1_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c14_1 : Stop 1 (MarkerBand.band[14]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_1_0)
private theorem s14_2_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c14_2 : Stop 2 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_2_0)
private theorem s14_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c14_3 : Stop 3 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_3_0)
private theorem s14_4_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c14_4 : Stop 4 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_4_0)
private theorem s14_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c14_5 : Stop 5 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_5_0)
private theorem s14_6_0 : Checked 20 32 665302 730838 :=
  chunk (as:=[422230, 578518, 507990, 888534, 198998, 850902, 374870, 620246, 311638, 304086, 471126, 966358, 104790, 355286, 26710, 616150, 438614, 988118, 294998, 577238, 575830, 146390, 424022, 341718, 229718, 910294, 815190, 589526, 1038678, 469974, 829526, 730838]) (by decide +kernel)
private theorem s14_6_1 : Checked 20 32 730838 403158 :=
  chunk (as:=[618838, 775126, 180310, 298710, 2390, 523222, 964694, 292566, 639318, 631766, 274518, 245462, 825686, 682966, 92246, 288470, 110934, 267222, 360534, 1035990, 641366, 736214, 489558, 407254, 688470, 189398, 749654, 392918, 55638, 273366, 1026134, 403158]) (by decide +kernel)
private theorem s14_6_2 : Checked 20 32 403158 468694 :=
  chunk (as:=[160086, 316374, 245846, 626390, 461142, 588758, 112726, 882390, 49494, 566230, 208982, 179926, 891222, 617430, 813142, 354006, 176470, 201686, 557142, 315094, 837974, 408534, 686166, 603862, 491862, 648150, 28758, 851670, 776534, 207830, 43094, 468694]) (by decide +kernel)
private theorem s14_6_3 : Checked 20 32 468694 665302 :=
  chunk (as:=[356694, 512982, 966742, 36566, 788822, 261078, 702550, 30422, 901462, 893910, 536662, 1031894, 563542, 420822, 354390, 26326, 897366, 529366, 98390, 249558, 379222, 998358, 227414, 145110, 426326, 975830, 487510, 130774, 842070, 11222, 239702, 665302]) (by decide +kernel)
private theorem c14_6 : Stop 6 (MarkerBand.band[14]!) :=
  stop (d:=14) (n:=128) (by decide) (close (by decide) (by decide +kernel) (link (link s14_6_0 s14_6_1) (link s14_6_2 s14_6_3)))
private theorem s14_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c14_7 : Stop 7 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_7_0)
private theorem s14_8_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c14_8 : Stop 8 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_8_0)
private theorem s14_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c14_9 : Stop 9 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_9_0)
private theorem s14_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c14_10 : Stop 10 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_10_0)
private theorem s14_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c14_11 : Stop 11 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_11_0)
private theorem s14_12_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c14_12 : Stop 12 (MarkerBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_12_0)
private theorem s14_13_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c14_13 : Stop 13 (MarkerBand.band[14]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_13_0)
private theorem s14_14_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c14_14 : Stop 14 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_14_0)
private theorem s14_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c14_15 : Stop 15 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_15_0)
private theorem s14_16_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c14_16 : Stop 16 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_16_0)
private theorem s14_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c14_17 : Stop 17 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_17_0)
private theorem s14_18_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c14_18 : Stop 18 (MarkerBand.band[14]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_18_0)
private theorem s14_19_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c14_19 : Stop 19 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_19_0)
private theorem s14_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c14_20 : Stop 20 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_20_0)
private theorem s14_21_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c14_21 : Stop 21 (MarkerBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_21_0)
private theorem s14_22_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c14_22 : Stop 22 (MarkerBand.band[14]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_22_0)
private theorem s14_23_0 : Checked 28 4 233664790 233664790 :=
  chunk (as:=[267219222, 32338198, 65892630, 233664790]) (by decide +kernel)
private theorem c14_23 : Stop 23 (MarkerBand.band[14]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_23_0)
private theorem s14_24_0 : Checked 32 16 2616029462 2616029462 :=
  chunk (as:=[904753430, 4159533334, 3119345942, 3152900374, 2515366166, 3622662422, 2582475030, 1542287638, 4125978902, 938307862, 4193087766, 4226642198, 3589107990, 2548920598, 1508733206, 2616029462]) (by decide +kernel)
private theorem c14_24 : Stop 24 (MarkerBand.band[14]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s14_24_0)
private theorem s14_25_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c14_25 : Stop 25 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_25_0)
private theorem s14_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c14_26 : Stop 26 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_26_0)
private theorem s14_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c14_27 : Stop 27 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_27_0)
private theorem s14_28_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c14_28 : Stop 28 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_28_0)
private theorem s14_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c14_29 : Stop 29 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_29_0)
private theorem s14_30_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c14_30 : Stop 30 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_30_0)
private theorem s14_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c14_31 : Stop 31 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_31_0)
private theorem s14_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c14_32 : Stop 32 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_32_0)
private theorem s14_33_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c14_33 : Stop 33 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_33_0)
private theorem s14_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c14_34 : Stop 34 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_34_0)
private theorem s14_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c14_35 : Stop 35 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_35_0)
private theorem s14_36_0 : Checked 44 16 10661500121366 10661500121366 :=
  chunk (as:=[5576258842902, 1590529192214, 903334424854, 8462476865814, 16571375120662, 12585645469974, 3102357680406, 15059546632470, 9974305354006, 14784668725526, 14097473958166, 12860523376918, 12173328609558, 16983691981078, 7500404191510, 10661500121366]) (by decide +kernel)
private theorem c14_36 : Stop 36 (MarkerBand.band[14]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s14_36_0)
private theorem s14_37_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c14_37 : Stop 37 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_37_0)
private theorem s14_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c14_38 : Stop 38 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_38_0)
private theorem s14_39_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c14_39 : Stop 39 (MarkerBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_39_0)
private theorem s14_40_0 : Checked 47 4 30383989944598 30383989944598 :=
  chunk (as:=[74364455055638, 12791803900182, 91956641100054, 30383989944598]) (by decide +kernel)
private theorem c14_40 : Stop 40 (MarkerBand.band[14]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_40_0)
private theorem s14_41_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c14_41 : Stop 41 (MarkerBand.band[14]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_41_0)
private theorem s14_42_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c14_42 : Stop 42 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_42_0)
private theorem s14_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c14_43 : Stop 43 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_43_0)
private theorem s14_44_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c14_44 : Stop 44 (MarkerBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_44_0)
private theorem s14_45_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c14_45 : Stop 45 (MarkerBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_45_0)
private theorem s14_46_0 : Checked 53 4 1961126408319254 1961126408319254 :=
  chunk (as:=[3649976268583190, 835226501476630, 2524076361740566, 1961126408319254]) (by decide +kernel)
private theorem c14_46 : Stop 46 (MarkerBand.band[14]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_46_0)
private theorem s14_47_0 : Checked 62 16 1463097730513334550 1463097730513334550 :=
  chunk (as:=[2075587279835722006, 94003443792703766, 1859414497721938198, 2039558482816758038, 346205022925451542, 1823385700702974230, 1282953745418514710, 310176225906487574, 3228508784442568982, 1246924948399550742, 3012336002328785174, 3192479987423605014, 1499126527532298518, 2976307205309821206, 130032240811667734, 1463097730513334550]) (by decide +kernel)
private theorem c14_47 : Stop 47 (MarkerBand.band[14]!) :=
  stop (d:=15) (n:=16) (by decide) (close (by decide) (by decide +kernel) s14_47_0)
private theorem s14_48_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c14_48 : Stop 48 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_48_0)
private theorem s14_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c14_49 : Stop 49 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_49_0)
private theorem s14_50_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c14_50 : Stop 50 (MarkerBand.band[14]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_50_0)
private theorem s14_51_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c14_51 : Stop 51 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_51_0)
private theorem s14_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c14_52 : Stop 52 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_52_0)
private theorem s14_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c14_53 : Stop 53 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_53_0)
private theorem s14_54_0 : Checked 58 4 202089834849595670 202089834849595670 :=
  chunk (as:=[238118631868559638, 274147428887523606, 166061037830631702, 202089834849595670]) (by decide +kernel)
private theorem c14_54 : Stop 54 (MarkerBand.band[14]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_54_0)
private theorem s14_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c14_55 : Stop 55 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_55_0)
private theorem s14_56_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c14_56 : Stop 56 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_56_0)
private theorem s14_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c14_57 : Stop 57 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_57_0)
private theorem s14_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c14_58 : Stop 58 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_58_0)
private theorem s14_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c14_59 : Stop 59 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_59_0)
private theorem s14_60_0 : Checked 64 4 12758125595958538518 12758125595958538518 :=
  chunk (as:=[15063968605172232470, 17369811614385926422, 10452282586744844566, 12758125595958538518]) (by decide +kernel)
private theorem c14_60 : Stop 60 (MarkerBand.band[14]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_60_0)
private theorem s14_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c14_61 : Stop 61 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_61_0)
private theorem s14_62_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c14_62 : Stop 62 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_62_0)
private theorem s14_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c14_63 : Stop 63 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_63_0)
private theorem s14_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c14_64 : Stop 64 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_64_0)
private theorem s14_65_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c14_65 : Stop 65 (MarkerBand.band[14]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_65_0)
private theorem s14_66_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c14_66 : Stop 66 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_66_0)
private theorem s14_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c14_67 : Stop 67 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_67_0)
private theorem s14_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c14_68 : Stop 68 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_68_0)
private theorem s14_69_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c14_69 : Stop 69 (MarkerBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_69_0)
private theorem s14_70_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c14_70 : Stop 70 (MarkerBand.band[14]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_70_0)
private theorem s14_71_0 : Checked 76 4 65638203089322295259414 65638203089322295259414 :=
  chunk (as:=[37304004192104423977238, 8969805294886552695062, 56193470123583004832022, 65638203089322295259414]) (by decide +kernel)
private theorem c14_71 : Stop 71 (MarkerBand.band[14]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_71_0)
private theorem s14_72_0 : Checked 76 4 56193470123583004832022 56193470123583004832022 :=
  chunk (as:=[65638203089322295259414, 37304004192104423977238, 8969805294886552695062, 56193470123583004832022]) (by decide +kernel)
private theorem c14_72 : Stop 72 (MarkerBand.band[14]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_72_0)
private theorem s14_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c14_73 : Stop 73 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_73_0)
private theorem s14_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c14_74 : Stop 74 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_74_0)
private theorem s14_75_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c14_75 : Stop 75 (MarkerBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_75_0)
private theorem s14_76_0 : Checked 82 4 2082088691274660801507606 2082088691274660801507606 :=
  chunk (as:=[268699961852717039448342, 873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606]) (by decide +kernel)
private theorem c14_76 : Stop 76 (MarkerBand.band[14]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_76_0)
private theorem s14_77_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c14_77 : Stop 77 (MarkerBand.band[14]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_77_0)
private theorem s14_78_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c14_78 : Stop 78 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_78_0)
private theorem s14_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c14_79 : Stop 79 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_79_0)
private theorem s14_80_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c14_80 : Stop 80 (MarkerBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_80_0)
private theorem s14_81_0 : Checked 88 4 67061851495560978941964566 67061851495560978941964566 :=
  chunk (as:=[28376225267892845351366934, 299175608861569780485550358, 260489982633901646894952726, 67061851495560978941964566]) (by decide +kernel)
private theorem c14_81 : Stop 81 (MarkerBand.band[14]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_81_0)
private theorem s14_82_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c14_82 : Stop 82 (MarkerBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_82_0)
private theorem s14_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c14_83 : Stop 83 (MarkerBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_83_0)
private theorem s15_0_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c15_0 : Stop 0 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_0_0)
private theorem s15_1_0 : Checked 2 1 0 0 :=
  chunk (as:=[0]) (by decide +kernel)
private theorem c15_1 : Stop 1 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_1_0)
private theorem s15_2_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c15_2 : Stop 2 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_2_0)
private theorem s15_3_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c15_3 : Stop 3 (MarkerBand.band[15]!) :=
  stop (d:=8) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_3_0)
private theorem s15_4_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c15_4 : Stop 4 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_4_0)
private theorem s15_5_0 : Checked 11 4 1110 1110 :=
  chunk (as:=[726, 1366, 2006, 1110]) (by decide +kernel)
private theorem c15_5 : Stop 5 (MarkerBand.band[15]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_5_0)
private theorem s15_6_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c15_6 : Stop 6 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_6_0)
private theorem s15_7_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c15_7 : Stop 7 (MarkerBand.band[15]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_7_0)
private theorem s15_8_0 : Checked 9 1 22 22 :=
  chunk (as:=[22]) (by decide +kernel)
private theorem c15_8 : Stop 8 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_8_0)
private theorem s15_9_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c15_9 : Stop 9 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_9_0)
private theorem s15_10_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c15_10 : Stop 10 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_10_0)
private theorem s15_11_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c15_11 : Stop 11 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_11_0)
private theorem s15_12_0 : Checked 17 4 8470 8470 :=
  chunk (as:=[82198, 90390, 278, 8470]) (by decide +kernel)
private theorem c15_12 : Stop 12 (MarkerBand.band[15]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_12_0)
private theorem s15_13_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c15_13 : Stop 13 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_13_0)
private theorem s15_14_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c15_14 : Stop 14 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_14_0)
private theorem s15_15_0 : Checked 22 4 1143062 1143062 :=
  chunk (as:=[618774, 2191638, 3764502, 1143062]) (by decide +kernel)
private theorem c15_15 : Stop 15 (MarkerBand.band[15]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_15_0)
private theorem s15_16_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c15_16 : Stop 16 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_16_0)
private theorem s15_17_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c15_17 : Stop 17 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_17_0)
private theorem s15_18_0 : Checked 22 4 618774 618774 :=
  chunk (as:=[2191638, 3764502, 1143062, 618774]) (by decide +kernel)
private theorem c15_18 : Stop 18 (MarkerBand.band[15]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_18_0)
private theorem s15_19_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c15_19 : Stop 19 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_19_0)
private theorem s15_20_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c15_20 : Stop 20 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_20_0)
private theorem s15_21_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c15_21 : Stop 21 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_21_0)
private theorem s15_22_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c15_22 : Stop 22 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_22_0)
private theorem s15_23_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c15_23 : Stop 23 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_23_0)
private theorem s15_24_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c15_24 : Stop 24 (MarkerBand.band[15]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_24_0)
private theorem s15_25_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c15_25 : Stop 25 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_25_0)
private theorem s15_26_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c15_26 : Stop 26 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_26_0)
private theorem s15_27_0 : Checked 34 4 4612518166 4612518166 :=
  chunk (as:=[2465034518, 317550870, 6760001814, 4612518166]) (by decide +kernel)
private theorem c15_27 : Stop 27 (MarkerBand.band[15]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_27_0)
private theorem s15_28_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c15_28 : Stop 28 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_28_0)
private theorem s15_29_0 : Checked 34 1 1391292694 1391292694 :=
  chunk (as:=[1391292694]) (by decide +kernel)
private theorem c15_29 : Stop 29 (MarkerBand.band[15]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_29_0)
private theorem s15_30_0 : Checked 34 4 2465034518 2465034518 :=
  chunk (as:=[317550870, 6760001814, 4612518166, 2465034518]) (by decide +kernel)
private theorem c15_30 : Stop 30 (MarkerBand.band[15]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_30_0)
private theorem s15_31_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c15_31 : Stop 31 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_31_0)
private theorem s15_32_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c15_32 : Stop 32 (MarkerBand.band[15]!) :=
  stop (d:=9) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_32_0)
private theorem s15_33_0 : Checked 34 1 1391292694 1391292694 :=
  chunk (as:=[1391292694]) (by decide +kernel)
private theorem c15_33 : Stop 33 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_33_0)
private theorem s15_34_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c15_34 : Stop 34 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_34_0)
private theorem s15_35_0 : Checked 44 16 5576258842902 5576258842902 :=
  chunk (as:=[1590529192214, 903334424854, 8462476865814, 16571375120662, 12585645469974, 3102357680406, 15059546632470, 9974305354006, 14784668725526, 14097473958166, 12860523376918, 12173328609558, 16983691981078, 7500404191510, 10661500121366, 5576258842902]) (by decide +kernel)
private theorem c15_35 : Stop 35 (MarkerBand.band[15]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s15_35_0)
private theorem s15_36_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c15_36 : Stop 36 (MarkerBand.band[15]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_36_0)
private theorem s15_37_0 : Checked 38 1 9981227286 9981227286 :=
  chunk (as:=[9981227286]) (by decide +kernel)
private theorem c15_37 : Stop 37 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_37_0)
private theorem s15_38_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c15_38 : Stop 38 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_38_0)
private theorem s15_39_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c15_39 : Stop 39 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_39_0)
private theorem s15_40_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c15_40 : Stop 40 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_40_0)
private theorem s15_41_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c15_41 : Stop 41 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_41_0)
private theorem s15_42_0 : Checked 47 4 12791803900182 12791803900182 :=
  chunk (as:=[91956641100054, 30383989944598, 74364455055638, 12791803900182]) (by decide +kernel)
private theorem c15_42 : Stop 42 (MarkerBand.band[15]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_42_0)
private theorem s15_43_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c15_43 : Stop 43 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_43_0)
private theorem s15_44_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c15_44 : Stop 44 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_44_0)
private theorem s15_45_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c15_45 : Stop 45 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_45_0)
private theorem s15_46_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c15_46 : Stop 46 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_46_0)
private theorem s15_47_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c15_47 : Stop 47 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_47_0)
private theorem s15_48_0 : Checked 53 4 835226501476630 835226501476630 :=
  chunk (as:=[2524076361740566, 1961126408319254, 3649976268583190, 835226501476630]) (by decide +kernel)
private theorem c15_48 : Stop 48 (MarkerBand.band[15]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_48_0)
private theorem s15_49_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c15_49 : Stop 49 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_49_0)
private theorem s15_50_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c15_50 : Stop 50 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_50_0)
private theorem s15_51_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c15_51 : Stop 51 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_51_0)
private theorem s15_52_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c15_52 : Stop 52 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_52_0)
private theorem s15_53_0 : Checked 62 16 1463097730513334550 1463097730513334550 :=
  chunk (as:=[2075587279835722006, 94003443792703766, 1859414497721938198, 2039558482816758038, 346205022925451542, 1823385700702974230, 1282953745418514710, 310176225906487574, 3228508784442568982, 1246924948399550742, 3012336002328785174, 3192479987423605014, 1499126527532298518, 2976307205309821206, 130032240811667734, 1463097730513334550]) (by decide +kernel)
private theorem c15_53 : Stop 53 (MarkerBand.band[15]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s15_53_0)
private theorem s15_54_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c15_54 : Stop 54 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_54_0)
private theorem s15_55_0 : Checked 70 32 835944079885247279382 835944079885247279382 :=
  chunk (as:=[579995505862527250710, 204143095360695136534, 667617540212647620886, 872837568032666382614, 469315041420269941014, 536184488687467065622, 556937075770390311190, 319435245821379834134, 653782482157365457174, 868225882014238994710, 446256611328133001494, 208754781379122524438, 838249922894460973334, 314823559802952446230, 483150099475552104726, 1131091985064600105238, 875143411041880076566, 1089586810898753614102, 372469635033294795030, 1167985473212019208470, 174167136240917115158, 831332393866819891478, 261789170591037485334, 24287340642027008278, 948930387336718283030, 573077976834886168854, 741404516507485827350, 1094198496917181002006, 1133397828073813799190, 19675654623599620374, 778298004654904930582, 835944079885247279382]) (by decide +kernel)
private theorem c15_55 : Stop 55 (MarkerBand.band[15]!) :=
  stop (d:=15) (n:=32) (by decide) (close (by decide) (by decide +kernel) s15_55_0)
private theorem s15_56_0 : Checked 57 1 3931451245293846 3931451245293846 :=
  chunk (as:=[3931451245293846]) (by decide +kernel)
private theorem c15_56 : Stop 56 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_56_0)
private theorem s15_57_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c15_57 : Stop 57 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_57_0)
private theorem s15_58_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c15_58 : Stop 58 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_58_0)
private theorem s15_59_0 : Checked 68 16 93462630918437826838 93462630918437826838 :=
  chunk (as:=[114215218001361072406, 171861293231703421206, 211060624388336218390, 130356119065856930070, 3534753559103762710, 61180828789446111510, 100380159946078908694, 167249607213276033302, 40428241706522865942, 98074316936865214742, 137273648093498011926, 56569142771018723606, 224895682443618382102, 134967805084284317974, 26593183651240702230, 93462630918437826838]) (by decide +kernel)
private theorem c15_59 : Stop 59 (MarkerBand.band[15]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s15_59_0)
private theorem s15_60_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c15_60 : Stop 60 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_60_0)
private theorem s15_61_0 : Checked 66 1 4687675063710609686 4687675063710609686 :=
  chunk (as:=[4687675063710609686]) (by decide +kernel)
private theorem c15_61 : Stop 61 (MarkerBand.band[15]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_61_0)
private theorem s15_62_0 : Checked 63 1 75989045283221782 75989045283221782 :=
  chunk (as:=[75989045283221782]) (by decide +kernel)
private theorem c15_62 : Stop 62 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_62_0)
private theorem s15_63_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c15_63 : Stop 63 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_63_0)
private theorem s15_64_0 : Checked 71 4 631876973569835364630 631876973569835364630 :=
  chunk (as:=[1369746736518217429270, 927024878749188190486, 1664894641697570255126, 631876973569835364630]) (by decide +kernel)
private theorem c15_64 : Stop 64 (MarkerBand.band[15]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_64_0)
private theorem s15_65_0 : Checked 66 1 4687675063710609686 4687675063710609686 :=
  chunk (as:=[4687675063710609686]) (by decide +kernel)
private theorem c15_65 : Stop 65 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_65_0)
private theorem s15_66_0 : Checked 76 32 49774003185932080869654 49774003185932080869654 :=
  chunk (as:=[44608914845293406417174, 9929035986719449379094, 56119683147288166625558, 23800987530149032194326, 75304296983946100306198, 7567852745284626772246, 15979568042896182309142, 16717437805844564373782, 11552349465205889921302, 61875067298285546729750, 41952583698679230984470, 9633888081540096553238, 13913532706640712528150, 2845486262414981558550, 30146667491505117950230, 30884537254453500014870, 63498380776771987271958, 66597433781155191943446, 75009149078766747480342, 42690453461627613049110, 18635899189510357741846, 64236250539720369336598, 72647965837331924873494, 35606903737323145228566, 68220747259641632485654, 42985601366806965874966, 23063117767200650129686, 28523354013018677408022, 32802998638119293382934, 21734952193893562413334, 11257201560026537095446, 49774003185932080869654]) (by decide +kernel)
private theorem c15_66 : Stop 66 (MarkerBand.band[15]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s15_66_0)
private theorem s15_67_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c15_67 : Stop 67 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_67_0)
private theorem s15_68_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c15_68 : Stop 68 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_68_0)
private theorem s15_69_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c15_69 : Stop 69 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_69_0)
private theorem s15_70_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c15_70 : Stop 70 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_70_0)
private theorem s15_71_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c15_71 : Stop 71 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_71_0)
private theorem s15_72_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c15_72 : Stop 72 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_72_0)
private theorem s15_73_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c15_73 : Stop 73 (MarkerBand.band[15]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_73_0)
private theorem s15_74_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c15_74 : Stop 74 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_74_0)
private theorem s15_75_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c15_75 : Stop 75 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_75_0)
private theorem s15_76_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c15_76 : Stop 76 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_76_0)
private theorem s15_77_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c15_77 : Stop 77 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_77_0)
private theorem s15_78_0 : Checked 82 4 873162871660031626801430 873162871660031626801430 :=
  chunk (as:=[1477625781467346214154518, 2082088691274660801507606, 268699961852717039448342, 873162871660031626801430]) (by decide +kernel)
private theorem c15_78 : Stop 78 (MarkerBand.band[15]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_78_0)
private theorem s15_79_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c15_79 : Stop 79 (MarkerBand.band[15]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_79_0)
private theorem s15_80_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c15_80 : Stop 80 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_80_0)
private theorem s15_81_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c15_81 : Stop 81 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_81_0)
private theorem s15_82_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c15_82 : Stop 82 (MarkerBand.band[15]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s15_82_0)
private theorem s15_83_0 : Checked 88 4 28376225267892845351366934 28376225267892845351366934 :=
  chunk (as:=[299175608861569780485550358, 260489982633901646894952726, 67061851495560978941964566, 28376225267892845351366934]) (by decide +kernel)
private theorem c15_83 : Stop 83 (MarkerBand.band[15]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s15_83_0)
theorem covered {r b : Nat} (lo : r<84) (tip : b∈MarkerBand.band) : Stop r b := by
  simp only [MarkerBand.band,List.mem_cons,List.not_mem_nil,or_false] at tip
  rcases tip with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · rcases r with _|r
    · exact c2_0
    rcases r with _|r
    · exact c2_1
    rcases r with _|r
    · exact c2_2
    rcases r with _|r
    · exact c2_3
    rcases r with _|r
    · exact c2_4
    rcases r with _|r
    · exact c2_5
    rcases r with _|r
    · exact c2_6
    rcases r with _|r
    · exact c2_7
    rcases r with _|r
    · exact c2_8
    rcases r with _|r
    · exact c2_9
    rcases r with _|r
    · exact c2_10
    rcases r with _|r
    · exact c2_11
    rcases r with _|r
    · exact c2_12
    rcases r with _|r
    · exact c2_13
    rcases r with _|r
    · exact c2_14
    rcases r with _|r
    · exact c2_15
    rcases r with _|r
    · exact c2_16
    rcases r with _|r
    · exact c2_17
    rcases r with _|r
    · exact c2_18
    rcases r with _|r
    · exact c2_19
    rcases r with _|r
    · exact c2_20
    rcases r with _|r
    · exact c2_21
    rcases r with _|r
    · exact c2_22
    rcases r with _|r
    · exact c2_23
    rcases r with _|r
    · exact c2_24
    rcases r with _|r
    · exact c2_25
    rcases r with _|r
    · exact c2_26
    rcases r with _|r
    · exact c2_27
    rcases r with _|r
    · exact c2_28
    rcases r with _|r
    · exact c2_29
    rcases r with _|r
    · exact c2_30
    rcases r with _|r
    · exact c2_31
    rcases r with _|r
    · exact c2_32
    rcases r with _|r
    · exact c2_33
    rcases r with _|r
    · exact c2_34
    rcases r with _|r
    · exact c2_35
    rcases r with _|r
    · exact c2_36
    rcases r with _|r
    · exact c2_37
    rcases r with _|r
    · exact c2_38
    rcases r with _|r
    · exact c2_39
    rcases r with _|r
    · exact c2_40
    rcases r with _|r
    · exact c2_41
    rcases r with _|r
    · exact c2_42
    rcases r with _|r
    · exact c2_43
    rcases r with _|r
    · exact c2_44
    rcases r with _|r
    · exact c2_45
    rcases r with _|r
    · exact c2_46
    rcases r with _|r
    · exact c2_47
    rcases r with _|r
    · exact c2_48
    rcases r with _|r
    · exact c2_49
    rcases r with _|r
    · exact c2_50
    rcases r with _|r
    · exact c2_51
    rcases r with _|r
    · exact c2_52
    rcases r with _|r
    · exact c2_53
    rcases r with _|r
    · exact c2_54
    rcases r with _|r
    · exact c2_55
    rcases r with _|r
    · exact c2_56
    rcases r with _|r
    · exact c2_57
    rcases r with _|r
    · exact c2_58
    rcases r with _|r
    · exact c2_59
    rcases r with _|r
    · exact c2_60
    rcases r with _|r
    · exact c2_61
    rcases r with _|r
    · exact c2_62
    rcases r with _|r
    · exact c2_63
    rcases r with _|r
    · exact c2_64
    rcases r with _|r
    · exact c2_65
    rcases r with _|r
    · exact c2_66
    rcases r with _|r
    · exact c2_67
    rcases r with _|r
    · exact c2_68
    rcases r with _|r
    · exact c2_69
    rcases r with _|r
    · exact c2_70
    rcases r with _|r
    · exact c2_71
    rcases r with _|r
    · exact c2_72
    rcases r with _|r
    · exact c2_73
    rcases r with _|r
    · exact c2_74
    rcases r with _|r
    · exact c2_75
    rcases r with _|r
    · exact c2_76
    rcases r with _|r
    · exact c2_77
    rcases r with _|r
    · exact c2_78
    rcases r with _|r
    · exact c2_79
    rcases r with _|r
    · exact c2_80
    rcases r with _|r
    · exact c2_81
    rcases r with _|r
    · exact c2_82
    rcases r with _|r
    · exact c2_83
    omega
  · rcases r with _|r
    · exact c3_0
    rcases r with _|r
    · exact c3_1
    rcases r with _|r
    · exact c3_2
    rcases r with _|r
    · exact c3_3
    rcases r with _|r
    · exact c3_4
    rcases r with _|r
    · exact c3_5
    rcases r with _|r
    · exact c3_6
    rcases r with _|r
    · exact c3_7
    rcases r with _|r
    · exact c3_8
    rcases r with _|r
    · exact c3_9
    rcases r with _|r
    · exact c3_10
    rcases r with _|r
    · exact c3_11
    rcases r with _|r
    · exact c3_12
    rcases r with _|r
    · exact c3_13
    rcases r with _|r
    · exact c3_14
    rcases r with _|r
    · exact c3_15
    rcases r with _|r
    · exact c3_16
    rcases r with _|r
    · exact c3_17
    rcases r with _|r
    · exact c3_18
    rcases r with _|r
    · exact c3_19
    rcases r with _|r
    · exact c3_20
    rcases r with _|r
    · exact c3_21
    rcases r with _|r
    · exact c3_22
    rcases r with _|r
    · exact c3_23
    rcases r with _|r
    · exact c3_24
    rcases r with _|r
    · exact c3_25
    rcases r with _|r
    · exact c3_26
    rcases r with _|r
    · exact c3_27
    rcases r with _|r
    · exact c3_28
    rcases r with _|r
    · exact c3_29
    rcases r with _|r
    · exact c3_30
    rcases r with _|r
    · exact c3_31
    rcases r with _|r
    · exact c3_32
    rcases r with _|r
    · exact c3_33
    rcases r with _|r
    · exact c3_34
    rcases r with _|r
    · exact c3_35
    rcases r with _|r
    · exact c3_36
    rcases r with _|r
    · exact c3_37
    rcases r with _|r
    · exact c3_38
    rcases r with _|r
    · exact c3_39
    rcases r with _|r
    · exact c3_40
    rcases r with _|r
    · exact c3_41
    rcases r with _|r
    · exact c3_42
    rcases r with _|r
    · exact c3_43
    rcases r with _|r
    · exact c3_44
    rcases r with _|r
    · exact c3_45
    rcases r with _|r
    · exact c3_46
    rcases r with _|r
    · exact c3_47
    rcases r with _|r
    · exact c3_48
    rcases r with _|r
    · exact c3_49
    rcases r with _|r
    · exact c3_50
    rcases r with _|r
    · exact c3_51
    rcases r with _|r
    · exact c3_52
    rcases r with _|r
    · exact c3_53
    rcases r with _|r
    · exact c3_54
    rcases r with _|r
    · exact c3_55
    rcases r with _|r
    · exact c3_56
    rcases r with _|r
    · exact c3_57
    rcases r with _|r
    · exact c3_58
    rcases r with _|r
    · exact c3_59
    rcases r with _|r
    · exact c3_60
    rcases r with _|r
    · exact c3_61
    rcases r with _|r
    · exact c3_62
    rcases r with _|r
    · exact c3_63
    rcases r with _|r
    · exact c3_64
    rcases r with _|r
    · exact c3_65
    rcases r with _|r
    · exact c3_66
    rcases r with _|r
    · exact c3_67
    rcases r with _|r
    · exact c3_68
    rcases r with _|r
    · exact c3_69
    rcases r with _|r
    · exact c3_70
    rcases r with _|r
    · exact c3_71
    rcases r with _|r
    · exact c3_72
    rcases r with _|r
    · exact c3_73
    rcases r with _|r
    · exact c3_74
    rcases r with _|r
    · exact c3_75
    rcases r with _|r
    · exact c3_76
    rcases r with _|r
    · exact c3_77
    rcases r with _|r
    · exact c3_78
    rcases r with _|r
    · exact c3_79
    rcases r with _|r
    · exact c3_80
    rcases r with _|r
    · exact c3_81
    rcases r with _|r
    · exact c3_82
    rcases r with _|r
    · exact c3_83
    omega
  · rcases r with _|r
    · exact c4_0
    rcases r with _|r
    · exact c4_1
    rcases r with _|r
    · exact c4_2
    rcases r with _|r
    · exact c4_3
    rcases r with _|r
    · exact c4_4
    rcases r with _|r
    · exact c4_5
    rcases r with _|r
    · exact c4_6
    rcases r with _|r
    · exact c4_7
    rcases r with _|r
    · exact c4_8
    rcases r with _|r
    · exact c4_9
    rcases r with _|r
    · exact c4_10
    rcases r with _|r
    · exact c4_11
    rcases r with _|r
    · exact c4_12
    rcases r with _|r
    · exact c4_13
    rcases r with _|r
    · exact c4_14
    rcases r with _|r
    · exact c4_15
    rcases r with _|r
    · exact c4_16
    rcases r with _|r
    · exact c4_17
    rcases r with _|r
    · exact c4_18
    rcases r with _|r
    · exact c4_19
    rcases r with _|r
    · exact c4_20
    rcases r with _|r
    · exact c4_21
    rcases r with _|r
    · exact c4_22
    rcases r with _|r
    · exact c4_23
    rcases r with _|r
    · exact c4_24
    rcases r with _|r
    · exact c4_25
    rcases r with _|r
    · exact c4_26
    rcases r with _|r
    · exact c4_27
    rcases r with _|r
    · exact c4_28
    rcases r with _|r
    · exact c4_29
    rcases r with _|r
    · exact c4_30
    rcases r with _|r
    · exact c4_31
    rcases r with _|r
    · exact c4_32
    rcases r with _|r
    · exact c4_33
    rcases r with _|r
    · exact c4_34
    rcases r with _|r
    · exact c4_35
    rcases r with _|r
    · exact c4_36
    rcases r with _|r
    · exact c4_37
    rcases r with _|r
    · exact c4_38
    rcases r with _|r
    · exact c4_39
    rcases r with _|r
    · exact c4_40
    rcases r with _|r
    · exact c4_41
    rcases r with _|r
    · exact c4_42
    rcases r with _|r
    · exact c4_43
    rcases r with _|r
    · exact c4_44
    rcases r with _|r
    · exact c4_45
    rcases r with _|r
    · exact c4_46
    rcases r with _|r
    · exact c4_47
    rcases r with _|r
    · exact c4_48
    rcases r with _|r
    · exact c4_49
    rcases r with _|r
    · exact c4_50
    rcases r with _|r
    · exact c4_51
    rcases r with _|r
    · exact c4_52
    rcases r with _|r
    · exact c4_53
    rcases r with _|r
    · exact c4_54
    rcases r with _|r
    · exact c4_55
    rcases r with _|r
    · exact c4_56
    rcases r with _|r
    · exact c4_57
    rcases r with _|r
    · exact c4_58
    rcases r with _|r
    · exact c4_59
    rcases r with _|r
    · exact c4_60
    rcases r with _|r
    · exact c4_61
    rcases r with _|r
    · exact c4_62
    rcases r with _|r
    · exact c4_63
    rcases r with _|r
    · exact c4_64
    rcases r with _|r
    · exact c4_65
    rcases r with _|r
    · exact c4_66
    rcases r with _|r
    · exact c4_67
    rcases r with _|r
    · exact c4_68
    rcases r with _|r
    · exact c4_69
    rcases r with _|r
    · exact c4_70
    rcases r with _|r
    · exact c4_71
    rcases r with _|r
    · exact c4_72
    rcases r with _|r
    · exact c4_73
    rcases r with _|r
    · exact c4_74
    rcases r with _|r
    · exact c4_75
    rcases r with _|r
    · exact c4_76
    rcases r with _|r
    · exact c4_77
    rcases r with _|r
    · exact c4_78
    rcases r with _|r
    · exact c4_79
    rcases r with _|r
    · exact c4_80
    rcases r with _|r
    · exact c4_81
    rcases r with _|r
    · exact c4_82
    rcases r with _|r
    · exact c4_83
    omega
  · rcases r with _|r
    · exact c5_0
    rcases r with _|r
    · exact c5_1
    rcases r with _|r
    · exact c5_2
    rcases r with _|r
    · exact c5_3
    rcases r with _|r
    · exact c5_4
    rcases r with _|r
    · exact c5_5
    rcases r with _|r
    · exact c5_6
    rcases r with _|r
    · exact c5_7
    rcases r with _|r
    · exact c5_8
    rcases r with _|r
    · exact c5_9
    rcases r with _|r
    · exact c5_10
    rcases r with _|r
    · exact c5_11
    rcases r with _|r
    · exact c5_12
    rcases r with _|r
    · exact c5_13
    rcases r with _|r
    · exact c5_14
    rcases r with _|r
    · exact c5_15
    rcases r with _|r
    · exact c5_16
    rcases r with _|r
    · exact c5_17
    rcases r with _|r
    · exact c5_18
    rcases r with _|r
    · exact c5_19
    rcases r with _|r
    · exact c5_20
    rcases r with _|r
    · exact c5_21
    rcases r with _|r
    · exact c5_22
    rcases r with _|r
    · exact c5_23
    rcases r with _|r
    · exact c5_24
    rcases r with _|r
    · exact c5_25
    rcases r with _|r
    · exact c5_26
    rcases r with _|r
    · exact c5_27
    rcases r with _|r
    · exact c5_28
    rcases r with _|r
    · exact c5_29
    rcases r with _|r
    · exact c5_30
    rcases r with _|r
    · exact c5_31
    rcases r with _|r
    · exact c5_32
    rcases r with _|r
    · exact c5_33
    rcases r with _|r
    · exact c5_34
    rcases r with _|r
    · exact c5_35
    rcases r with _|r
    · exact c5_36
    rcases r with _|r
    · exact c5_37
    rcases r with _|r
    · exact c5_38
    rcases r with _|r
    · exact c5_39
    rcases r with _|r
    · exact c5_40
    rcases r with _|r
    · exact c5_41
    rcases r with _|r
    · exact c5_42
    rcases r with _|r
    · exact c5_43
    rcases r with _|r
    · exact c5_44
    rcases r with _|r
    · exact c5_45
    rcases r with _|r
    · exact c5_46
    rcases r with _|r
    · exact c5_47
    rcases r with _|r
    · exact c5_48
    rcases r with _|r
    · exact c5_49
    rcases r with _|r
    · exact c5_50
    rcases r with _|r
    · exact c5_51
    rcases r with _|r
    · exact c5_52
    rcases r with _|r
    · exact c5_53
    rcases r with _|r
    · exact c5_54
    rcases r with _|r
    · exact c5_55
    rcases r with _|r
    · exact c5_56
    rcases r with _|r
    · exact c5_57
    rcases r with _|r
    · exact c5_58
    rcases r with _|r
    · exact c5_59
    rcases r with _|r
    · exact c5_60
    rcases r with _|r
    · exact c5_61
    rcases r with _|r
    · exact c5_62
    rcases r with _|r
    · exact c5_63
    rcases r with _|r
    · exact c5_64
    rcases r with _|r
    · exact c5_65
    rcases r with _|r
    · exact c5_66
    rcases r with _|r
    · exact c5_67
    rcases r with _|r
    · exact c5_68
    rcases r with _|r
    · exact c5_69
    rcases r with _|r
    · exact c5_70
    rcases r with _|r
    · exact c5_71
    rcases r with _|r
    · exact c5_72
    rcases r with _|r
    · exact c5_73
    rcases r with _|r
    · exact c5_74
    rcases r with _|r
    · exact c5_75
    rcases r with _|r
    · exact c5_76
    rcases r with _|r
    · exact c5_77
    rcases r with _|r
    · exact c5_78
    rcases r with _|r
    · exact c5_79
    rcases r with _|r
    · exact c5_80
    rcases r with _|r
    · exact c5_81
    rcases r with _|r
    · exact c5_82
    rcases r with _|r
    · exact c5_83
    omega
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
    · exact c7_0
    rcases r with _|r
    · exact c7_1
    rcases r with _|r
    · exact c7_2
    rcases r with _|r
    · exact c7_3
    rcases r with _|r
    · exact c7_4
    rcases r with _|r
    · exact c7_5
    rcases r with _|r
    · exact c7_6
    rcases r with _|r
    · exact c7_7
    rcases r with _|r
    · exact c7_8
    rcases r with _|r
    · exact c7_9
    rcases r with _|r
    · exact c7_10
    rcases r with _|r
    · exact c7_11
    rcases r with _|r
    · exact c7_12
    rcases r with _|r
    · exact c7_13
    rcases r with _|r
    · exact c7_14
    rcases r with _|r
    · exact c7_15
    rcases r with _|r
    · exact c7_16
    rcases r with _|r
    · exact c7_17
    rcases r with _|r
    · exact c7_18
    rcases r with _|r
    · exact c7_19
    rcases r with _|r
    · exact c7_20
    rcases r with _|r
    · exact c7_21
    rcases r with _|r
    · exact c7_22
    rcases r with _|r
    · exact c7_23
    rcases r with _|r
    · exact c7_24
    rcases r with _|r
    · exact c7_25
    rcases r with _|r
    · exact c7_26
    rcases r with _|r
    · exact c7_27
    rcases r with _|r
    · exact c7_28
    rcases r with _|r
    · exact c7_29
    rcases r with _|r
    · exact c7_30
    rcases r with _|r
    · exact c7_31
    rcases r with _|r
    · exact c7_32
    rcases r with _|r
    · exact c7_33
    rcases r with _|r
    · exact c7_34
    rcases r with _|r
    · exact c7_35
    rcases r with _|r
    · exact c7_36
    rcases r with _|r
    · exact c7_37
    rcases r with _|r
    · exact c7_38
    rcases r with _|r
    · exact c7_39
    rcases r with _|r
    · exact c7_40
    rcases r with _|r
    · exact c7_41
    rcases r with _|r
    · exact c7_42
    rcases r with _|r
    · exact c7_43
    rcases r with _|r
    · exact c7_44
    rcases r with _|r
    · exact c7_45
    rcases r with _|r
    · exact c7_46
    rcases r with _|r
    · exact c7_47
    rcases r with _|r
    · exact c7_48
    rcases r with _|r
    · exact c7_49
    rcases r with _|r
    · exact c7_50
    rcases r with _|r
    · exact c7_51
    rcases r with _|r
    · exact c7_52
    rcases r with _|r
    · exact c7_53
    rcases r with _|r
    · exact c7_54
    rcases r with _|r
    · exact c7_55
    rcases r with _|r
    · exact c7_56
    rcases r with _|r
    · exact c7_57
    rcases r with _|r
    · exact c7_58
    rcases r with _|r
    · exact c7_59
    rcases r with _|r
    · exact c7_60
    rcases r with _|r
    · exact c7_61
    rcases r with _|r
    · exact c7_62
    rcases r with _|r
    · exact c7_63
    rcases r with _|r
    · exact c7_64
    rcases r with _|r
    · exact c7_65
    rcases r with _|r
    · exact c7_66
    rcases r with _|r
    · exact c7_67
    rcases r with _|r
    · exact c7_68
    rcases r with _|r
    · exact c7_69
    rcases r with _|r
    · exact c7_70
    rcases r with _|r
    · exact c7_71
    rcases r with _|r
    · exact c7_72
    rcases r with _|r
    · exact c7_73
    rcases r with _|r
    · exact c7_74
    rcases r with _|r
    · exact c7_75
    rcases r with _|r
    · exact c7_76
    rcases r with _|r
    · exact c7_77
    rcases r with _|r
    · exact c7_78
    rcases r with _|r
    · exact c7_79
    rcases r with _|r
    · exact c7_80
    rcases r with _|r
    · exact c7_81
    rcases r with _|r
    · exact c7_82
    rcases r with _|r
    · exact c7_83
    omega
  · rcases r with _|r
    · exact c8_0
    rcases r with _|r
    · exact c8_1
    rcases r with _|r
    · exact c8_2
    rcases r with _|r
    · exact c8_3
    rcases r with _|r
    · exact c8_4
    rcases r with _|r
    · exact c8_5
    rcases r with _|r
    · exact c8_6
    rcases r with _|r
    · exact c8_7
    rcases r with _|r
    · exact c8_8
    rcases r with _|r
    · exact c8_9
    rcases r with _|r
    · exact c8_10
    rcases r with _|r
    · exact c8_11
    rcases r with _|r
    · exact c8_12
    rcases r with _|r
    · exact c8_13
    rcases r with _|r
    · exact c8_14
    rcases r with _|r
    · exact c8_15
    rcases r with _|r
    · exact c8_16
    rcases r with _|r
    · exact c8_17
    rcases r with _|r
    · exact c8_18
    rcases r with _|r
    · exact c8_19
    rcases r with _|r
    · exact c8_20
    rcases r with _|r
    · exact c8_21
    rcases r with _|r
    · exact c8_22
    rcases r with _|r
    · exact c8_23
    rcases r with _|r
    · exact c8_24
    rcases r with _|r
    · exact c8_25
    rcases r with _|r
    · exact c8_26
    rcases r with _|r
    · exact c8_27
    rcases r with _|r
    · exact c8_28
    rcases r with _|r
    · exact c8_29
    rcases r with _|r
    · exact c8_30
    rcases r with _|r
    · exact c8_31
    rcases r with _|r
    · exact c8_32
    rcases r with _|r
    · exact c8_33
    rcases r with _|r
    · exact c8_34
    rcases r with _|r
    · exact c8_35
    rcases r with _|r
    · exact c8_36
    rcases r with _|r
    · exact c8_37
    rcases r with _|r
    · exact c8_38
    rcases r with _|r
    · exact c8_39
    rcases r with _|r
    · exact c8_40
    rcases r with _|r
    · exact c8_41
    rcases r with _|r
    · exact c8_42
    rcases r with _|r
    · exact c8_43
    rcases r with _|r
    · exact c8_44
    rcases r with _|r
    · exact c8_45
    rcases r with _|r
    · exact c8_46
    rcases r with _|r
    · exact c8_47
    rcases r with _|r
    · exact c8_48
    rcases r with _|r
    · exact c8_49
    rcases r with _|r
    · exact c8_50
    rcases r with _|r
    · exact c8_51
    rcases r with _|r
    · exact c8_52
    rcases r with _|r
    · exact c8_53
    rcases r with _|r
    · exact c8_54
    rcases r with _|r
    · exact c8_55
    rcases r with _|r
    · exact c8_56
    rcases r with _|r
    · exact c8_57
    rcases r with _|r
    · exact c8_58
    rcases r with _|r
    · exact c8_59
    rcases r with _|r
    · exact c8_60
    rcases r with _|r
    · exact c8_61
    rcases r with _|r
    · exact c8_62
    rcases r with _|r
    · exact c8_63
    rcases r with _|r
    · exact c8_64
    rcases r with _|r
    · exact c8_65
    rcases r with _|r
    · exact c8_66
    rcases r with _|r
    · exact c8_67
    rcases r with _|r
    · exact c8_68
    rcases r with _|r
    · exact c8_69
    rcases r with _|r
    · exact c8_70
    rcases r with _|r
    · exact c8_71
    rcases r with _|r
    · exact c8_72
    rcases r with _|r
    · exact c8_73
    rcases r with _|r
    · exact c8_74
    rcases r with _|r
    · exact c8_75
    rcases r with _|r
    · exact c8_76
    rcases r with _|r
    · exact c8_77
    rcases r with _|r
    · exact c8_78
    rcases r with _|r
    · exact c8_79
    rcases r with _|r
    · exact c8_80
    rcases r with _|r
    · exact c8_81
    rcases r with _|r
    · exact c8_82
    rcases r with _|r
    · exact c8_83
    omega
  · rcases r with _|r
    · exact c9_0
    rcases r with _|r
    · exact c9_1
    rcases r with _|r
    · exact c9_2
    rcases r with _|r
    · exact c9_3
    rcases r with _|r
    · exact c9_4
    rcases r with _|r
    · exact c9_5
    rcases r with _|r
    · exact c9_6
    rcases r with _|r
    · exact c9_7
    rcases r with _|r
    · exact c9_8
    rcases r with _|r
    · exact c9_9
    rcases r with _|r
    · exact c9_10
    rcases r with _|r
    · exact c9_11
    rcases r with _|r
    · exact c9_12
    rcases r with _|r
    · exact c9_13
    rcases r with _|r
    · exact c9_14
    rcases r with _|r
    · exact c9_15
    rcases r with _|r
    · exact c9_16
    rcases r with _|r
    · exact c9_17
    rcases r with _|r
    · exact c9_18
    rcases r with _|r
    · exact c9_19
    rcases r with _|r
    · exact c9_20
    rcases r with _|r
    · exact c9_21
    rcases r with _|r
    · exact c9_22
    rcases r with _|r
    · exact c9_23
    rcases r with _|r
    · exact c9_24
    rcases r with _|r
    · exact c9_25
    rcases r with _|r
    · exact c9_26
    rcases r with _|r
    · exact c9_27
    rcases r with _|r
    · exact c9_28
    rcases r with _|r
    · exact c9_29
    rcases r with _|r
    · exact c9_30
    rcases r with _|r
    · exact c9_31
    rcases r with _|r
    · exact c9_32
    rcases r with _|r
    · exact c9_33
    rcases r with _|r
    · exact c9_34
    rcases r with _|r
    · exact c9_35
    rcases r with _|r
    · exact c9_36
    rcases r with _|r
    · exact c9_37
    rcases r with _|r
    · exact c9_38
    rcases r with _|r
    · exact c9_39
    rcases r with _|r
    · exact c9_40
    rcases r with _|r
    · exact c9_41
    rcases r with _|r
    · exact c9_42
    rcases r with _|r
    · exact c9_43
    rcases r with _|r
    · exact c9_44
    rcases r with _|r
    · exact c9_45
    rcases r with _|r
    · exact c9_46
    rcases r with _|r
    · exact c9_47
    rcases r with _|r
    · exact c9_48
    rcases r with _|r
    · exact c9_49
    rcases r with _|r
    · exact c9_50
    rcases r with _|r
    · exact c9_51
    rcases r with _|r
    · exact c9_52
    rcases r with _|r
    · exact c9_53
    rcases r with _|r
    · exact c9_54
    rcases r with _|r
    · exact c9_55
    rcases r with _|r
    · exact c9_56
    rcases r with _|r
    · exact c9_57
    rcases r with _|r
    · exact c9_58
    rcases r with _|r
    · exact c9_59
    rcases r with _|r
    · exact c9_60
    rcases r with _|r
    · exact c9_61
    rcases r with _|r
    · exact c9_62
    rcases r with _|r
    · exact c9_63
    rcases r with _|r
    · exact c9_64
    rcases r with _|r
    · exact c9_65
    rcases r with _|r
    · exact c9_66
    rcases r with _|r
    · exact c9_67
    rcases r with _|r
    · exact c9_68
    rcases r with _|r
    · exact c9_69
    rcases r with _|r
    · exact c9_70
    rcases r with _|r
    · exact c9_71
    rcases r with _|r
    · exact c9_72
    rcases r with _|r
    · exact c9_73
    rcases r with _|r
    · exact c9_74
    rcases r with _|r
    · exact c9_75
    rcases r with _|r
    · exact c9_76
    rcases r with _|r
    · exact c9_77
    rcases r with _|r
    · exact c9_78
    rcases r with _|r
    · exact c9_79
    rcases r with _|r
    · exact c9_80
    rcases r with _|r
    · exact c9_81
    rcases r with _|r
    · exact c9_82
    rcases r with _|r
    · exact c9_83
    omega
  · rcases r with _|r
    · exact c10_0
    rcases r with _|r
    · exact c10_1
    rcases r with _|r
    · exact c10_2
    rcases r with _|r
    · exact c10_3
    rcases r with _|r
    · exact c10_4
    rcases r with _|r
    · exact c10_5
    rcases r with _|r
    · exact c10_6
    rcases r with _|r
    · exact c10_7
    rcases r with _|r
    · exact c10_8
    rcases r with _|r
    · exact c10_9
    rcases r with _|r
    · exact c10_10
    rcases r with _|r
    · exact c10_11
    rcases r with _|r
    · exact c10_12
    rcases r with _|r
    · exact c10_13
    rcases r with _|r
    · exact c10_14
    rcases r with _|r
    · exact c10_15
    rcases r with _|r
    · exact c10_16
    rcases r with _|r
    · exact c10_17
    rcases r with _|r
    · exact c10_18
    rcases r with _|r
    · exact c10_19
    rcases r with _|r
    · exact c10_20
    rcases r with _|r
    · exact c10_21
    rcases r with _|r
    · exact c10_22
    rcases r with _|r
    · exact c10_23
    rcases r with _|r
    · exact c10_24
    rcases r with _|r
    · exact c10_25
    rcases r with _|r
    · exact c10_26
    rcases r with _|r
    · exact c10_27
    rcases r with _|r
    · exact c10_28
    rcases r with _|r
    · exact c10_29
    rcases r with _|r
    · exact c10_30
    rcases r with _|r
    · exact c10_31
    rcases r with _|r
    · exact c10_32
    rcases r with _|r
    · exact c10_33
    rcases r with _|r
    · exact c10_34
    rcases r with _|r
    · exact c10_35
    rcases r with _|r
    · exact c10_36
    rcases r with _|r
    · exact c10_37
    rcases r with _|r
    · exact c10_38
    rcases r with _|r
    · exact c10_39
    rcases r with _|r
    · exact c10_40
    rcases r with _|r
    · exact c10_41
    rcases r with _|r
    · exact c10_42
    rcases r with _|r
    · exact c10_43
    rcases r with _|r
    · exact c10_44
    rcases r with _|r
    · exact c10_45
    rcases r with _|r
    · exact c10_46
    rcases r with _|r
    · exact c10_47
    rcases r with _|r
    · exact c10_48
    rcases r with _|r
    · exact c10_49
    rcases r with _|r
    · exact c10_50
    rcases r with _|r
    · exact c10_51
    rcases r with _|r
    · exact c10_52
    rcases r with _|r
    · exact c10_53
    rcases r with _|r
    · exact c10_54
    rcases r with _|r
    · exact c10_55
    rcases r with _|r
    · exact c10_56
    rcases r with _|r
    · exact c10_57
    rcases r with _|r
    · exact c10_58
    rcases r with _|r
    · exact c10_59
    rcases r with _|r
    · exact c10_60
    rcases r with _|r
    · exact c10_61
    rcases r with _|r
    · exact c10_62
    rcases r with _|r
    · exact c10_63
    rcases r with _|r
    · exact c10_64
    rcases r with _|r
    · exact c10_65
    rcases r with _|r
    · exact c10_66
    rcases r with _|r
    · exact c10_67
    rcases r with _|r
    · exact c10_68
    rcases r with _|r
    · exact c10_69
    rcases r with _|r
    · exact c10_70
    rcases r with _|r
    · exact c10_71
    rcases r with _|r
    · exact c10_72
    rcases r with _|r
    · exact c10_73
    rcases r with _|r
    · exact c10_74
    rcases r with _|r
    · exact c10_75
    rcases r with _|r
    · exact c10_76
    rcases r with _|r
    · exact c10_77
    rcases r with _|r
    · exact c10_78
    rcases r with _|r
    · exact c10_79
    rcases r with _|r
    · exact c10_80
    rcases r with _|r
    · exact c10_81
    rcases r with _|r
    · exact c10_82
    rcases r with _|r
    · exact c10_83
    omega
  · rcases r with _|r
    · exact c11_0
    rcases r with _|r
    · exact c11_1
    rcases r with _|r
    · exact c11_2
    rcases r with _|r
    · exact c11_3
    rcases r with _|r
    · exact c11_4
    rcases r with _|r
    · exact c11_5
    rcases r with _|r
    · exact c11_6
    rcases r with _|r
    · exact c11_7
    rcases r with _|r
    · exact c11_8
    rcases r with _|r
    · exact c11_9
    rcases r with _|r
    · exact c11_10
    rcases r with _|r
    · exact c11_11
    rcases r with _|r
    · exact c11_12
    rcases r with _|r
    · exact c11_13
    rcases r with _|r
    · exact c11_14
    rcases r with _|r
    · exact c11_15
    rcases r with _|r
    · exact c11_16
    rcases r with _|r
    · exact c11_17
    rcases r with _|r
    · exact c11_18
    rcases r with _|r
    · exact c11_19
    rcases r with _|r
    · exact c11_20
    rcases r with _|r
    · exact c11_21
    rcases r with _|r
    · exact c11_22
    rcases r with _|r
    · exact c11_23
    rcases r with _|r
    · exact c11_24
    rcases r with _|r
    · exact c11_25
    rcases r with _|r
    · exact c11_26
    rcases r with _|r
    · exact c11_27
    rcases r with _|r
    · exact c11_28
    rcases r with _|r
    · exact c11_29
    rcases r with _|r
    · exact c11_30
    rcases r with _|r
    · exact c11_31
    rcases r with _|r
    · exact c11_32
    rcases r with _|r
    · exact c11_33
    rcases r with _|r
    · exact c11_34
    rcases r with _|r
    · exact c11_35
    rcases r with _|r
    · exact c11_36
    rcases r with _|r
    · exact c11_37
    rcases r with _|r
    · exact c11_38
    rcases r with _|r
    · exact c11_39
    rcases r with _|r
    · exact c11_40
    rcases r with _|r
    · exact c11_41
    rcases r with _|r
    · exact c11_42
    rcases r with _|r
    · exact c11_43
    rcases r with _|r
    · exact c11_44
    rcases r with _|r
    · exact c11_45
    rcases r with _|r
    · exact c11_46
    rcases r with _|r
    · exact c11_47
    rcases r with _|r
    · exact c11_48
    rcases r with _|r
    · exact c11_49
    rcases r with _|r
    · exact c11_50
    rcases r with _|r
    · exact c11_51
    rcases r with _|r
    · exact c11_52
    rcases r with _|r
    · exact c11_53
    rcases r with _|r
    · exact c11_54
    rcases r with _|r
    · exact c11_55
    rcases r with _|r
    · exact c11_56
    rcases r with _|r
    · exact c11_57
    rcases r with _|r
    · exact c11_58
    rcases r with _|r
    · exact c11_59
    rcases r with _|r
    · exact c11_60
    rcases r with _|r
    · exact c11_61
    rcases r with _|r
    · exact c11_62
    rcases r with _|r
    · exact c11_63
    rcases r with _|r
    · exact c11_64
    rcases r with _|r
    · exact c11_65
    rcases r with _|r
    · exact c11_66
    rcases r with _|r
    · exact c11_67
    rcases r with _|r
    · exact c11_68
    rcases r with _|r
    · exact c11_69
    rcases r with _|r
    · exact c11_70
    rcases r with _|r
    · exact c11_71
    rcases r with _|r
    · exact c11_72
    rcases r with _|r
    · exact c11_73
    rcases r with _|r
    · exact c11_74
    rcases r with _|r
    · exact c11_75
    rcases r with _|r
    · exact c11_76
    rcases r with _|r
    · exact c11_77
    rcases r with _|r
    · exact c11_78
    rcases r with _|r
    · exact c11_79
    rcases r with _|r
    · exact c11_80
    rcases r with _|r
    · exact c11_81
    rcases r with _|r
    · exact c11_82
    rcases r with _|r
    · exact c11_83
    omega
  · rcases r with _|r
    · exact c12_0
    rcases r with _|r
    · exact c12_1
    rcases r with _|r
    · exact c12_2
    rcases r with _|r
    · exact c12_3
    rcases r with _|r
    · exact c12_4
    rcases r with _|r
    · exact c12_5
    rcases r with _|r
    · exact c12_6
    rcases r with _|r
    · exact c12_7
    rcases r with _|r
    · exact c12_8
    rcases r with _|r
    · exact c12_9
    rcases r with _|r
    · exact c12_10
    rcases r with _|r
    · exact c12_11
    rcases r with _|r
    · exact c12_12
    rcases r with _|r
    · exact c12_13
    rcases r with _|r
    · exact c12_14
    rcases r with _|r
    · exact c12_15
    rcases r with _|r
    · exact c12_16
    rcases r with _|r
    · exact c12_17
    rcases r with _|r
    · exact c12_18
    rcases r with _|r
    · exact c12_19
    rcases r with _|r
    · exact c12_20
    rcases r with _|r
    · exact c12_21
    rcases r with _|r
    · exact c12_22
    rcases r with _|r
    · exact c12_23
    rcases r with _|r
    · exact c12_24
    rcases r with _|r
    · exact c12_25
    rcases r with _|r
    · exact c12_26
    rcases r with _|r
    · exact c12_27
    rcases r with _|r
    · exact c12_28
    rcases r with _|r
    · exact c12_29
    rcases r with _|r
    · exact c12_30
    rcases r with _|r
    · exact c12_31
    rcases r with _|r
    · exact c12_32
    rcases r with _|r
    · exact c12_33
    rcases r with _|r
    · exact c12_34
    rcases r with _|r
    · exact c12_35
    rcases r with _|r
    · exact c12_36
    rcases r with _|r
    · exact c12_37
    rcases r with _|r
    · exact c12_38
    rcases r with _|r
    · exact c12_39
    rcases r with _|r
    · exact c12_40
    rcases r with _|r
    · exact c12_41
    rcases r with _|r
    · exact c12_42
    rcases r with _|r
    · exact c12_43
    rcases r with _|r
    · exact c12_44
    rcases r with _|r
    · exact c12_45
    rcases r with _|r
    · exact c12_46
    rcases r with _|r
    · exact c12_47
    rcases r with _|r
    · exact c12_48
    rcases r with _|r
    · exact c12_49
    rcases r with _|r
    · exact c12_50
    rcases r with _|r
    · exact c12_51
    rcases r with _|r
    · exact c12_52
    rcases r with _|r
    · exact c12_53
    rcases r with _|r
    · exact c12_54
    rcases r with _|r
    · exact c12_55
    rcases r with _|r
    · exact c12_56
    rcases r with _|r
    · exact c12_57
    rcases r with _|r
    · exact c12_58
    rcases r with _|r
    · exact c12_59
    rcases r with _|r
    · exact c12_60
    rcases r with _|r
    · exact c12_61
    rcases r with _|r
    · exact c12_62
    rcases r with _|r
    · exact c12_63
    rcases r with _|r
    · exact c12_64
    rcases r with _|r
    · exact c12_65
    rcases r with _|r
    · exact c12_66
    rcases r with _|r
    · exact c12_67
    rcases r with _|r
    · exact c12_68
    rcases r with _|r
    · exact c12_69
    rcases r with _|r
    · exact c12_70
    rcases r with _|r
    · exact c12_71
    rcases r with _|r
    · exact c12_72
    rcases r with _|r
    · exact c12_73
    rcases r with _|r
    · exact c12_74
    rcases r with _|r
    · exact c12_75
    rcases r with _|r
    · exact c12_76
    rcases r with _|r
    · exact c12_77
    rcases r with _|r
    · exact c12_78
    rcases r with _|r
    · exact c12_79
    rcases r with _|r
    · exact c12_80
    rcases r with _|r
    · exact c12_81
    rcases r with _|r
    · exact c12_82
    rcases r with _|r
    · exact c12_83
    omega
  · rcases r with _|r
    · exact c13_0
    rcases r with _|r
    · exact c13_1
    rcases r with _|r
    · exact c13_2
    rcases r with _|r
    · exact c13_3
    rcases r with _|r
    · exact c13_4
    rcases r with _|r
    · exact c13_5
    rcases r with _|r
    · exact c13_6
    rcases r with _|r
    · exact c13_7
    rcases r with _|r
    · exact c13_8
    rcases r with _|r
    · exact c13_9
    rcases r with _|r
    · exact c13_10
    rcases r with _|r
    · exact c13_11
    rcases r with _|r
    · exact c13_12
    rcases r with _|r
    · exact c13_13
    rcases r with _|r
    · exact c13_14
    rcases r with _|r
    · exact c13_15
    rcases r with _|r
    · exact c13_16
    rcases r with _|r
    · exact c13_17
    rcases r with _|r
    · exact c13_18
    rcases r with _|r
    · exact c13_19
    rcases r with _|r
    · exact c13_20
    rcases r with _|r
    · exact c13_21
    rcases r with _|r
    · exact c13_22
    rcases r with _|r
    · exact c13_23
    rcases r with _|r
    · exact c13_24
    rcases r with _|r
    · exact c13_25
    rcases r with _|r
    · exact c13_26
    rcases r with _|r
    · exact c13_27
    rcases r with _|r
    · exact c13_28
    rcases r with _|r
    · exact c13_29
    rcases r with _|r
    · exact c13_30
    rcases r with _|r
    · exact c13_31
    rcases r with _|r
    · exact c13_32
    rcases r with _|r
    · exact c13_33
    rcases r with _|r
    · exact c13_34
    rcases r with _|r
    · exact c13_35
    rcases r with _|r
    · exact c13_36
    rcases r with _|r
    · exact c13_37
    rcases r with _|r
    · exact c13_38
    rcases r with _|r
    · exact c13_39
    rcases r with _|r
    · exact c13_40
    rcases r with _|r
    · exact c13_41
    rcases r with _|r
    · exact c13_42
    rcases r with _|r
    · exact c13_43
    rcases r with _|r
    · exact c13_44
    rcases r with _|r
    · exact c13_45
    rcases r with _|r
    · exact c13_46
    rcases r with _|r
    · exact c13_47
    rcases r with _|r
    · exact c13_48
    rcases r with _|r
    · exact c13_49
    rcases r with _|r
    · exact c13_50
    rcases r with _|r
    · exact c13_51
    rcases r with _|r
    · exact c13_52
    rcases r with _|r
    · exact c13_53
    rcases r with _|r
    · exact c13_54
    rcases r with _|r
    · exact c13_55
    rcases r with _|r
    · exact c13_56
    rcases r with _|r
    · exact c13_57
    rcases r with _|r
    · exact c13_58
    rcases r with _|r
    · exact c13_59
    rcases r with _|r
    · exact c13_60
    rcases r with _|r
    · exact c13_61
    rcases r with _|r
    · exact c13_62
    rcases r with _|r
    · exact c13_63
    rcases r with _|r
    · exact c13_64
    rcases r with _|r
    · exact c13_65
    rcases r with _|r
    · exact c13_66
    rcases r with _|r
    · exact c13_67
    rcases r with _|r
    · exact c13_68
    rcases r with _|r
    · exact c13_69
    rcases r with _|r
    · exact c13_70
    rcases r with _|r
    · exact c13_71
    rcases r with _|r
    · exact c13_72
    rcases r with _|r
    · exact c13_73
    rcases r with _|r
    · exact c13_74
    rcases r with _|r
    · exact c13_75
    rcases r with _|r
    · exact c13_76
    rcases r with _|r
    · exact c13_77
    rcases r with _|r
    · exact c13_78
    rcases r with _|r
    · exact c13_79
    rcases r with _|r
    · exact c13_80
    rcases r with _|r
    · exact c13_81
    rcases r with _|r
    · exact c13_82
    rcases r with _|r
    · exact c13_83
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
  · rcases r with _|r
    · exact c15_0
    rcases r with _|r
    · exact c15_1
    rcases r with _|r
    · exact c15_2
    rcases r with _|r
    · exact c15_3
    rcases r with _|r
    · exact c15_4
    rcases r with _|r
    · exact c15_5
    rcases r with _|r
    · exact c15_6
    rcases r with _|r
    · exact c15_7
    rcases r with _|r
    · exact c15_8
    rcases r with _|r
    · exact c15_9
    rcases r with _|r
    · exact c15_10
    rcases r with _|r
    · exact c15_11
    rcases r with _|r
    · exact c15_12
    rcases r with _|r
    · exact c15_13
    rcases r with _|r
    · exact c15_14
    rcases r with _|r
    · exact c15_15
    rcases r with _|r
    · exact c15_16
    rcases r with _|r
    · exact c15_17
    rcases r with _|r
    · exact c15_18
    rcases r with _|r
    · exact c15_19
    rcases r with _|r
    · exact c15_20
    rcases r with _|r
    · exact c15_21
    rcases r with _|r
    · exact c15_22
    rcases r with _|r
    · exact c15_23
    rcases r with _|r
    · exact c15_24
    rcases r with _|r
    · exact c15_25
    rcases r with _|r
    · exact c15_26
    rcases r with _|r
    · exact c15_27
    rcases r with _|r
    · exact c15_28
    rcases r with _|r
    · exact c15_29
    rcases r with _|r
    · exact c15_30
    rcases r with _|r
    · exact c15_31
    rcases r with _|r
    · exact c15_32
    rcases r with _|r
    · exact c15_33
    rcases r with _|r
    · exact c15_34
    rcases r with _|r
    · exact c15_35
    rcases r with _|r
    · exact c15_36
    rcases r with _|r
    · exact c15_37
    rcases r with _|r
    · exact c15_38
    rcases r with _|r
    · exact c15_39
    rcases r with _|r
    · exact c15_40
    rcases r with _|r
    · exact c15_41
    rcases r with _|r
    · exact c15_42
    rcases r with _|r
    · exact c15_43
    rcases r with _|r
    · exact c15_44
    rcases r with _|r
    · exact c15_45
    rcases r with _|r
    · exact c15_46
    rcases r with _|r
    · exact c15_47
    rcases r with _|r
    · exact c15_48
    rcases r with _|r
    · exact c15_49
    rcases r with _|r
    · exact c15_50
    rcases r with _|r
    · exact c15_51
    rcases r with _|r
    · exact c15_52
    rcases r with _|r
    · exact c15_53
    rcases r with _|r
    · exact c15_54
    rcases r with _|r
    · exact c15_55
    rcases r with _|r
    · exact c15_56
    rcases r with _|r
    · exact c15_57
    rcases r with _|r
    · exact c15_58
    rcases r with _|r
    · exact c15_59
    rcases r with _|r
    · exact c15_60
    rcases r with _|r
    · exact c15_61
    rcases r with _|r
    · exact c15_62
    rcases r with _|r
    · exact c15_63
    rcases r with _|r
    · exact c15_64
    rcases r with _|r
    · exact c15_65
    rcases r with _|r
    · exact c15_66
    rcases r with _|r
    · exact c15_67
    rcases r with _|r
    · exact c15_68
    rcases r with _|r
    · exact c15_69
    rcases r with _|r
    · exact c15_70
    rcases r with _|r
    · exact c15_71
    rcases r with _|r
    · exact c15_72
    rcases r with _|r
    · exact c15_73
    rcases r with _|r
    · exact c15_74
    rcases r with _|r
    · exact c15_75
    rcases r with _|r
    · exact c15_76
    rcases r with _|r
    · exact c15_77
    rcases r with _|r
    · exact c15_78
    rcases r with _|r
    · exact c15_79
    rcases r with _|r
    · exact c15_80
    rcases r with _|r
    · exact c15_81
    rcases r with _|r
    · exact c15_82
    rcases r with _|r
    · exact c15_83
    omega
#print axioms covered
end CountLift.Header.Cert
