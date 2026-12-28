import WaveCycle
open Ruliology.CellularAutomata Endpoint
namespace WaveReturn
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private theorem s6_0_0 : Checked 8 16 183 183 :=
  chunk (as:=[165, 171, 73, 23, 133, 11, 233, 247, 101, 107, 137, 215, 197, 75, 169, 183]) (by decide +kernel)
private theorem c6_0 : Stop 0 (ChainBand.band[6]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s6_0_0)
private theorem s6_1_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c6_1 : Stop 1 (ChainBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_1_0)
private theorem s6_2_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c6_2 : Stop 2 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_2_0)
private theorem s6_3_0 : Checked 4 1 14 14 :=
  chunk (as:=[14]) (by decide +kernel)
private theorem c6_3 : Stop 3 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_3_0)
private theorem s6_4_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c6_4 : Stop 4 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_4_0)
private theorem s6_5_0 : Checked 6 1 54 54 :=
  chunk (as:=[54]) (by decide +kernel)
private theorem c6_5 : Stop 5 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_5_0)
private theorem s6_6_0 : Checked 10 4 470 470 :=
  chunk (as:=[598, 214, 854, 470]) (by decide +kernel)
private theorem c6_6 : Stop 6 (ChainBand.band[6]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_6_0)
private theorem s6_7_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c6_7 : Stop 7 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_7_0)
private theorem s6_8_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c6_8 : Stop 8 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_8_0)
private theorem s6_9_0 : Checked 10 1 790 790 :=
  chunk (as:=[790]) (by decide +kernel)
private theorem c6_9 : Stop 9 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_9_0)
private theorem s6_10_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c6_10 : Stop 10 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_10_0)
private theorem s6_11_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c6_11 : Stop 11 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_11_0)
private theorem s6_12_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c6_12 : Stop 12 (ChainBand.band[6]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_12_0)
private theorem s6_13_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c6_13 : Stop 13 (ChainBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_13_0)
private theorem s6_14_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c6_14 : Stop 14 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_14_0)
private theorem s6_15_0 : Checked 16 1 61718 61718 :=
  chunk (as:=[61718]) (by decide +kernel)
private theorem c6_15 : Stop 15 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_15_0)
private theorem s6_16_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c6_16 : Stop 16 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_16_0)
private theorem s6_17_0 : Checked 18 1 225558 225558 :=
  chunk (as:=[225558]) (by decide +kernel)
private theorem c6_17 : Stop 17 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_17_0)
private theorem s6_18_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c6_18 : Stop 18 (ChainBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_18_0)
private theorem s6_19_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c6_19 : Stop 19 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_19_0)
private theorem s6_20_0 : Checked 21 1 1929494 1929494 :=
  chunk (as:=[1929494]) (by decide +kernel)
private theorem c6_20 : Stop 20 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_20_0)
private theorem s6_21_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c6_21 : Stop 21 (ChainBand.band[6]!) :=
  stop (d:=6) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_21_0)
private theorem s6_22_0 : Checked 28 4 233664790 233664790 :=
  chunk (as:=[267219222, 32338198, 65892630, 233664790]) (by decide +kernel)
private theorem c6_22 : Stop 22 (ChainBand.band[6]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_22_0)
private theorem s6_23_0 : Checked 32 16 1542287638 1542287638 :=
  chunk (as:=[4125978902, 938307862, 4193087766, 4226642198, 3589107990, 2548920598, 1508733206, 2616029462, 904753430, 4159533334, 3119345942, 3152900374, 2515366166, 3622662422, 2582475030, 1542287638]) (by decide +kernel)
private theorem c6_23 : Stop 23 (ChainBand.band[6]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s6_23_0)
private theorem s6_24_0 : Checked 34 32 3085791510 3085791510 :=
  chunk (as:=[2045604118, 10669093142, 5736591638, 4696404246, 12246151446, 9058480406, 15937138966, 10601984278, 971862294, 5300384022, 8957817110, 1475178774, 9024925974, 16574673174, 1978495254, 15970693398, 14930506006, 14964060438, 10031558934, 8991371542, 16541118742, 13353447702, 11642171670, 14896951574, 13856764182, 9595351318, 13252784406, 14360080662, 4729958678, 12279705878, 6273462550, 3085791510]) (by decide +kernel)
private theorem c6_24 : Stop 24 (ChainBand.band[6]!) :=
  stop (d:=10) (n:=32) (by decide) (close (by decide) (by decide +kernel) s6_24_0)
private theorem s6_25_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c6_25 : Stop 25 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_25_0)
private theorem s6_26_0 : Checked 27 1 116224278 116224278 :=
  chunk (as:=[116224278]) (by decide +kernel)
private theorem c6_26 : Stop 26 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_26_0)
private theorem s6_27_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c6_27 : Stop 27 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_27_0)
private theorem s6_28_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c6_28 : Stop 28 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_28_0)
private theorem s6_29_0 : Checked 30 1 854421782 854421782 :=
  chunk (as:=[854421782]) (by decide +kernel)
private theorem c6_29 : Stop 29 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_29_0)
private theorem s6_30_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c6_30 : Stop 30 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_30_0)
private theorem s6_31_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c6_31 : Stop 31 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_31_0)
private theorem s6_32_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c6_32 : Stop 32 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_32_0)
private theorem s6_33_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c6_33 : Stop 33 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_33_0)
private theorem s6_34_0 : Checked 35 1 27161096470 27161096470 :=
  chunk (as:=[27161096470]) (by decide +kernel)
private theorem c6_34 : Stop 34 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_34_0)
private theorem s6_35_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c6_35 : Stop 35 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_35_0)
private theorem s6_36_0 : Checked 44 16 12585645469974 12585645469974 :=
  chunk (as:=[3102357680406, 15059546632470, 9974305354006, 14784668725526, 14097473958166, 12860523376918, 12173328609558, 16983691981078, 7500404191510, 10661500121366, 5576258842902, 1590529192214, 903334424854, 8462476865814, 16571375120662, 12585645469974]) (by decide +kernel)
private theorem c6_36 : Stop 36 (ChainBand.band[6]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s6_36_0)
private theorem s6_37_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c6_37 : Stop 37 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_37_0)
private theorem s6_38_0 : Checked 39 1 422298087702 422298087702 :=
  chunk (as:=[422298087702]) (by decide +kernel)
private theorem c6_38 : Stop 38 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_38_0)
private theorem s6_39_0 : Checked 56 32 22055800917553430 8545002035441942 :=
  chunk (as:=[47151054309912854, 66511255051792662, 62227557749977366, 48092236263289110, 66713565191303446, 51733818774483222, 68279269749256470, 36411024729796886, 38425330031882518, 68481579888767254, 58005433099317526, 58506810401583382, 63054390494064918, 17675346592493846, 39287347148058902, 14174501569655062, 39269754962014486, 60881755517579542, 36331859892597014, 51469935983816982, 2537270501273878, 55111518495011094, 17613773941338390, 33033325009269014, 8026032547131670, 51593081286127894, 5088137477714198, 70891709376852246, 30403293195628822, 21053046313021718, 11139849476993302, 8545002035441942]) (by decide +kernel)
private theorem s6_39_1 : Checked 56 32 8545002035441942 4041402408071446 :=
  chunk (as:=[60661853192024342, 25978858405458198, 39709559613124886, 34581437381177622, 53202766309191958, 29215820637630742, 27746873102922006, 58929022866649366, 24914531149771030, 63977980261396758, 53501833471947030, 72017609283694870, 49543591611953430, 67214942493569302, 16769349011206422, 27685300451766550, 25758956079902998, 47370956635468054, 40835459519967510, 1930340082741526, 34062467892867350, 68622317377122582, 49138971332931862, 46544123891380502, 48558429193466134, 20067883894534422, 36613334869307670, 66388109749481750, 7885295058776342, 61585442959356182, 15643449104363798, 4041402408071446]) (by decide +kernel)
private theorem s6_39_2 : Checked 56 32 4041402408071446 26559400544923926 :=
  chunk (as:=[29136655800430870, 12468059523346710, 44213159240495382, 30077837753807126, 12670369662857494, 33719420265001238, 50264871239774486, 54425423239278870, 20410931522400534, 50467181379285270, 3962237570871574, 4463614873137430, 45039991984582934, 35689745101975830, 21272948638576918, 32188900079137046, 57284153471496470, 42867357008097558, 18317461383115030, 69484334493298966, 20551669010755862, 37097119985529110, 71656969469784342, 51047723518750998, 26040431056613654, 69607479795609878, 23102535987196182, 52877310867370262, 48417691705110806, 39067444822503702, 65183045005439254, 26559400544923926]) (by decide +kernel)
private theorem s6_39_3 : Checked 56 32 26559400544923926 22055800917553430 :=
  chunk (as:=[6618657663578390, 7964459895976214, 21695161103642902, 52595835890659606, 71217164818673942, 47230219147112726, 9732474593440022, 4885827338203414, 42928929659253014, 9934784732950806, 35487434962465046, 54003210774212886, 31529193102471446, 13171746965123350, 70812544539652374, 45699698961248534, 43773354589384982, 65385355144950038, 22821061010485526, 19944738592223510, 52076866402349334, 14579121848676630, 67153369842413846, 28529725381898518, 30544030683984150, 38082282404016406, 18598936359825686, 48373711239999766, 25899693568258326, 7542247430910230, 33657847613845782, 22055800917553430]) (by decide +kernel)
private theorem c6_39 : Stop 39 (ChainBand.band[6]!) :=
  stop (d:=17) (n:=128) (by decide) (close (by decide) (by decide +kernel) (link (link s6_39_0 s6_39_1) (link s6_39_2 s6_39_3)))
private theorem s6_40_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c6_40 : Stop 40 (ChainBand.band[6]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_40_0)
private theorem s6_41_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c6_41 : Stop 41 (ChainBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_41_0)
private theorem s6_42_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c6_42 : Stop 42 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_42_0)
private theorem s6_43_0 : Checked 44 1 17189850411286 17189850411286 :=
  chunk (as:=[17189850411286]) (by decide +kernel)
private theorem c6_43 : Stop 43 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_43_0)
private theorem s6_44_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c6_44 : Stop 44 (ChainBand.band[6]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_44_0)
private theorem s6_45_0 : Checked 58 32 258666305168437526 258666305168437526 :=
  chunk (as:=[260355155028701462, 122432416440480022, 214193258848153878, 15471925290430742, 179290361736032534, 239526006752112918, 43056473008075030, 96536718583099670, 26167974405435670, 68389220912034070, 160150063319707926, 33486323799912726, 233333557264478486, 113425217185739030, 277243653631340822, 186608711130509590, 188297560990773526, 194490010478407958, 142135664810225942, 231644707404214550, 251347955773960470, 167468412714184982, 115114067046002966, 24479124545171734, 98225568443363606, 284562003025817878, 88092469281779990, 105543917837840662, 17160775150694678, 185482811223666966, 61070871517557014, 258666305168437526]) (by decide +kernel)
private theorem c6_45 : Stop 45 (ChainBand.band[6]!) :=
  stop (d:=13) (n:=32) (by decide) (close (by decide) (by decide +kernel) s6_45_0)
private theorem s6_46_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c6_46 : Stop 46 (ChainBand.band[6]!) :=
  stop (d:=8) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_46_0)
private theorem s6_47_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c6_47 : Stop 47 (ChainBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_47_0)
private theorem s6_48_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c6_48 : Stop 48 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_48_0)
private theorem s6_49_0 : Checked 50 1 1116701478187286 1116701478187286 :=
  chunk (as:=[1116701478187286]) (by decide +kernel)
private theorem c6_49 : Stop 49 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_49_0)
private theorem s6_50_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c6_50 : Stop 50 (ChainBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_50_0)
private theorem s6_51_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c6_51 : Stop 51 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_51_0)
private theorem s6_52_0 : Checked 53 1 8435050872664342 8435050872664342 :=
  chunk (as:=[8435050872664342]) (by decide +kernel)
private theorem c6_52 : Stop 52 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_52_0)
private theorem s6_53_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c6_53 : Stop 53 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_53_0)
private theorem s6_54_0 : Checked 59 4 418262616963379478 418262616963379478 :=
  chunk (as:=[21945849754775830, 57974646773739798, 382233819944415510, 418262616963379478]) (by decide +kernel)
private theorem c6_54 : Stop 54 (ChainBand.band[6]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_54_0)
private theorem s6_55_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c6_55 : Stop 55 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_55_0)
private theorem s6_56_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c6_56 : Stop 56 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_56_0)
private theorem s6_57_0 : Checked 58 1 220104233359077654 220104233359077654 :=
  chunk (as:=[220104233359077654]) (by decide +kernel)
private theorem c6_57 : Stop 57 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_57_0)
private theorem s6_58_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c6_58 : Stop 58 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_58_0)
private theorem s6_59_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c6_59 : Stop 59 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_59_0)
private theorem s6_60_0 : Checked 68 16 211060624388336218390 211060624388336218390 :=
  chunk (as:=[130356119065856930070, 3534753559103762710, 61180828789446111510, 100380159946078908694, 167249607213276033302, 40428241706522865942, 98074316936865214742, 137273648093498011926, 56569142771018723606, 224895682443618382102, 134967805084284317974, 26593183651240702230, 93462630918437826838, 114215218001361072406, 171861293231703421206, 211060624388336218390]) (by decide +kernel)
private theorem c6_60 : Stop 60 (ChainBand.band[6]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s6_60_0)
private theorem s6_61_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c6_61 : Stop 61 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_61_0)
private theorem s6_62_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c6_62 : Stop 62 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_62_0)
private theorem s6_63_0 : Checked 64 1 13911047100565385494 13911047100565385494 :=
  chunk (as:=[13911047100565385494]) (by decide +kernel)
private theorem c6_63 : Stop 63 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_63_0)
private theorem s6_64_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c6_64 : Stop 64 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_64_0)
private theorem s6_65_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c6_65 : Stop 65 (ChainBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_65_0)
private theorem s6_66_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c6_66 : Stop 66 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_66_0)
private theorem s6_67_0 : Checked 68 1 262942092095644332310 262942092095644332310 :=
  chunk (as:=[262942092095644332310]) (by decide +kernel)
private theorem c6_67 : Stop 67 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_67_0)
private theorem s6_68_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c6_68 : Stop 68 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_68_0)
private theorem s6_69_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c6_69 : Stop 69 (ChainBand.band[6]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_69_0)
private theorem s6_70_0 : Checked 76 4 65638203089322295259414 65638203089322295259414 :=
  chunk (as:=[37304004192104423977238, 8969805294886552695062, 56193470123583004832022, 65638203089322295259414]) (by decide +kernel)
private theorem c6_70 : Stop 70 (ChainBand.band[6]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_70_0)
private theorem s6_71_0 : Checked 76 4 56193470123583004832022 56193470123583004832022 :=
  chunk (as:=[65638203089322295259414, 37304004192104423977238, 8969805294886552695062, 56193470123583004832022]) (by decide +kernel)
private theorem c6_71 : Stop 71 (ChainBand.band[6]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_71_0)
private theorem s6_72_0 : Checked 76 4 37304004192104423977238 37304004192104423977238 :=
  chunk (as:=[8969805294886552695062, 56193470123583004832022, 65638203089322295259414, 37304004192104423977238]) (by decide +kernel)
private theorem c6_72 : Stop 72 (ChainBand.band[6]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_72_0)
private theorem s6_73_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c6_73 : Stop 73 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_73_0)
private theorem s6_74_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c6_74 : Stop 74 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_74_0)
private theorem s6_75_0 : Checked 82 4 2082088691274660801507606 2082088691274660801507606 :=
  chunk (as:=[268699961852717039448342, 873162871660031626801430, 1477625781467346214154518, 2082088691274660801507606]) (by decide +kernel)
private theorem c6_75 : Stop 75 (ChainBand.band[6]!) :=
  stop (d:=7) (n:=4) (by decide) (close (by decide) (by decide +kernel) s6_75_0)
private theorem s6_76_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c6_76 : Stop 76 (ChainBand.band[6]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_76_0)
private theorem s6_77_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c6_77 : Stop 77 (ChainBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_77_0)
private theorem s6_78_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c6_78 : Stop 78 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_78_0)
private theorem s6_79_0 : Checked 80 1 1175394326563688920477974 1175394326563688920477974 :=
  chunk (as:=[1175394326563688920477974]) (by decide +kernel)
private theorem c6_79 : Stop 79 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_79_0)
private theorem s6_80_0 : Checked 94 32 8887384631403895437598224662 8887384631403895437598224662 :=
  chunk (as:=[5753848906962776616759816470, 6024648290556453551893999894, 5676477654507440349578621206, 840774376048923650753917206, 3896938848034706204411130134, 2929798192343002864646189334, 14961027949147792411322052886, 7649444592118515162699100438, 2040028789106635792062443798, 2310828172700312727196627222, 4438537615222060074679496982, 9506354651046585575047786774, 5134878887320086479310254358, 1691858153057622589747065110, 11247207831291651586624680214, 3935624474262374338001727766, 802088749821255517163319574, 1072888133414932452297502998, 724717497365919249982124310, 5792534533190444750350414102, 18752219319459269503200620822, 7881558349484523964242686230, 105747477723229112532562198, 12601204749260036262295597334, 6991788946248156891658940694, 7262588329841833826793124118, 19293818086646623373468987670, 4554594493905064475451289878, 183118730178565379713757462, 16547138624482185888536555798, 6295447674150130487028183318, 8887384631403895437598224662]) (by decide +kernel)
private theorem c6_80 : Stop 80 (ChainBand.band[6]!) :=
  stop (d:=14) (n:=32) (by decide) (close (by decide) (by decide +kernel) s6_80_0)
private theorem s6_81_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c6_81 : Stop 81 (ChainBand.band[6]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_81_0)
private theorem s6_82_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c6_82 : Stop 82 (ChainBand.band[6]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_82_0)
private theorem s6_83_0 : Checked 84 1 18704818710975811953717526 18704818710975811953717526 :=
  chunk (as:=[18704818710975811953717526]) (by decide +kernel)
private theorem c6_83 : Stop 83 (ChainBand.band[6]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s6_83_0)
private theorem s14_0_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c14_0 : Stop 0 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_0_0)
private theorem s14_1_0 : Checked 2 1 0 0 :=
  chunk (as:=[0]) (by decide +kernel)
private theorem c14_1 : Stop 1 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_1_0)
private theorem s14_2_0 : Checked 3 1 2 2 :=
  chunk (as:=[2]) (by decide +kernel)
private theorem c14_2 : Stop 2 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_2_0)
private theorem s14_3_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c14_3 : Stop 3 (ChainBand.band[14]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_3_0)
private theorem s14_4_0 : Checked 5 1 6 6 :=
  chunk (as:=[6]) (by decide +kernel)
private theorem c14_4 : Stop 4 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_4_0)
private theorem s14_5_0 : Checked 10 4 598 598 :=
  chunk (as:=[214, 854, 470, 598]) (by decide +kernel)
private theorem c14_5 : Stop 5 (ChainBand.band[14]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_5_0)
private theorem s14_6_0 : Checked 8 1 150 150 :=
  chunk (as:=[150]) (by decide +kernel)
private theorem c14_6 : Stop 6 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_6_0)
private theorem s14_7_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c14_7 : Stop 7 (ChainBand.band[14]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_7_0)
private theorem s14_8_0 : Checked 9 1 22 22 :=
  chunk (as:=[22]) (by decide +kernel)
private theorem c14_8 : Stop 8 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_8_0)
private theorem s14_9_0 : Checked 11 1 1302 1302 :=
  chunk (as:=[1302]) (by decide +kernel)
private theorem c14_9 : Stop 9 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_9_0)
private theorem s14_10_0 : Checked 12 1 2326 2326 :=
  chunk (as:=[2326]) (by decide +kernel)
private theorem c14_10 : Stop 10 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_10_0)
private theorem s14_11_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c14_11 : Stop 11 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_11_0)
private theorem s14_12_0 : Checked 26 32 60629270 14491926 :=
  chunk (as:=[45105430, 62021910, 57082134, 38215958, 32915734, 13132054, 16843030, 33628438, 6570262, 54419734, 53149974, 57876758, 51003670, 33317142, 66388246, 32317718, 4210966, 8544534, 7799062, 49750294, 50741526, 14180630, 38863126, 7414038, 66339094, 26108182, 8061206, 10690838, 3817750, 13394198, 21299478, 14491926]) (by decide +kernel)
private theorem s14_12_1 : Checked 26 32 14491926 10297622 :=
  chunk (as:=[24133910, 24273174, 2556182, 25633046, 3555606, 8937750, 29425942, 37822742, 19153174, 8282390, 23789846, 20128022, 55197974, 12345622, 3473686, 19734806, 58736918, 37904662, 11993366, 20390166, 4604182, 51929366, 59834646, 28385558, 62144790, 47079702, 45809942, 6496534, 41566486, 59531542, 17105174, 10297622]) (by decide +kernel)
private theorem s14_12_2 : Checked 26 32 10297622 31269142 :=
  chunk (as:=[28328214, 11690262, 6750486, 54993174, 49692950, 29909270, 33620246, 50405654, 56901910, 37642518, 36372758, 41099542, 34226454, 50094358, 49611030, 15540502, 20988182, 25321750, 58130710, 32973078, 33964310, 64512278, 22085910, 24191254, 16007446, 42885398, 24838422, 61022486, 20594966, 63725846, 4522262, 31269142]) (by decide +kernel)
private theorem s14_12_3 : Checked 26 32 31269142 60629270 :=
  chunk (as:=[7356694, 41050390, 19333398, 8855830, 20332822, 25714966, 12648726, 21045526, 35930390, 25059606, 7012630, 36905238, 38420758, 29122838, 53805334, 36512022, 8405270, 21127446, 28770582, 3612950, 21381398, 35152150, 9502998, 11608342, 45367574, 30302486, 62587158, 23273750, 24789270, 42754326, 33882390, 60629270]) (by decide +kernel)
private theorem c14_12 : Stop 12 (ChainBand.band[14]!) :=
  stop (d:=14) (n:=128) (by decide) (close (by decide) (by decide +kernel) (link (link s14_12_0 s14_12_1) (link s14_12_2 s14_12_3)))
private theorem s14_13_0 : Checked 14 1 4374 4374 :=
  chunk (as:=[4374]) (by decide +kernel)
private theorem c14_13 : Stop 13 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_13_0)
private theorem s14_14_0 : Checked 15 1 12566 12566 :=
  chunk (as:=[12566]) (by decide +kernel)
private theorem c14_14 : Stop 14 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_14_0)
private theorem s14_15_0 : Checked 26 16 15298838 15298838 :=
  chunk (as:=[46231830, 51998998, 11628822, 57241878, 54620438, 10055958, 20017430, 32076054, 63009046, 35221782, 28406038, 6910230, 4288790, 60387606, 36794646, 15298838]) (by decide +kernel)
private theorem c14_15 : Stop 15 (ChainBand.band[14]!) :=
  stop (d:=11) (n:=16) (by decide) (close (by decide) (by decide +kernel) s14_15_0)
private theorem s14_16_0 : Checked 17 1 28950 28950 :=
  chunk (as:=[28950]) (by decide +kernel)
private theorem c14_16 : Stop 16 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_16_0)
private theorem s14_17_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c14_17 : Stop 17 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_17_0)
private theorem s14_18_0 : Checked 22 4 618774 618774 :=
  chunk (as:=[2191638, 3764502, 1143062, 618774]) (by decide +kernel)
private theorem c14_18 : Stop 18 (ChainBand.band[14]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_18_0)
private theorem s14_19_0 : Checked 20 1 356630 356630 :=
  chunk (as:=[356630]) (by decide +kernel)
private theorem c14_19 : Stop 19 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_19_0)
private theorem s14_20_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c14_20 : Stop 20 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_20_0)
private theorem s14_21_0 : Checked 22 1 880918 880918 :=
  chunk (as:=[880918]) (by decide +kernel)
private theorem c14_21 : Stop 21 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_21_0)
private theorem s14_22_0 : Checked 23 1 2978070 2978070 :=
  chunk (as:=[2978070]) (by decide +kernel)
private theorem c14_22 : Stop 22 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_22_0)
private theorem s14_23_0 : Checked 24 1 7172374 7172374 :=
  chunk (as:=[7172374]) (by decide +kernel)
private theorem c14_23 : Stop 23 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_23_0)
private theorem s14_24_0 : Checked 32 1 3538776342 3538776342 :=
  chunk (as:=[3538776342]) (by decide +kernel)
private theorem c14_24 : Stop 24 (ChainBand.band[14]!) :=
  stop (d:=8) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_24_0)
private theorem s14_25_0 : Checked 26 1 15560982 15560982 :=
  chunk (as:=[15560982]) (by decide +kernel)
private theorem c14_25 : Stop 25 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_25_0)
private theorem s14_26_0 : Checked 28 1 183333142 183333142 :=
  chunk (as:=[183333142]) (by decide +kernel)
private theorem c14_26 : Stop 26 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_26_0)
private theorem s14_27_0 : Checked 40 32 887228297494 887228297494 :=
  chunk (as:=[266605523222, 633825227030, 1026814734614, 440551698710, 232245784854, 805623918870, 648857612566, 543630913814, 60447093014, 839983657238, 820656304406, 234393268502, 438404215062, 49709674774, 442699182358, 612350390550, 541483430166, 908703133974, 202181013782, 165673791766, 1056879505686, 530746011926, 373979705622, 818508820758, 885080813846, 15349936406, 1095534211350, 1059026989334, 163526308118, 324587581718, 167821275414, 887228297494]) (by decide +kernel)
private theorem c14_27 : Stop 27 (ChainBand.band[14]!) :=
  stop (d:=13) (n:=32) (by decide) (close (by decide) (by decide +kernel) s14_27_0)
private theorem s14_28_0 : Checked 29 1 49115414 49115414 :=
  chunk (as:=[49115414]) (by decide +kernel)
private theorem c14_28 : Stop 28 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_28_0)
private theorem s14_29_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c14_29 : Stop 29 (ChainBand.band[14]!) :=
  stop (d:=7) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_29_0)
private theorem s14_30_0 : Checked 34 4 2465034518 2465034518 :=
  chunk (as:=[317550870, 6760001814, 4612518166, 2465034518]) (by decide +kernel)
private theorem c14_30 : Stop 30 (ChainBand.band[14]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_30_0)
private theorem s14_31_0 : Checked 33 1 5686259990 5686259990 :=
  chunk (as:=[5686259990]) (by decide +kernel)
private theorem c14_31 : Stop 31 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_31_0)
private theorem s14_32_0 : Checked 41 4 2002846052630 2002846052630 :=
  chunk (as:=[765895471382, 78700704022, 491017564438, 2002846052630]) (by decide +kernel)
private theorem c14_32 : Stop 32 (ChainBand.band[14]!) :=
  stop (d:=9) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_32_0)
private theorem s14_33_0 : Checked 34 1 1391292694 1391292694 :=
  chunk (as:=[1391292694]) (by decide +kernel)
private theorem c14_33 : Stop 33 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_33_0)
private theorem s14_34_0 : Checked 36 1 44340965654 44340965654 :=
  chunk (as:=[44340965654]) (by decide +kernel)
private theorem c14_34 : Stop 34 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_34_0)
private theorem s14_35_0 : Checked 40 4 628456517910 628456517910 :=
  chunk (as:=[1040773378326, 353578610966, 216139657494, 628456517910]) (by decide +kernel)
private theorem c14_35 : Stop 35 (ChainBand.band[14]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_35_0)
private theorem s14_36_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c14_36 : Stop 36 (ChainBand.band[14]!) :=
  stop (d:=4) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_36_0)
private theorem s14_37_0 : Checked 38 1 9981227286 9981227286 :=
  chunk (as:=[9981227286]) (by decide +kernel)
private theorem c14_37 : Stop 37 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_37_0)
private theorem s14_38_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c14_38 : Stop 38 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_38_0)
private theorem s14_39_0 : Checked 40 1 147420180758 147420180758 :=
  chunk (as:=[147420180758]) (by decide +kernel)
private theorem c14_39 : Stop 39 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_39_0)
private theorem s14_40_0 : Checked 41 1 697175994646 697175994646 :=
  chunk (as:=[697175994646]) (by decide +kernel)
private theorem c14_40 : Stop 40 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_40_0)
private theorem s14_41_0 : Checked 42 1 1796687622422 1796687622422 :=
  chunk (as:=[1796687622422]) (by decide +kernel)
private theorem c14_41 : Stop 41 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_41_0)
private theorem s14_42_0 : Checked 62 32 3884156364178419990 2366443289754562838 :=
  chunk (as:=[1306628429787787542, 327596888136970518, 359166065993675030, 2970910802240696598, 348909821529780502, 2426978001933398294, 1046950171586162966, 2075116688859033878, 2701336939389088022, 3786079926980800790, 4525277196288094486, 78755416538706198, 923963198949650710, 3954542700542128406, 894109259232276758, 95503177652990230, 3435705153627189526, 3472235327948419350, 900723921184977174, 2044295178909217046, 3272871879600075030, 113253693371805974, 1759644812617543958, 51874556262838550, 459670224865423638, 3987616010305630486, 3001934622330024214, 3955228795797860630, 2224377591352881430, 3320661052989731094, 1260026728956129558, 2366443289754562838]) (by decide +kernel)
private theorem s14_42_1 : Checked 62 32 2366443289754562838 3758055574612046102 :=
  chunk (as:=[2698240714645270806, 3196389850771976470, 4020592563045888278, 2155759269686636822, 2668263629625585942, 864228931235836182, 1871108903394963734, 3241548992347992342, 481062323095433494, 1070409351676391702, 692713913395802390, 1677533284255232278, 739315614227460374, 2391793629844566294, 4231276583113814294, 1712295443878998294, 3881561516736868630, 873658342955643158, 1607789062682145046, 2490151542018896150, 2908080309783064854, 1567916373012476182, 2034364389887144214, 1245328457516019990, 4499399090616758550, 3631831639743361302, 961803991131189526, 1176507825710264598, 418434140777312534, 1208472827752968470, 57565628448207126, 3758055574612046102]) (by decide +kernel)
private theorem s14_42_2 : Checked 62 32 3758055574612046102 3717523177965711638 :=
  chunk (as:=[3378284258378215702, 3948490988542849302, 3871973775342661910, 1295571740858872086, 2420565650120208662, 1147955707760177430, 884820585000825110, 3534282968127074582, 89249155514200342, 4488641468850598166, 1877160615394242838, 1285720116673999126, 329488048136745238, 549821382250033430, 4442945765600227606, 4545059609495040278, 535386993600590102, 4030681681742360854, 3152523734870225174, 2963029502892798230, 120352140440727830, 707728844184711446, 3543070265056260374, 1583098429568807190, 2207066880285176086, 1879931384696238358, 2731718644687794454, 2424004922491891990, 3539428682545066262, 1717379585645834518, 3547855339660341526, 3717523177965711638]) (by decide +kernel)
private theorem s14_42_3 : Checked 62 32 3717523177965711638 281276662282023190 :=
  chunk (as:=[14095336732455190, 3106317858224566550, 75439289469333782, 732621787437560086, 3154652389381599510, 4521151828660678934, 2897929618435436822, 2358843465383375126, 3633582062254780694, 7559839616954646, 4025377637649969430, 686741366233723158, 793358809755906326, 3814931112093643030, 1330958423087214870, 2234713000653975830, 4403979073511846166, 243154395123773718, 256709174470996246, 3192713083888693526, 4151073806937321750, 721239643066822934, 1295774050998382870, 506738118627258646, 2788031232215970070, 1884434984323608854, 2781258240588869910, 3284192451319656726, 2418032375329812758, 3964675799703712022, 3534344540778230038, 281276662282023190]) (by decide +kernel)
private theorem s14_42_4 : Checked 62 32 281276662282023190 4528171110892400918 :=
  chunk (as:=[3756586627077337366, 2201094333123096854, 791511630221242646, 2826795614164840726, 2798868018819330326, 553480556947271958, 1191065359662018838, 489849620024619286, 2268991375161520406, 183200225084403990, 3516470879757103382, 2816943989979967766, 3950382148542624022, 1504584503252578582, 3344067456521826582, 3121922127245963542, 2715129213247910166, 1886968259114004758, 1333069485412544790, 1900179990833361174, 3416987067675930902, 4004363771419914518, 4209603009907093782, 2501832753552388374, 4062549926761820438, 4419961574533198102, 1416667553495609622, 1217040222356599062, 2080262403277025558, 4041236993369010454, 1404141917031985430, 4528171110892400918]) (by decide +kernel)
private theorem s14_42_5 : Checked 62 32 4528171110892400918 3325710010384478486 :=
  chunk (as:=[1977664774265991446, 1034662029634138390, 129482484997779734, 4029256714672763158, 1659457313094594838, 1008344119311692054, 4321067100684513558, 2809203428120424726, 2354559768081559830, 1790985292055671062, 260368349168234774, 668726967724241174, 883430802303316246, 1671217689465286934, 3510700642734534934, 1279949879651430678, 278681814840471830, 4476538044852039958, 3193056131516559638, 40193344729346326, 4493347378617479446, 847340432633196822, 3043170706418135318, 4271747407108993302, 1761210517175496982, 2334794947060658454, 3123531812269027606, 455931885330985238, 3444853090370285846, 3658431025042518294, 2507523825737756950, 3325710010384478486]) (by decide +kernel)
private theorem s14_42_6 : Checked 62 32 3325710010384478486 1844025732979585302 :=
  chunk (as:=[4387090574909206806, 2651454295860146454, 2286706706508247318, 2016147681238151446, 4294063095106334998, 139149391229186326, 2181857277683527958, 507864018534101270, 2539207352803750166, 1750452895409336598, 1156584675014963478, 3447447937811837206, 185372860060889366, 693936570325889302, 1704757192158966038, 2383331788357202198, 3273575567041851670, 3598336117514793238, 126104785277251862, 513071305603248406, 264467328516583702, 3734147793777684758, 1669572820070134038, 3456595874554933526, 2927642820664455446, 2888737701227229462, 3740524961218785558, 262277101354053910, 1089470485255516438, 1285034021418266902, 4556661656191332630, 1844025732979585302]) (by decide +kernel)
private theorem s14_42_7 : Checked 62 32 1844025732979585302 2154774107268149526 :=
  chunk (as:=[4481666167083987222, 3538663422452134166, 3390088615214018838, 2029658480120262934, 2722306825154031894, 3800575888281399574, 2177353678056157462, 1926497901155807510, 3777697250330636566, 2169287660754792726, 134267559601860886, 542626178157867286, 4396238511652303126, 212051410197246230, 1763303987314782486, 649445931819561238, 4548094261587702038, 1540191087806476566, 112593986395140374, 4489749776571396374, 2854037114254618902, 577124454990967062, 2592810743681085718, 2668465939765096726, 2932146420291825942, 1163859043944329494, 4366525309423284502, 2275386134788665622, 2562147563405668630, 361796097807315222, 4543150857309221142, 2154774107268149526]) (by decide +kernel)
private theorem s14_42_8 : Checked 62 32 2154774107268149526 637061032844292374 :=
  chunk (as:=[1883089182091211030, 904057640440394006, 4394391332117639446, 88607040723579158, 2078292078440050966, 1850517249629974806, 1623410923889586454, 345734431948763414, 3277797691692511510, 3209619174677377302, 490051930164130070, 655216168842129686, 347502446646227222, 1072238939025010966, 1470570011535700246, 4130728443776954646, 553401392110072086, 2895774575644995862, 3783027682702094614, 1467834426605793558, 390568118082957590, 2995557454888923414, 2336105564920967446, 4087099822386802966, 1036130977168847126, 1105312248788513046, 3578395374633447702, 4531689548101284118, 494995334442610966, 1591278796079460630, 683565976652706070, 637061032844292374]) (by decide +kernel)
private theorem s14_42_9 : Checked 62 32 637061032844292374 2028673317701775638 :=
  chunk (as:=[4427622971555541270, 314086089254859030, 3444131810742464790, 1579298517383213334, 938881372715315478, 2593611188146106646, 141726646484693270, 359245230830874902, 3363366084612550934, 1646870103979815190, 1269174665699225878, 3406915541165502742, 3621619375744577814, 662411372934295830, 2501894326203543830, 4594599205396115734, 2152179259826598166, 2603040599865913622, 1031328310378721558, 1913690789715472662, 3484541062086488342, 991455620709052694, 304982132976873750, 4127632219033137430, 2770016833706488086, 3055370887439937814, 1538264743434613014, 600047073406841110, 4453659406901276950, 2937855084663238934, 2939869389965324566, 2028673317701775638]) (by decide +kernel)
private theorem s14_42_10 : Checked 62 32 2028673317701775638 3141062425662288150 :=
  chunk (as:=[2801823506074792214, 4524951740846272790, 2142591518432391446, 4177875502375989526, 2997026402423632150, 4030259469277294870, 3767124346517942550, 651979206609957142, 1818631412424470806, 3912180716547174678, 2453621367697666326, 709259364370575638, 905948800440168726, 4585046648373997846, 1560642004083110166, 3968598857191616790, 2264769250510860566, 3454220929438937366, 3728984487173648662, 80725741375680790, 3002655901957845270, 2437111101094981910, 1813688008145989910, 3312480686479077654, 1630606127981752598, 1303470632392814870, 1002336387777523990, 4153387179402162454, 4115889434848489750, 4599683347162951958, 4124316091963765014, 3141062425662288150]) (by decide +kernel)
private theorem s14_42_11 : Checked 62 32 3141062425662288150 3163580423799140630 :=
  chunk (as:=[590556089035878678, 1376935601314296086, 4110664555593298198, 2462004044347830550, 3731113141685022998, 3944691076357255446, 2321468866132013334, 629461208473104662, 751278300737663254, 4042785105740919062, 4601838389953392918, 2416123623143993622, 3675662571273023766, 3238470359790219542, 4213262184604332310, 2811173752957399318, 2674596816601575702, 3125458156640891158, 4291934440594960662, 2616252331585270038, 3574613054633898262, 3603543404583940374, 4178077812515500310, 2236120375537529110, 3364491984519393558, 2460895736627032342, 2204797488285446422, 2707731699016233238, 4147414632240083222, 4541136552007135510, 4110805293081653526, 3163580423799140630]) (by decide +kernel)
private theorem s14_42_12 : Checked 62 32 3163580423799140630 2798788853982130454 :=
  chunk (as:=[3180125874773913878, 1624633580819673366, 1367972382524666134, 1097413357254570262, 2222407266515906838, 3435784318464389398, 614604607358595350, 4525074886148583702, 2845452127464943894, 1912582481994674454, 634167118239985942, 3393404742283391254, 2220999891632353558, 2081045255556002070, 3920528208825250070, 239618365728846102, 3291589965551333654, 157586002203734294, 1909530237715968278, 170797733923090710, 3993447819979354390, 3427903019116491030, 174377743783129366, 4231215010462658838, 3486089174458396950, 2690579317622927638, 3146049810405880086, 4099343983873716502, 3809644660187296022, 2311854736458739990, 4286445678549102870, 2798788853982130454]) (by decide +kernel)
private theorem s14_42_13 : Checked 62 32 2798788853982130454 1596327753474208022 :=
  chunk (as:=[3707047031176261910, 3916965791151255830, 1858864741908050198, 4605717466976186646, 3388839570004865302, 2737726376221962518, 2591684843774243094, 2232742675817001238, 4083942024991830294, 2367446044359094550, 1989750606078505238, 3551030729241358614, 3765734563820433686, 4553521450982404374, 2934239890431111446, 1856410631954854166, 855142567143895318, 1594234283334922518, 2616595379213136150, 4075418610853310742, 1611043617100362006, 270879680329773334, 3619631458721558806, 2542365150198722838, 3490592774085767446, 605412690150387990, 2547071059965604118, 2185314142241255702, 562549328853168406, 3081970272739094806, 1931063073434333462, 1596327753474208022]) (by decide +kernel)
private theorem s14_42_14 : Checked 62 32 1596327753474208022 1267564980676161814 :=
  chunk (as:=[1504786813392089366, 922072038949875990, 2863167458811670806, 1439686928934727958, 3717602342802911510, 4174374657353150742, 1605396525380104470, 2237246275444371734, 809825095893479702, 21070638499066134, 580123922711539990, 4023908690115260694, 3067676621578006806, 2423318827236159766, 3434139449069236502, 1806871036053778710, 2697114814738428182, 1868953860604522774, 3008408546794369302, 3395375067120365846, 4299692594640548118, 3157687041474261270, 4551876581587251478, 574292113037816086, 1198260563754184982, 1159355444316958998, 2011142704308515094, 838737853657477398, 3971774246772633878, 1861494773721690390, 2827279399281062166, 1267564980676161814]) (by decide +kernel)
private theorem s14_42_15 : Checked 62 32 1267564980676161814 425391850357879062 :=
  chunk (as:=[2752283910173716758, 4115124174755557654, 3966549367517442326, 300276223209992470, 4451689082064302358, 2071193631371129110, 2753814430359580950, 3655880158066077974, 895393488813519126, 3898669917665063190, 4169492825725825302, 1119086930461290774, 2666856254742032662, 3094355171714363670, 33921730404512022, 3531749693336678678, 1665790500070584598, 4422494849323594006, 2994897747912257814, 454524510447431958, 3430497866558042390, 2306506711901237526, 2016349991377662230, 2092005187461673238, 3508607172595249430, 587398291640906006, 3790064557119861014, 4004768391698936086, 1985686811102245142, 2091178354717585686, 2813768600398950678, 425391850357879062]) (by decide +kernel)
private theorem s14_42_16 : Checked 62 32 425391850357879062 3519364794361409814 :=
  chunk (as:=[2459549934394634518, 1480518392743817494, 3817930579814215958, 1817989297633849622, 3807674335350321430, 1274056497326551318, 4505714685406703894, 3228038193465880854, 3854258443995934998, 2633158422373953814, 1066512682467553558, 1231676921145553174, 2076884703556497686, 495778186721587478, 2047030763839123734, 1248424682259837206, 2282783649020342550, 2319313823341572374, 2053645425791824150, 3197216683516064022, 2119950374993228054, 1266175197978652950, 2912566317224390934, 3510639070083379478, 1612591729472270614, 2834694505698783510, 1849013117723177238, 496464281977319702, 1071456086746034454, 4473582557596578070, 2412948233562976534, 3519364794361409814]) (by decide +kernel)
private theorem s14_42_17 : Checked 62 32 3519364794361409814 299291060791505174 :=
  chunk (as:=[3851162219252117782, 2043468346165129494, 2867671058439041302, 1002837765079789846, 1515342125018738966, 2017150435842683158, 718187398788116758, 4394470496954839318, 1633983827702280470, 2223330856283238678, 1845635418002649366, 2830454788862079254, 1892237118834307350, 3544715134451413270, 772512069293273366, 559373939272151318, 422797002916327702, 4332422856776184086, 2760710567288992022, 1337230037412049174, 1755158805176217878, 2720837877619323158, 881442885280297238, 92406952909173014, 1040634576796217622, 2478910135136514326, 2114725495738036502, 2329429330317111574, 3877198654597853462, 2361394332359815446, 3516330142268748054, 299291060791505174]) (by decide +kernel)
private theorem s14_42_18 : Checked 62 32 299291060791505174 258758664145170710 :=
  chunk (as:=[4531205762985062678, 489726474722308374, 2719052270735814934, 2448493245465719062, 1267644145513361686, 2300877212367024406, 2037742089607672086, 2381361463520227606, 3548013669334741270, 1029876955030057238, 724239110787395862, 2438641621280846102, 3788252561957286166, 4008585896070574358, 3290024260993380630, 1086295095674499350, 3994151507421131030, 2877760177135513878, 4305445239477072150, 4115951007499645206, 1273273645047574806, 1860650348791558422, 84305751235719446, 430176924961960214, 3359988384892023062, 727009880089391382, 3884640149294641430, 3576926427098738966, 80664168724525334, 564458081038987542, 89090825839800598, 258758664145170710]) (by decide +kernel)
private theorem s14_42_19 : Checked 62 32 258758664145170710 3740041176102564118 :=
  chunk (as:=[1167016841339302166, 1953396353617719574, 1228360794076180758, 1885543292044407062, 2001730884774752534, 1062387314840138006, 4050851123042283798, 1205921960776528150, 2480660557647933718, 3466324353437495574, 2872456133043122454, 4145505880054264086, 1946280314362753302, 2662009607486796054, 178036918480367894, 1081791496047128854, 3251057568904999190, 3701918908944314646, 1409630679077843222, 4345634588495540502, 692309293116780822, 1874161147673669910, 142852546391535894, 1659659623234105622, 3940952736822817046, 731513479716761878, 1628336735982022934, 2131270946712809750, 1265110870722965782, 2811754295096865046, 2381423036171383062, 3740041176102564118]) (by decide +kernel)
private theorem s14_42_20 : Checked 62 32 3740041176102564118 3375249606285553942 :=
  chunk (as:=[2603665122470490390, 3354015837729943830, 1944433134828089622, 3979717118771687702, 1645946514212483350, 4012245070767812886, 38143855055171862, 1642771124631466262, 1116069870554673430, 3641964738904944918, 57706365936562454, 3969865494586814742, 491617634722083094, 2657506007859425558, 2191145951914979606, 4274843631852810518, 3868050717854757142, 3039889763720851734, 2485990990019391766, 747258486226514198, 2264065563069083926, 2851442266813067542, 3056681505300246806, 1348911248945541398, 2909628422154973462, 3267040069926351126, 2569589058102456598, 2369961726963446038, 927340898670178582, 582472479548469526, 251220412425138454, 3375249606285553942]) (by decide +kernel)
private theorem s14_42_21 : Checked 62 32 3375249606285553942 2172788505777631510 :=
  chunk (as:=[3130586278872838422, 4493426543454679318, 1282403989604626710, 570492200852222230, 506535808487747862, 2161265623918539030, 3168145596077666582, 3962124932727271702, 1201638263474712854, 638063787448824086, 1413289853775081750, 1821648472331088150, 2036352306910163222, 2824139194072133910, 51936128913994006, 127028375044583702, 3737446328661012758, 1017773531031499030, 4345977636123406614, 3498957858549887254, 1034582864796938518, 2000261937240043798, 4196092211024982294, 3118825902502146326, 608289012568650006, 1181873442453811478, 4276453316875874582, 3914696399151526166, 2291931585763438870, 199666511221977366, 1354602321130909974, 2172788505777631510]) (by decide +kernel)
private theorem s14_42_22 : Checked 62 32 2172788505777631510 691104228372738326 :=
  chunk (as:=[3234169070302359830, 1498532791253299478, 3439628211115094294, 3169069185844998422, 835298581285794070, 3597913905049727254, 1028935773076680982, 1660785523140948246, 3692128857410597142, 597531390802489622, 3663170408116502, 4600369442418684182, 1338294364667736342, 4152701084146430230, 2857678696765813014, 3536253292964049174, 4426497071648698646, 2445414612907946262, 1279026289884098838, 3971835819423789334, 3723231842337124630, 275383279957143830, 2822494324676981014, 4609517379161780502, 4080564325271302422, 4041659205834076438, 2587603456611938582, 3721041615174594838, 2242391989862363414, 2437955526025113878, 3403740151584485654, 691104228372738326]) (by decide +kernel)
private theorem s14_42_23 : Checked 62 32 691104228372738326 3307695611874996502 :=
  chunk (as:=[3328744662477140246, 79898908631593238, 2237167110607171862, 3182579984727109910, 1569385320547184918, 341811374460858646, 1024432173449310486, 773576396548960534, 318932736510095638, 3322209165361639702, 3593032073422401814, 4001390691978408214, 937473997831762198, 3670815924017787158, 2916225491921629462, 1802367436426408214, 1089329747767161110, 2693112592413323542, 3571358500215681302, 1030985262750855446, 1701115609647771926, 4035888968811507990, 1439889239074238742, 3821387444371943702, 4085067924898672918, 10937539337482518, 3213603804816437526, 1122464630181818646, 1409226058798821654, 3820560611627856150, 3390229352702374166, 3307695611874996502]) (by decide +kernel)
private theorem s14_42_24 : Checked 62 32 3307695611874996502 1789982537451139350 :=
  chunk (as:=[3036010686698058006, 2056979145047240982, 935626818297098518, 3547371554544120086, 3231213583046897942, 3003438754236821782, 2776332428496433430, 3804498945769304342, 4430719196299358486, 4362540679284224278, 3948816443984670998, 1808137673448976662, 1500423951253074198, 4531003452845551894, 317648506928853270, 2977806939170107670, 4012165905930613014, 4048696080251842838, 2630106178095247638, 2620755931212640534, 3849332631903498518, 4148478959495770390, 1183184060314120470, 628335308566262038, 2189052481775694102, 2258233753395360022, 119630860812906774, 1072925034280743190, 1647916839049457942, 438357291472613654, 4142330490473246998, 1789982537451139350]) (by decide +kernel)
private theorem s14_42_25 : Checked 62 32 1789982537451139350 3181594822308622614 :=
  chunk (as:=[3274701466948694294, 3772850603075399958, 4597053315349311766, 426377012776366358, 4397645886535856406, 3746532692752953622, 1294648151091540246, 1512166735437721878, 4516287589219397910, 493948599372968214, 116253161092378902, 2253994036558655766, 2468697871137730838, 1815332877541142806, 1348972821596696854, 3441677700789268758, 3305100764433445142, 1450119095259066646, 4490092824199262486, 3066612294322319638, 25776548265947414, 4450220134529593622, 1457903637583720726, 2974710714426290454, 1617095329099641110, 4208292392046784790, 385343238827766038, 4058811587227382038, 994894893080736022, 1784933580056391958, 1786947885358477590, 3181594822308622614]) (by decide +kernel)
private theorem s14_42_26 : Checked 62 32 3181594822308622614 1988140921055441174 :=
  chunk (as:=[3954745010681639190, 1066187227025731862, 989670013825544470, 719110988555448598, 1844104897816785174, 2877337964670447894, 2614202841911095574, 1804900711216804118, 2971552917031317782, 453416202726633750, 3606542872304513302, 4168023878191116566, 4364713314260709654, 1126282134553456918, 407720499476263190, 509834343371075862, 3417690755117707542, 4607142434045784342, 2576062982566801686, 1233647245982527766, 4155577406564692246, 3590032605701828886, 2966609512752836886, 4465402191085924630, 2783527632588599574, 150549127785967894, 2155257892384370966, 3000465674795315478, 657124921027948822, 3446761842556104982, 665551578143224086, 1988140921055441174]) (by decide +kernel)
private theorem s14_42_27 : Checked 62 32 1988140921055441174 2010658919192293654 :=
  chunk (as:=[1743477593642725654, 2529857105921143062, 2957743050986451222, 3614925548954677526, 272348627864482070, 485926562536714518, 3474390370738860310, 4088225722293645590, 1904199805344510230, 584020591920378134, 3448916885346545942, 1263202118537146646, 2522741066666176790, 4391391864397066518, 3060340679997485334, 3964095257564246294, 3827518321208422678, 1972536652034044182, 3139012935988113686, 3769173836192117014, 115848540813357334, 2450621899977093398, 3025156307908653334, 1083198870930682134, 4517413489126240534, 3613817241233879318, 3357718992892293398, 1554810194409386262, 688650118419542294, 3388215047400288534, 2957883788474806550, 2010658919192293654]) (by decide +kernel)
private theorem s14_42_28 : Checked 62 32 2010658919192293654 3951710358588977430 :=
  chunk (as:=[4333047379380760854, 2777555085426520342, 215050877917819158, 2250334861861417238, 3375328771122753814, 2282862813857542422, 1767526111965442326, 3372153381541736726, 3998373632071790870, 3065503986601521430, 4092931632060526870, 4546326246890238230, 3373921396239200534, 3233966760162849046, 461763695004709142, 1392539870335693078, 4444511470158180630, 3616350516024275222, 3062451742322815254, 1323719238529937686, 534683306158813462, 4580824523723338006, 1327299248389976342, 772450496642117910, 2333167669851549974, 3843500822229774614, 1993128305799033110, 640579470053175574, 2656723155580449046, 1158933231851893014, 3133524173942255894, 3951710358588977430]) (by decide +kernel)
private theorem s14_42_29 : Checked 62 32 3951710358588977430 2749249258081054998 :=
  chunk (as:=[248282517355720982, 458201277330714902, 705943237301203222, 1146952953155645718, 4541761074611712278, 3890647880828809494, 3744606348381090070, 1079821171210154262, 625177511171289366, 3520367548965941526, 836829101471658262, 2398109224634511638, 2612813059213586710, 1094756937161863446, 1781318385824264470, 703489127348007190, 4313907080964436246, 2747155787941769494, 3769516883819983126, 616654097032769814, 2763965121707208982, 1423801184936620310, 2466709954114711830, 3695286654805569814, 2337671269478920470, 4064177203970928918, 3699992564572451094, 3338235646848102678, 4021313842673709334, 1929048768132247830, 3083984578041180438, 2749249258081054998]) (by decide +kernel)
private theorem s14_42_30 : Checked 62 32 2749249258081054998 114643476069314838 :=
  chunk (as:=[351865308785242390, 4380836552770416918, 1710245954204823830, 2592608433541574934, 258837828982370582, 715610143532609814, 452475020773257494, 1084324770837524758, 1962746600500326678, 1173992143105913110, 1733045427318386966, 2870987185508413718, 4220598126184853782, 1270397322629312790, 2281217944462389526, 653949531446931734, 3850036319345275158, 716032355997675798, 4161330051401216278, 2242453562513518870, 840928080820007190, 2004765536867414294, 1093112067766710550, 1727213617644663062, 45339059147338006, 6433939710112022, 858221199701668118, 4297502367478018326, 2818852742165786902, 3014416278328537366, 3980200903887909142, 114643476069314838]) (by decide +kernel)
private theorem s14_42_31 : Checked 62 32 114643476069314838 3884156364178419990 :=
  chunk (as:=[3905205414780563734, 656359660935016726, 507784853696901398, 3759040737030533398, 992924568243761430, 3224115135977976086, 3906735934966427926, 2502958653459230998, 4354158002634060054, 439905403844522262, 710728311905284374, 4577851444281831702, 1513934750135185686, 1941433667107516694, 3492686244225052950, 2378828188729831702, 2818712004677431574, 963730335503053078, 1841976243305410838, 3913289024267972886, 2277576361951195414, 1153585207294390550, 3169271495984509206, 939083682854826262, 2355685667988402454, 1740319796247752982, 2637143052513014038, 2851846887092089110, 3138608315709092118, 3244099859324432662, 3966690105005797654, 3884156364178419990]) (by decide +kernel)
private theorem c14_42 : Stop 42 (ChainBand.band[14]!) :=
  stop (d:=20) (n:=1024) (by decide) (close (by decide) (by decide +kernel) (link (link (link (link (link s14_42_0 s14_42_1) (link s14_42_2 s14_42_3)) (link (link s14_42_4 s14_42_5) (link s14_42_6 s14_42_7))) (link (link (link s14_42_8 s14_42_9) (link s14_42_10 s14_42_11)) (link (link s14_42_12 s14_42_13) (link s14_42_14 s14_42_15)))) (link (link (link (link s14_42_16 s14_42_17) (link s14_42_18 s14_42_19)) (link (link s14_42_20 s14_42_21) (link s14_42_22 s14_42_23))) (link (link (link s14_42_24 s14_42_25) (link s14_42_26 s14_42_27)) (link (link s14_42_28 s14_42_29) (link s14_42_30 s14_42_31))))))
private theorem s14_43_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c14_43 : Stop 43 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_43_0)
private theorem s14_44_0 : Checked 45 1 8393757389078 8393757389078 :=
  chunk (as:=[8393757389078]) (by decide +kernel)
private theorem c14_44 : Stop 44 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_44_0)
private theorem s14_45_0 : Checked 46 1 25985943433494 25985943433494 :=
  chunk (as:=[25985943433494]) (by decide +kernel)
private theorem c14_45 : Stop 45 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_45_0)
private theorem s14_46_0 : Checked 47 1 61170315522326 61170315522326 :=
  chunk (as:=[61170315522326]) (by decide +kernel)
private theorem c14_46 : Stop 46 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_46_0)
private theorem s14_47_0 : Checked 48 1 131539059699990 131539059699990 :=
  chunk (as:=[131539059699990]) (by decide +kernel)
private theorem c14_47 : Stop 47 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_47_0)
private theorem s14_48_0 : Checked 56 16 59382021657293078 59382021657293078 :=
  chunk (as:=[7027675989111062, 60507921564135702, 62196771424399638, 32360423893070102, 52063672262816022, 69515120818876694, 53189572169658646, 5338826128847126, 25042074498593046, 6464726035689750, 8153575895953686, 14346025383588118, 34049273753334038, 51500722309394710, 71203970679140630, 59382021657293078]) (by decide +kernel)
private theorem c14_48 : Stop 48 (ChainBand.band[14]!) :=
  stop (d:=8) (n:=16) (by decide) (close (by decide) (by decide +kernel) s14_48_0)
private theorem s14_49_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c14_49 : Stop 49 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_49_0)
private theorem s14_50_0 : Checked 51 1 553751524765974 553751524765974 :=
  chunk (as:=[553751524765974]) (by decide +kernel)
private theorem c14_50 : Stop 50 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_50_0)
private theorem s14_51_0 : Checked 52 1 1679651431608598 1679651431608598 :=
  chunk (as:=[1679651431608598]) (by decide +kernel)
private theorem c14_51 : Stop 51 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_51_0)
private theorem s14_52_0 : Checked 54 1 12938650500034838 12938650500034838 :=
  chunk (as:=[12938650500034838]) (by decide +kernel)
private theorem c14_52 : Stop 52 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_52_0)
private theorem s14_53_0 : Checked 58 4 166061037830631702 166061037830631702 :=
  chunk (as:=[202089834849595670, 238118631868559638, 274147428887523606, 166061037830631702]) (by decide +kernel)
private theorem c14_53 : Stop 53 (ChainBand.band[14]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_53_0)
private theorem s14_54_0 : Checked 56 1 39960248264257814 39960248264257814 :=
  chunk (as:=[39960248264257814]) (by decide +kernel)
private theorem c14_54 : Stop 54 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_54_0)
private theorem s14_55_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c14_55 : Stop 55 (ChainBand.band[14]!) :=
  stop (d:=5) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_55_0)
private theorem s14_56_0 : Checked 57 1 3931451245293846 3931451245293846 :=
  chunk (as:=[3931451245293846]) (by decide +kernel)
private theorem c14_56 : Stop 56 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_56_0)
private theorem s14_57_0 : Checked 59 1 364219421434933526 364219421434933526 :=
  chunk (as:=[364219421434933526]) (by decide +kernel)
private theorem c14_57 : Stop 57 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_57_0)
private theorem s14_58_0 : Checked 60 1 652449797586645270 652449797586645270 :=
  chunk (as:=[652449797586645270]) (by decide +kernel)
private theorem c14_58 : Stop 58 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_58_0)
private theorem s14_59_0 : Checked 64 4 10452282586744844566 10452282586744844566 :=
  chunk (as:=[12758125595958538518, 15063968605172232470, 17369811614385926422, 10452282586744844566]) (by decide +kernel)
private theorem c14_59 : Stop 59 (ChainBand.band[14]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_59_0)
private theorem s14_60_0 : Checked 62 1 2381832054496915734 2381832054496915734 :=
  chunk (as:=[2381832054496915734]) (by decide +kernel)
private theorem c14_60 : Stop 60 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_60_0)
private theorem s14_61_0 : Checked 70 4 1074598831338864603414 1074598831338864603414 :=
  chunk (as:=[41581163211129712918, 779450926159511777558, 336729068390482538774, 1074598831338864603414]) (by decide +kernel)
private theorem c14_61 : Stop 61 (ChainBand.band[14]!) :=
  stop (d:=9) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_61_0)
private theorem s14_62_0 : Checked 63 1 75989045283221782 75989045283221782 :=
  chunk (as:=[75989045283221782]) (by decide +kernel)
private theorem c14_62 : Stop 62 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_62_0)
private theorem s14_63_0 : Checked 65 1 23134419137420161302 23134419137420161302 :=
  chunk (as:=[23134419137420161302]) (by decide +kernel)
private theorem c14_63 : Stop 63 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_63_0)
private theorem s14_64_0 : Checked 70 4 336729068390482538774 336729068390482538774 :=
  chunk (as:=[1074598831338864603414, 41581163211129712918, 779450926159511777558, 336729068390482538774]) (by decide +kernel)
private theorem c14_64 : Stop 64 (ChainBand.band[14]!) :=
  stop (d:=6) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_64_0)
private theorem s14_65_0 : Checked 66 1 4687675063710609686 4687675063710609686 :=
  chunk (as:=[4687675063710609686]) (by decide +kernel)
private theorem c14_65 : Stop 65 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_65_0)
private theorem s14_66_0 : Checked 71 4 1369746736518217429270 1369746736518217429270 :=
  chunk (as:=[927024878749188190486, 1664894641697570255126, 631876973569835364630, 1369746736518217429270]) (by decide +kernel)
private theorem c14_66 : Stop 66 (ChainBand.band[14]!) :=
  stop (d:=5) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_66_0)
private theorem s14_67_0 : Checked 69 1 410516044685320745238 410516044685320745238 :=
  chunk (as:=[410516044685320745238]) (by decide +kernel)
private theorem c14_67 : Stop 67 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_67_0)
private theorem s14_68_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c14_68 : Stop 68 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_68_0)
private theorem s14_69_0 : Checked 70 1 115368139505967919382 115368139505967919382 :=
  chunk (as:=[115368139505967919382]) (by decide +kernel)
private theorem c14_69 : Stop 69 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_69_0)
private theorem s14_70_0 : Checked 71 1 705663949864673571094 705663949864673571094 :=
  chunk (as:=[705663949864673571094]) (by decide +kernel)
private theorem c14_70 : Stop 70 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_70_0)
private theorem s14_71_0 : Checked 72 1 1886255570582084874518 1886255570582084874518 :=
  chunk (as:=[1886255570582084874518]) (by decide +kernel)
private theorem c14_71 : Stop 71 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_71_0)
private theorem s14_72_0 : Checked 74 1 13692171777756197908758 13692171777756197908758 :=
  chunk (as:=[13692171777756197908758]) (by decide +kernel)
private theorem c14_72 : Stop 72 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_72_0)
private theorem s14_73_0 : Checked 75 1 23136904743495488336150 23136904743495488336150 :=
  chunk (as:=[23136904743495488336150]) (by decide +kernel)
private theorem c14_73 : Stop 73 (ChainBand.band[14]!) :=
  stop (d:=2) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_73_0)
private theorem s14_74_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c14_74 : Stop 74 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_74_0)
private theorem s14_75_0 : Checked 76 1 4247438812016907481366 4247438812016907481366 :=
  chunk (as:=[4247438812016907481366]) (by decide +kernel)
private theorem c14_75 : Stop 75 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_75_0)
private theorem s14_76_0 : Checked 77 1 42026370674974069190934 42026370674974069190934 :=
  chunk (as:=[42026370674974069190934]) (by decide +kernel)
private theorem c14_76 : Stop 76 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_76_0)
private theorem s14_77_0 : Checked 78 1 117584234400888392610070 117584234400888392610070 :=
  chunk (as:=[117584234400888392610070]) (by decide +kernel)
private theorem c14_77 : Stop 77 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_77_0)
private theorem s14_78_0 : Checked 82 4 873162871660031626801430 873162871660031626801430 :=
  chunk (as:=[1477625781467346214154518, 2082088691274660801507606, 268699961852717039448342, 873162871660031626801430]) (by decide +kernel)
private theorem c14_78 : Stop 78 (ChainBand.band[14]!) :=
  stop (d:=4) (n:=4) (by decide) (close (by decide) (by decide +kernel) s14_78_0)
private theorem s14_79_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c14_79 : Stop 79 (ChainBand.band[14]!) :=
  stop (d:=3) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_79_0)
private theorem s14_80_0 : Checked 81 1 570931416756374333124886 570931416756374333124886 :=
  chunk (as:=[570931416756374333124886]) (by decide +kernel)
private theorem c14_80 : Stop 80 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_80_0)
private theorem s14_81_0 : Checked 82 1 1779857236371003507831062 1779857236371003507831062 :=
  chunk (as:=[1779857236371003507831062]) (by decide +kernel)
private theorem c14_81 : Stop 81 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_81_0)
private theorem s14_82_0 : Checked 83 1 4197708875600261857243414 4197708875600261857243414 :=
  chunk (as:=[4197708875600261857243414]) (by decide +kernel)
private theorem c14_82 : Stop 82 (ChainBand.band[14]!) :=
  stop (d:=1) (n:=1) (by decide) (close (by decide) (by decide +kernel) s14_82_0)
private theorem s14_83_0 : Checked 92 16 4515908867677396341860692246 4515908867677396341860692246 :=
  chunk (as:=[4786708251271073276994875670, 1962657536651299524881248534, 2078714415334303925653041430, 2658998808749325929512005910, 4167738231628383139545313558, 3819567595579369937229934870, 1459744395691613788203479318, 3277968828392016066961568022, 3548768211985693002095751446, 3200597575936679799780372758, 3316654454619684200552165654, 1421058769463945654612881686, 453918113772242314847940886, 2581627556293989662330810646, 221804356406233513304355094, 4515908867677396341860692246]) (by decide +kernel)
private theorem c14_83 : Stop 83 (ChainBand.band[14]!) :=
  stop (d:=9) (n:=16) (by decide) (close (by decide) (by decide +kernel) s14_83_0)
theorem covered {r b : Nat} (lo : r<84) (tip : b∈tips) : Stop r b := by
  simp only [tips,List.mem_cons,List.not_mem_nil,or_false] at tip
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
end WaveReturn
