import CountBudget
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- If there is no reset in the next six observations, the last reset
was one to four steps ago and the crossing gap has length ten. -/
theorem crossing {x D Z : Nat} (h : 4 ≤ D) (ok : SurvivesTo x (D+11))
    (e : iter F D x = Z) (ones : ∀ a, a≤5 → readBit Z a=true) :
    ∃ r, 1≤r ∧ r≤4 ∧ readBit x (D-r)=false ∧
    trace (iter F (D-r) x) 10 = false::List.replicate 9 true ∧
    (∀ a, a≤10-r → readBit Z a = decide (a<10-r)) := by
  obtain ⟨t,l,u,z⟩ := nearby (D-4) (survivesTo_mono (by omega) ok)
  have atZ (a : Nat) : readBit Z a=readBit x (D+a) := by rw [← e,reading]
  have lt : t<D := by
    apply Classical.byContradiction
    intro n
    have a := ones (t-D) (by omega)
    rw [atZ,show D+(t-D)=t by omega,z] at a
    contradiction
  have live := survivesTo_mono (show t+11≤_ by omega) ok
  have ten : gap x t=10 := by
    rcases sizeGap x t with g|g
    · have a := ones (t+6-D) (by omega)
      rw [atZ,show D+(t+6-D)=t+gap x t by omega,reset live z] at a
      contradiction
    exact g
  refine ⟨D-t,by omega,by omega,?_,?_,?_⟩
  · rwa [show D-(D-t)=t by omega]
  · rw [show D-(D-t)=t by omega]
    apply List.ext_getElem
    · rw [trace_length];rfl
    intro i hi _
    rw [trace_length] at hi
    rw [trace_getElem _ _ _ hi]
    change readBit (iter F t x) i = _
    rw [reading,gap_spec live z _ (by omega),ten]
    cases i with
    | zero => simp
    | succ i => rw [List.getElem_cons_succ,List.getElem_replicate];simp [hi]
  intro a ha
  rw [atZ,show D+a=t+(D-t+a) by omega,gap_spec live z _ (by omega)]
  simp only [decide_eq_decide]
  omega


def Family (i T Z x : Nat) :=
  i≤x.log2 ∧ x.log2<i+16 ∧ iter F (T-x.log2) x=Z ∧ SurvivesTo x (T-x.log2+16)

theorem align {i T Z x : Nat} (late : i+19≤T) (p : Family i T Z x) :
    ∃ R Y, T≤R+4 ∧ R≤T+5 ∧ Y.testBit 0=false ∧
      ∀ y, Family i T Z y → iter F (R-y.log2) y=Y := by
  obtain ⟨_,u,e,s⟩ := p
  by_cases b : ∃ a, a≤5 ∧ readBit Z a=false
  · obtain ⟨a,l,z⟩ := b
    refine ⟨T+a,iter F a Z,by omega,by omega,z,?_⟩
    rintro y ⟨_,v,f,_⟩
    rw [show T+a-y.log2=T-y.log2+a by omega,iter_F_add,f]
  have ones : ∀ a, a≤5 → readBit Z a=true := by
    intro a h
    cases eq : readBit Z a with
    | true => rfl
    | false => exact False.elim (b ⟨a,h,eq⟩)
  obtain ⟨r,l,h,z,tr,law⟩ := crossing (by omega) (survivesTo_mono (by omega) s) e ones
  refine ⟨T-r,iter F (T-x.log2-r) x,by omega,by omega,z,?_⟩
  rintro y ⟨_,v,f,o⟩
  obtain ⟨a,j,k,_,w,g⟩ := crossing (by omega) (survivesTo_mono (by omega) o) f ones
  have same : a=r := by
    have eq := (law (min (10-r) (10-a)) (by omega)).symm.trans (g _ (by omega))
    simp only [decide_eq_decide] at eq
    omega
  subst a
  rw [show T-r-y.log2=T-y.log2-r by omega]
  apply (iter_F_and_trace_injective_on_seeds.2 10 _ _).mp
  refine ⟨?_,w.trans tr.symm⟩
  rw [← iter_F_add,← iter_F_add,show T-y.log2-r+10=T-y.log2+(10-r) by omega,
      show T-x.log2-r+10=T-x.log2+(10-r) by omega,iter_F_add,iter_F_add,f,e]

private theorem bump {n a b : Nat} (h : tally (n+4)=a) (g : tally n=b) :
    tally (n+10)=a+b := by
  simp only [recurrence (n+10),ite_eq_right (by omega : n+10≠0),ite_eq_left (by omega : 6≤n+10),
    ite_eq_left (by omega : 10≤n+10),show n+10-6=n+4 by omega,Nat.add_sub_cancel,h,g]

private theorem c308 : tally 308=185431544730 := (counts 308 (by decide)).trans (by decide +kernel)
private theorem c310 : tally 310=221378866489 := (counts 310 (by decide)).trans (by decide +kernel)
private theorem c312 : tally 312=264295580664 := (counts 312 (by decide)).trans (by decide +kernel)
private theorem c314 : tally 314=315531401964 := (counts 314 (by decide)).trans (by decide +kernel)
private theorem c316 : tally 316=376699990941 := (counts 316 (by decide)).trans (by decide +kernel)
private theorem c318 : tally 318=449727125394 := bump (n:=308) c312 c308
private theorem c320 : tally 320=536910268453 := bump (n:=310) c314 c310
private theorem c322 : tally 322=640995571605 := bump (n:=312) c316 c312
private theorem c324 : tally 324=765258527358 := bump (n:=314) c318 c314
private theorem c326 : tally 326=913610259394 := bump (n:=316) c320 c316
private theorem c328 : tally 328=1090722696999 := bump (n:=318) c322 c318
private theorem c330 : tally 330=1302168795811 := bump (n:=320) c324 c320
private theorem c332 : tally 332=1554605830999 := bump (n:=322) c326 c322
private theorem c334 : tally 334=1855981224357 := bump (n:=324) c328 c324
private theorem c336 : tally 336=2215779055205 := bump (n:=326) c330 c326
private theorem c338 : tally 338=2645328527998 := bump (n:=328) c332 c328
private theorem c340 : tally 340=3158150020168 := bump (n:=330) c334 c330
private theorem c342 : tally 342=3770384886204 := bump (n:=332) c336 c332
private theorem c344 : tally 344=4501309752355 := bump (n:=334) c338 c334
private theorem c346 : tally 346=5373929075373 := bump (n:=336) c340 c336
private theorem c348 : tally 348=6415713414202 := bump (n:=338) c342 c338
private theorem c350 : tally 350=7659459772523 := bump (n:=340) c344 c340
private theorem c352 : tally 352=9144313961577 := bump (n:=342) c346 c342
private theorem c354 : tally 354=10917023166557 := bump (n:=344) c348 c344
private theorem c356 : tally 356=13033388847896 := bump (n:=346) c350 c346
private theorem c358 : tally 358=15560027375779 := bump (n:=348) c352 c348
private theorem c360 : tally 360=18576482939080 := bump (n:=350) c354 c350
private theorem c362 : tally 362=22177702809473 := bump (n:=352) c356 c352
private theorem c364 : tally 364=26477050542336 := bump (n:=354) c358 c354
private theorem c366 : tally 366=31609871786976 := bump (n:=356) c360 c356
private theorem c368 : tally 368=37737730185252 := bump (n:=358) c362 c358
private theorem c370 : tally 370=45053533481416 := bump (n:=360) c364 c360
private theorem c372 : tally 372=53787574596449 := bump (n:=362) c366 c362
private theorem c374 : tally 374=64214780727588 := bump (n:=364) c368 c364
private theorem c376 : tally 376=76663405268392 := bump (n:=366) c370 c366
private theorem c378 : tally 378=91525304781701 := bump (n:=368) c372 c368
private theorem c380 : tally 380=109268314209004 := bump (n:=370) c374 c370
private theorem c382 : tally 382=130450979864841 := bump (n:=372) c376 c372
private theorem c384 : tally 384=155740085509289 := bump (n:=374) c378 c374
private theorem c386 : tally 386=185931719477396 := bump (n:=376) c380 c376
private theorem c388 : tally 388=221976284646542 := bump (n:=378) c382 c378
private theorem c390 : tally 390=265008399718293 := bump (n:=380) c384 c380
private theorem c392 : tally 392=316382699342237 := bump (n:=382) c386 c382
private theorem c394 : tally 394=377716370155831 := bump (n:=384) c388 c384
private theorem c396 : tally 396=450940119195689 := bump (n:=386) c390 c386
private theorem c398 : tally 398=538358983988779 := bump (n:=388) c392 c388
private theorem c400 : tally 400=642724769874124 := bump (n:=390) c394 c390
private theorem c402 : tally 402=767322818537926 := bump (n:=392) c396 c392
private theorem c404 : tally 404=916075354144610 := bump (n:=394) c398 c394
private theorem c406 : tally 406=1093664889069813 := bump (n:=396) c400 c396
private theorem c408 : tally 408=1305681802526705 := bump (n:=398) c402 c398
private theorem c410 : tally 410=1558800124018734 := bump (n:=400) c404 c400
private theorem c412 : tally 412=1860987707607739 := bump (n:=402) c406 c402
private theorem c414 : tally 414=2221757156671315 := bump (n:=404) c408 c404
private theorem c416 : tally 416=2652465013088547 := bump (n:=406) c410 c406
private theorem c418 : tally 418=3166669510134444 := bump (n:=408) c412 c408
private theorem c420 : tally 420=3780557280690049 := bump (n:=410) c414 c410
private theorem c422 : tally 422=4513452720696286 := bump (n:=412) c416 c412
private theorem c424 : tally 424=5388426666805759 := bump (n:=414) c418 c414
private theorem c426 : tally 426=6433022293778596 := bump (n:=416) c420 c416
private theorem c428 : tally 428=7680122230830730 := bump (n:=418) c422 c418
private theorem c430 : tally 430=9168983947495808 := bump (n:=420) c424 c420
private theorem c432 : tally 432=10946475014474882 := bump (n:=422) c426 c422
private theorem c434 : tally 434=13068548897636489 := bump (n:=424) c428 c424
private theorem c436 : tally 436=15602006241274404 := bump (n:=426) c430 c426
private theorem c438 : tally 438=18626597245305612 := bump (n:=428) c432 c428
private theorem c440 : tally 440=22237532845132297 := bump (n:=430) c434 c430
private theorem c442 : tally 442=26548481255749286 := bump (n:=432) c436 c432
private theorem c444 : tally 444=31695146142942101 := bump (n:=434) c438 c434
private theorem c446 : tally 446=37839539086406701 := bump (n:=436) c440 c436
private theorem c448 : tally 448=45175078501054898 := bump (n:=438) c442 c438
private theorem c450 : tally 450=53932678988074398 := bump (n:=440) c444 c440
private theorem c452 : tally 452=64388020342155987 := bump (n:=442) c446 c442
private theorem c454 : tally 454=76870224643996999 := bump (n:=444) c448 c444
private theorem c456 : tally 456=91772218074481099 := bump (n:=446) c450 c446
private theorem c458 : tally 458=109563098843210885 := bump (n:=448) c452 c448
private theorem c460 : tally 460=130802903632071397 := bump (n:=450) c454 c450
private theorem c462 : tally 462=156160238416637086 := bump (n:=452) c456 c452
private theorem c464 : tally 464=186433323487207884 := bump (n:=454) c458 c454

def budget (d : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => budget d j + tally (d-2*j)

private theorem splitLen (xs : List Nat) (p : Nat → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e] <;> omega

theorem bound {i T Z R Y : Nat} (lo : i+16≤R) (hi : R≤T+5)
    (z : Y.testBit 0=false) (law : ∀ y, Family i T Z y → iter F (R-y.log2) y=Y)
    (j : Nat) (small : j≤8) (xs : List Nat) (nd : xs.Nodup)
    (ok : ∀ x∈xs, Family i T Z x ∧ x.log2<i+2*j) :
    xs.length ≤ budget (2*((R-i)/2)) j := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons x xs =>
      obtain ⟨⟨l,_⟩,h⟩ := ok x (by simp)
      omega
  | succ j ih =>
    let p := fun x : Nat => decide (x.log2<i+2*j)
    rw [← splitLen xs p,budget]
    apply Nat.add_le_add
    · apply ih (by omega) _ (nd.sublist List.filter_sublist)
      intro x mem
      obtain ⟨m,e⟩ := List.mem_filter.mp mem
      exact ⟨(ok x m).1,of_decide_eq_true e⟩
    let P := fun x : Nat => Family i T Z x ∧ i+2*j≤x.log2 ∧ x.log2<i+2*(j+1)
    refine cap (P:=P) ?_ ?_ z
    · refine ⟨_,nd.sublist List.filter_sublist,rfl,?_⟩
      intro x mem
      obtain ⟨m,e⟩ := List.mem_filter.mp mem
      simp [p] at e
      exact ⟨(ok x m).1,e,(ok x m).2⟩
    rintro x ⟨a,l,u⟩
    have eq := law x a
    have live := a.2.2.2
    have even : (R-x.log2)%2=0 := by
      apply Classical.byContradiction
      intro n
      have b := odd_read (h:=R-x.log2) (by omega) (survivesTo_mono (by omega) live)
      unfold readBit at b
      rw [eq,z] at b
      contradiction
    rw [show 2*((R-i)/2)-2*j=R-x.log2 by omega]
    exact ⟨survivesTo_mono (by omega) live,eq⟩


private theorem addB {d j a b : Nat} (p : budget d j=a) (q : tally (d-2*j)=b) :
    budget d (j+1)=a+b := by rw [budget,p,q]

private theorem counts8 {d : Nat} (lo : 454≤d) (hi : d≤464) (even : d%2=0) :
    budget d 8 ≤ 728664461441682749 ∨ (d=464 ∧ budget d 8=869922706427835735) := by
  have casesD : d=454 ∨ d=456 ∨ d=458 ∨ d=460 ∨ d=462 ∨ d=464 := by omega
  rcases casesD with rfl|rfl|rfl|rfl|rfl|rfl
  · left
    have e0 : budget 454 0=0 := rfl
    have e1 : budget 454 1=76870224643996999 := addB e0 c454
    have e2 : budget 454 2=141258244986152986 := addB e1 c452
    have e3 : budget 454 3=195190923974227384 := addB e2 c450
    have e4 : budget 454 4=240366002475282282 := addB e3 c448
    have e5 : budget 454 5=278205541561688983 := addB e4 c446
    have e6 : budget 454 6=309900687704631084 := addB e5 c444
    have e7 : budget 454 7=336449168960380370 := addB e6 c442
    have e8 : budget 454 8=358686701805512667 := addB e7 c440
    exact Nat.le_trans (Nat.le_of_eq e8) (by decide)
  · left
    have e0 : budget 456 0=0 := rfl
    have e1 : budget 456 1=91772218074481099 := addB e0 c456
    have e2 : budget 456 2=168642442718478098 := addB e1 c454
    have e3 : budget 456 3=233030463060634085 := addB e2 c452
    have e4 : budget 456 4=286963142048708483 := addB e3 c450
    have e5 : budget 456 5=332138220549763381 := addB e4 c448
    have e6 : budget 456 6=369977759636170082 := addB e5 c446
    have e7 : budget 456 7=401672905779112183 := addB e6 c444
    have e8 : budget 456 8=428221387034861469 := addB e7 c442
    exact Nat.le_trans (Nat.le_of_eq e8) (by decide)
  · left
    have e0 : budget 458 0=0 := rfl
    have e1 : budget 458 1=109563098843210885 := addB e0 c458
    have e2 : budget 458 2=201335316917691984 := addB e1 c456
    have e3 : budget 458 3=278205541561688983 := addB e2 c454
    have e4 : budget 458 4=342593561903844970 := addB e3 c452
    have e5 : budget 458 5=396526240891919368 := addB e4 c450
    have e6 : budget 458 6=441701319392974266 := addB e5 c448
    have e7 : budget 458 7=479540858479380967 := addB e6 c446
    have e8 : budget 458 8=511236004622323068 := addB e7 c444
    exact Nat.le_trans (Nat.le_of_eq e8) (by decide)
  · left
    have e0 : budget 460 0=0 := rfl
    have e1 : budget 460 1=130802903632071397 := addB e0 c460
    have e2 : budget 460 2=240366002475282282 := addB e1 c458
    have e3 : budget 460 3=332138220549763381 := addB e2 c456
    have e4 : budget 460 4=409008445193760380 := addB e3 c454
    have e5 : budget 460 5=473396465535916367 := addB e4 c452
    have e6 : budget 460 6=527329144523990765 := addB e5 c450
    have e7 : budget 460 7=572504223025045663 := addB e6 c448
    have e8 : budget 460 8=610343762111452364 := addB e7 c446
    exact Nat.le_trans (Nat.le_of_eq e8) (by decide)
  · left
    have e0 : budget 462 0=0 := rfl
    have e1 : budget 462 1=156160238416637086 := addB e0 c462
    have e2 : budget 462 2=286963142048708483 := addB e1 c460
    have e3 : budget 462 3=396526240891919368 := addB e2 c458
    have e4 : budget 462 4=488298458966400467 := addB e3 c456
    have e5 : budget 462 5=565168683610397466 := addB e4 c454
    have e6 : budget 462 6=629556703952553453 := addB e5 c452
    have e7 : budget 462 7=683489382940627851 := addB e6 c450
    have e8 : budget 462 8=728664461441682749 := addB e7 c448
    exact Nat.le_trans (Nat.le_of_eq e8) (by decide)
  · right; refine ⟨rfl,?_⟩
    have e0 : budget 464 0=0 := rfl
    have e1 : budget 464 1=186433323487207884 := addB e0 c464
    have e2 : budget 464 2=342593561903844970 := addB e1 c462
    have e3 : budget 464 3=473396465535916367 := addB e2 c460
    have e4 : budget 464 4=582959564379127252 := addB e3 c458
    have e5 : budget 464 5=674731782453608351 := addB e4 c456
    have e6 : budget 464 6=751602007097605350 := addB e5 c454
    have e7 : budget 464 7=815990027439761337 := addB e6 c452
    have e8 : budget 464 8=869922706427835735 := addB e7 c450
    exact e8

theorem ceiling {i T Z n : Nat} (lo : i+458≤T) (hi : T≤i+459)
    (batch : Batch (Family i T Z) n) :
    n≤728664461441682749 ∨ (T=i+459 ∧ n≤869922706427835735 ∧ readBit Z 5=false) := by
  obtain ⟨xs,nd,rfl,p⟩ := batch
  by_cases a : xs.length=0
  · left;omega
  obtain ⟨x,m⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
  obtain ⟨R,Y,l,u,z,f⟩ := align (by omega) (p x m)
  have b := bound (by omega) u z f 8 (by decide) xs nd (fun y h => ⟨p y h,(p y h).2.1⟩)
  rcases counts8 (d:=2*((R-i)/2)) (by omega) (by omega) (by omega) with c|⟨c,w⟩
  · left;omega
  right
  refine ⟨by omega,by omega,?_⟩
  have e := f x (p x m)
  obtain ⟨_,v,g,_⟩ := p x m
  rw [show R-x.log2=T-x.log2+5 by omega,iter_F_add,g] at e
  unfold readBit
  rw [e,z]


theorem early {i T Z : Nat} (lo : i+15≤T) (hi : T≤i+458) :
    ¬ Many i (i+16) T Z 869922706427835735 := by
  rintro ⟨m,b,xs,nd,len,p⟩
  have a : Batch (Family i (i+458) (iter F (i+458-T) Z)) m := by
    refine ⟨xs,nd,len,?_⟩
    intro x hx
    obtain ⟨l,u,e,s⟩ := p x hx
    refine ⟨l,u,?_,s _⟩
    rw [show i+458-x.log2=T-x.log2+(i+458-T) by omega,iter_F_add,e]
  have := ceiling (by omega) (by omega) a
  omega

theorem backFive {x D Y : Nat} (h : 5≤D) (ok : SurvivesTo x (D+11))
    (e : iter F D x=Y) (z : Y.testBit 0=false) :
    trace (iter F (D-5) x) 5=List.replicate 5 true := by
  apply List.ext_getElem
  · rw [trace_length,List.length_replicate]
  intro j hj _
  rw [trace_length] at hj
  rw [List.getElem_replicate,trace_getElem _ _ _ hj]
  change readBit (iter F (D-5) x) j=true
  rw [reading]
  cases b : readBit x (D-5+j) with
  | true => rfl
  | false =>
    have g := sizeGap x (D-5+j)
    have bad := gap_spec (survivesTo_mono (by omega) ok) b (5-j) (by omega)
    rw [show D-5+j+(5-j)=D by omega,decide_eq_true (by omega :
      0<5-j ∧ 5-j<gap x (D-5+j))] at bad
    unfold readBit at bad
    rw [e,z] at bad
    contradiction
