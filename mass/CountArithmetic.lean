import ResetCount
open ResetCount
namespace CountLift
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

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
private theorem c466 : tally 466=222575121706552496 := bump (n:=456) c460 c456
private theorem c468 : tally 468=265723337259847971 := bump (n:=458) c462 c458
private theorem c470 : tally 470=317236227119279281 := bump (n:=460) c464 c460
private theorem c472 : tally 472=378735360123189582 := bump (n:=462) c466 c462
theorem first_count : tally 332=1554605830999 := c332
theorem bounds {d : Nat} (l : 132≤d) (h : d≤140) (even : d%2=0) :
    31236≤tally d ∧ 186433323487207884≤tally (332+d) ∧
    tally 332*tally d<tally (332+d) := by
  rw [counts d (by omega),first_count]
  rcases (show d=132 ∨ d=134 ∨ d=136 ∨ d=138 ∨ d=140 by omega) with rfl|rfl|rfl|rfl|rfl
  · rw [show 332+132=464 by decide,c464]; decide +kernel
  · rw [show 332+134=466 by decide,c466]; decide +kernel
  · rw [show 332+136=468 by decide,c468]; decide +kernel
  · rw [show 332+138=470 by decide,c470]; decide +kernel
  · rw [show 332+140=472 by decide,c472]; decide +kernel
#print axioms bounds
theorem broad {D : Nat} (l : 450≤D) (h : D≤472) (e : D%2=0) :
    53932678988074398≤tally D := by
  rcases (show D=450 ∨ D=452 ∨ D=454 ∨ D=456 ∨ D=458 ∨ D=460 ∨ D=462 ∨ D=464 ∨ D=466 ∨ D=468 ∨ D=470 ∨ D=472 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [c450];decide
  · rw [c452];decide
  · rw [c454];decide
  · rw [c456];decide
  · rw [c458];decide
  · rw [c460];decide
  · rw [c462];decide
  · rw [c464];decide
  · rw [c466];decide
  · rw [c468];decide
  · rw [c470];decide
  · rw [c472];decide

def quota : Nat → Nat
  | 0 => 0
  | j+1 => quota j+tally (464-2*j)

private theorem addQuota {j m b : Nat} (p : quota j=m) (q : tally (464-2*j)=b) :
    quota (j+1)=m+b := by rw [quota,p,q]

private theorem q0 : quota 0=0 := rfl
private theorem q1 : quota 1=186433323487207884 := addQuota q0 c464
private theorem q2 : quota 2=342593561903844970 := addQuota q1 c462
private theorem q3 : quota 3=473396465535916367 := addQuota q2 c460
private theorem q4 : quota 4=582959564379127252 := addQuota q3 c458
private theorem q5 : quota 5=674731782453608351 := addQuota q4 c456
private theorem q6 : quota 6=751602007097605350 := addQuota q5 c454
private theorem q7 : quota 7=815990027439761337 := addQuota q6 c452
theorem quota8 : quota 8=869922706427835735 := addQuota q7 c450

theorem compare {j d : Nat} (hj : j<8) (lo : 132≤d) (hi : d≤140) (e : d%2=0) :
    tally (464-2*j)≤tally (332+d-2*j) := by
  have inc (a : Nat) (l : 450≤a) (h : a≤470) (even : a%2=0) : tally a≤tally (a+2) := by
    rcases (show a=450 ∨ a=452 ∨ a=454 ∨ a=456 ∨ a=458 ∨ a=460 ∨ a=462 ∨ a=464 ∨ a=466 ∨ a=468 ∨ a=470 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [c450,show 450+2=452 by decide,c452];decide
    · rw [c452,show 452+2=454 by decide,c454];decide
    · rw [c454,show 454+2=456 by decide,c456];decide
    · rw [c456,show 456+2=458 by decide,c458];decide
    · rw [c458,show 458+2=460 by decide,c460];decide
    · rw [c460,show 460+2=462 by decide,c462];decide
    · rw [c462,show 462+2=464 by decide,c464];decide
    · rw [c464,show 464+2=466 by decide,c466];decide
    · rw [c466,show 466+2=468 by decide,c468];decide
    · rw [c468,show 468+2=470 by decide,c470];decide
    · rw [c470,show 470+2=472 by decide,c472];decide
  suffices aux : ∀ m, m≤4 → tally (464-2*j)≤tally (464-2*j+2*m) by
    rw [show 332+d-2*j=464-2*j+2*((d-132)/2) by omega]
    exact aux _ (by omega)
  intro m
  induction m with
  | zero => intro;exact Nat.le_refl _
  | succ m ih =>
    intro h
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Nat.le_trans (ih (by omega)) (inc _ (by omega) (by omega) (by omega))
#print axioms quota8
#print axioms compare
end CountLift
