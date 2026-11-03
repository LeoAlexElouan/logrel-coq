From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation Monad.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Poly Pi Application.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Lemma isLRFun_isWfFun `{GenericTypingProperties}
  {l Γ F F' G G' t} (RΠFG : [Γ ||-S< l > tProd F G ≅ tProd F' G'])
  (Rt : isLRFun (normRedΠ RΠFG) t)
  : isWfFun Γ F G t.
Proof.
  assert (wfΓ: [|- Γ]) by (escape ; gen_typing).
  destruct Rt as [??? wtA convtyA eqt| | |].
  + epose proof (instKripkeFamTm wfΓ eqt).
    escape; now constructor.
  + now constructor.
  + now constructor.
  + now constructor.
Qed.

Generalizable All Variables.

Lemma eta_expand'_one_subst `(ρ : Δ ≤ Γ) F t a : (eta_expand' Γ F t)⟨wk_up F ρ⟩[a..] = tApp t⟨ρ⟩ a.
Proof.
  now rewrite <- wk_app, to_subst_sound, <- subst_app,
    <- wk_up_wk1, <- to_subst_sound, shift_subst1.
Qed.

Section LambdaRed.
Context `{GenericTypingProperties}.

  Lemma LamLRFun' Γ l (A B : term) (ΠA : PiRedTy Γ l A B) : forall A' t : term,
    [Γ |- A'] -> [Γ |- PiRedTy.domL ΠA ≅ A'] ->
    (forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (wfΔ : [ |- Δ])
      (ha : [Δ ||-S< l > a ≅ b
        : _ | PolyRed.shpRed ΠA ρ wfΔ ]),
      [Δ ||-< l > t⟨wk_up (ParamRedTy.domL ΠA) ρ⟩[a ..] ≅ t⟨wk_up (ParamRedTy.domR ΠA) ρ⟩[b ..] :
        _ | PolyRed.posRed ΠA ρ wfΔ ha]) ->
    isLRFun ΠA (tLambda A' t).
  Proof.
    intros ?? HA' HΠA Rtt'.
    constructor; tea.
  Qed.

  Lemma irrFuneqs {l l1 l2 Γ A1 A2 B1 B2} (ΠA1: [Γ ||-Π< l1 > A1 ≅ B1]) (ΠA2: [Γ ||-Π< l2 > A2 ≅ B2])
    (RA : [Γ ||-S<l> A1 ≅ A2]) : ∑ R : [Γ ||-Π< l > A1 ≅ A2],
      [× RA = LRPi' R, ParamRedTy.domL R = ParamRedTy.domL ΠA1, ParamRedTy.domR R = ParamRedTy.domL ΠA2,
        ParamRedTy.codL R = ParamRedTy.codL ΠA1 & ParamRedTy.codR R = ParamRedTy.codL ΠA2].
  Proof.
    pose proof (invLREqL_whred (LRPi' ΠA1) RA) as (R&[? e1 e2]); cbn in e1,e2;
    pose proof (whredty_det (whredtyR R) (whredtyL ΠA2)) as [= e3 e4]; cbn.
    exists R.
    now split.
  Defined.

  Lemma irrisLRFun {l l1 l2 Γ A1 A2 B1 B2} {t} (ΠA1: [Γ ||-Π< l1 > A1 ≅ B1]) (ΠA2: [Γ ||-Π< l2 > A2 ≅ B2]) :
    [Γ ||-S<l> A1 ≅ A2] -> isLRFun ΠA1 t -> isLRFun ΠA2 t.
  Proof.
    intros RA isfun.
    pose proof (irrFuneqs ΠA1 ΠA2 RA) as (R&[-> edom1 edom2 ecod1 ecod2]).
    destruct isfun as [????? app| | | ].
    2-4 :constructor; first [ eapply convneu_conv; tea | etransitivity; tea; symmetry]; cbn;
      rewrite <- edom1, <- edom2, <- ecod1, <- ecod2;
      eapply R.
    apply LamLRFun'; tea.
    1: etransitivity ; tea; cbn; symmetry;
      rewrite <- edom1, <- edom2;
      eapply R.
    intros; eapply irrLRCum; [|eapply app].
    rewrite <- ecod1, <- ecod2.
    eapply R.(PolyRed.posRed), lrefl, SirrLRCum; tea.
    rewrite <- edom2; symmetry; now eapply R.(PolyRed.shpRed).
    Unshelve. all: tea.
    now eapply SirrLRCum; tea; symmetry; rewrite <- edom1, <- edom2; eapply R.(PolyRed.shpRed).
  Qed.

  Lemma isLRFun_isWfFun'
    {l Γ F F' G G' t} (RΠFG : [Γ ||-Π< l > tProd F G ≅ tProd F' G'])
    (Rt : isLRFun RΠFG t)
    : isWfFun Γ F G t.
  Proof.
    unshelve eapply isLRFun_isWfFun.
    4: now eapply LRPi'.
    eapply irrisLRFun, Rt.
    now eapply lrefl, LRPi'.
  Qed.

  Lemma irrPiRedTm {l l1 l2 Γ A1 A2 B1 B2} {t} (ΠA1: [Γ ||-Π< l1 > A1 ≅ B1]) (ΠA2: [Γ ||-Π< l2 > A2 ≅ B2]) :
    [Γ ||-S<l> A1 ≅ A2] -> PiRedTm ΠA1 t -> PiRedTm ΠA2 t.
  Proof.
    intros RA Rt.
    exists Rt.(PiRedTmEq.nf).
    1:pose proof (irrFuneqs ΠA1 ΠA2 RA) as (R&[e edom1 edom2 ecod1 ecod2]);
      eapply redtmwf_conv; [eapply Rt|]; cbn;
      rewrite <- edom1, <- edom2, <- ecod1, <- ecod2;
      eapply R.
    now eapply irrisLRFun, Rt.
  Defined.

  Lemma eqApp' {Γ l A B} {ΠA : [Γ ||-Π< l > A ≅ B]} {t u}
    (Rtu : [Γ ||-Π t ≅ u : _ | ΠA]) 
    (nfL := PiRedTmEq.nf (PiRedTmEq.redL Rtu)) (nfR := PiRedTmEq.nf (PiRedTmEq.redR Rtu)):
    forall {Δ} wfΔ ρ {a b} (hab : [Δ ||-S< l > a ≅ b : _ | PolyRed.shpRed ΠA ρ wfΔ]),
    [Δ ||-< l > (tApp nfL⟨ρ⟩ a) ≅ (tApp nfR⟨ρ⟩ b) :_ | PolyRed.posRed ΠA ρ wfΔ hab].
  Proof.
    intros.
    eapply (PiRedTmEq.eqApp Rtu ρ wfΔ hab).
  Qed.

(*   Section PolyRed. *)

  #[projections(primitive)]Record PolyRed {Γ l F F' G G'} := {
    shpRed : [Γ ||-< l > F ≅ F'];
    posRed : forall Δ (wfΔ: [|-Δ]) (ρ : Δ ≤ Γ)
      `(Rab : [Δ ||-< l > a ≅ b : term_decl F⟨ρ⟩ | wkLRTy ρ wfΔ shpRed]),
      [Δ ||-< l > G⟨wk_up F ρ⟩[a..] ≅ G'⟨wk_up F' ρ⟩[b..]];
  }.
  #[global]Arguments PolyRed : clear implicits.


  #[global]Instance perPolyRed Γ l F F': PER (PolyRed Γ l F F').
  Proof.
    constructor.
    + intros G G' [RFF' eGG'].
      unshelve econstructor.
      - eapply RFF'.
      - intros ??????.
        symmetry; unshelve eapply eGG'; tea.
        now symmetry.
    + intros G G' G'' [RFF' eGG'] [RFF'' eG'G''].
      unshelve econstructor.
      - eapply RFF'.
      - intros ??????.
        etransitivity; [unshelve eapply eGG' | unshelve eapply eG'G'']; tea.
        eapply urefl, irrLR, Rab.
  Qed.

  Lemma perPolyRedshp {Γ l G G'} : PER (fun F F' => PolyRed Γ l F F' G G').
  Proof.
    constructor.
    + intros F F' [RFF' pGG'].
      unshelve econstructor.
      - now symmetry.
      - intros ??????.
        unshelve eapply pGG', irrLRConv, Rab; tea.
        symmetry.
        now eapply wkLRTy, RFF'.
    + intros F F' F'' [RFF' pGG'] [RFF'' pG'G''].
      unshelve econstructor.
      - now etransitivity.
      - intros ??????.
        now unshelve eapply pGG', irrLR, Rab.
  Qed.

  Lemma wfc_PolyRed `(pFGF'G' : PolyRed Γ l F F' G G') : [|-Γ].
  Proof.
    destruct pFGF'G'; escape; gtyping.
  Qed.

  Lemma PolyRedRed `(pFGF'G' : PolyRed Γ l F F' G G') :
    [Γ,, F ||-< l > G ≅ G'].
  Proof.
    rewrite <- (@wk1_eta Γ F G), <- (@wk1_eta Γ F G').
    unshelve eapply pFGF'G', var0, eq_refl; tea.
    eapply wfc_cons; destruct pFGF'G'; escape; gtyping.
  Qed.

  Lemma PolyRedRed' `(pFGF'G' : PolyRed Γ l F F' G G') :
    [Γ,, F' ||-< l > G ≅ G'].
  Proof.
    rewrite <- (@wk1_eta Γ F' G), <- (@wk1_eta Γ F' G').
    unshelve eapply pFGF'G', var0conv, convty_wk, convty_equiv.
    1,2: eapply wfc_cons.
    all: destruct pFGF'G'; escape; gtyping.
  Qed.

  Lemma PolyRedNow `(pFGF'G' : PolyRed Γ l F F' G G') `(Rab : [_ ||-< _ > a ≅ b : _ | shpRed pFGF'G']) :
    [Γ ||-< l > G[a..] ≅ G'[b..]].
  Proof.
    replace G with G⟨wk_up F (@wk_id Γ)⟩.
    replace G' with G'⟨wk_up F' (@wk_id Γ)⟩.
    2,3 : now rewrite wk_up_wk_id, wk_id_ren_on.
    unshelve eapply pFGF'G'; tea.
    1: escape; gtyping.
    eapply irrLREq, Rab.
    now rewrite wk_id_ren_on.
  Qed.

  #[projections(primitive)]Record PolyRedTm `(pFG : PolyRed Γ l F F' G G') t t' := {
    tmRed : forall Δ (wfΔ: [|-Δ]) (ρ : Δ ≤ Γ)
      `(Rab : [Δ ||-< l > a ≅ b : term_decl F⟨ρ⟩ | wkLRTy ρ wfΔ (shpRed pFG)]),
      [Δ ||-< l > t⟨wk_up F ρ⟩[a..] ≅ t'⟨wk_up F' ρ⟩[b..] : _ | posRed pFG Δ wfΔ ρ Rab];
    }.
  Arguments tmRed {_ _ _ _ _ _ _ _ _} _ _ _ _ {_ _}.

  #[global]Instance perPolyRedTm `(pGG' : PolyRed Γ l F F' G G') : PER (PolyRedTm pGG').
  Proof.
    constructor.
    + intros t t' ptt'.
      constructor; symmetry.
      unshelve eapply irrLRConv, ptt'; tea.
      { now symmetry. }
      set (pG := lrefl pGG').
      now unshelve eapply pG, PER_Symmetric, irrLR, Rab.
    + intros t t' t'' ptt' pt't''.
      constructor; etransitivity.
      - eapply ptt'.
      - unshelve eapply irrLRConv, pt't''; tea.
        { now eapply urefl. }
        set (pG := lrefl pGG').
        now unshelve eapply pG, PER_Symmetric, irrLR, Rab.
  Qed.
  Lemma PolyRedTmRed `(pFG : PolyRed Γ l F F' G G') `(pt : PolyRedTm pFG t t') :
    [Γ,, F ||-< l > t ≅ t' : _ | PolyRedRed pFG].
  Proof.
    rewrite <- (@wk1_eta Γ F t), <- (@wk1_eta Γ F t').
    unshelve eapply irrLREq, pt; tea.
    + eapply wfc_cons; destruct pFG; escape; gtyping.
    + now eapply var0.
    + now rewrite wk1_eta.
  Qed.

  Lemma PolyRedTmRed' `(pFG : PolyRed Γ l F F' G G') `(pt : PolyRedTm pFG t t') :
    [Γ,, F' ||-< l > t ≅ t' : _ | PolyRedRed' pFG].
  Proof.
    rewrite <- (@wk1_eta Γ F' t), <- (@wk1_eta Γ F' t').
    unshelve eapply irrLREq, pt; tea.
    + eapply wfc_cons; destruct pFG; escape; gtyping.
    + eapply var0conv, convty_wk, PER_Symmetric; tea.
      1: eapply wfc_cons.
      all: destruct pFG; escape; gtyping.
    + change G⟨_⟩ with G⟨wk_up F (@wk1 Γ F)⟩. now rewrite wk1_eta.
  Qed.

  Lemma PolyRedTmNow `(pFG : PolyRed Γ l F F' G G') `(pt : PolyRedTm pFG t t')
      `(Rab : [Γ ||-S< l > a ≅ b : F | shpRed pFG]) :
    [Γ ||-< l > t[a..] ≅ t'[b..] : term_decl G[a..] | PolyRedNow pFG Rab].
  Proof.
    replace t with t⟨wk_up F (@wk_id Γ)⟩.
    replace t' with t'⟨wk_up F' (@wk_id Γ)⟩.
    2,3 : now rewrite wk_up_wk_id, wk_id_ren_on.
    unshelve eapply irrLREq, pt; tea.
    1: now eapply wfc_PolyRed.
    2: now rewrite wk_up_wk_id, wk_id_ren_on.
    eapply irrLREq, Rab.
    now rewrite wk_id_ren_on.
  Qed.

  Lemma wkPolyRed `(ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) `(pFG : PolyRed Γ l F F' G G') :
    PolyRed Δ l F⟨ρ⟩ F'⟨ρ⟩ G⟨wk_up F ρ⟩ G'⟨wk_up F' ρ⟩.
  Proof.
    unshelve econstructor.
    + now eapply wkLRTy, pFG.
    + intros Ξ wfΞ ρΞ ???.
    rewrite ! wk_comp_ren_on, (wk_up_wk_comp (A:=F) ρ),
      (wk_up_wk_comp (A:=F') ρ).
    unshelve eapply pFG, irrLREq, Rab; tea.
    now rewrite wk_comp_ren_on.
  Qed.

  Lemma irrPolyRedTm `(pFGG' : PolyRed Γ l F F' G G') `(pFGG'' : PolyRed Γ l F F'' G G'')
    `(pt : PolyRedTm pFGG' t t'):
      PolyRedTm pFGG'' t t'.
  Proof.
    constructor.
    intros ??????.
    unshelve eapply irrLR, pt; tea.
    eapply irrLR, Rab.
  Qed.

  Lemma irrPolyRedTmConv `(pFG' : PolyRed Γ l F' F G' G) `(pFG'' : PolyRed Γ l F' F'' G' G'')
    `(pFG''' : PolyRed Γ l F'' F''' G'' G''')
    `(pt : PolyRedTm pFG' t t'):
      PolyRedTm pFG''' t t'.
  Proof.
    constructor.
    intros ??????.
    unshelve eapply irrLRConv, pt; tea.
    unshelve eapply irrLRConv, Rab.
    - symmetry; now eapply wkLRTy, pFG''.
    - unshelve eapply pFG'', lrefl, irrLRConv, Rab; tea.
      symmetry; now eapply wkLRTy, pFG''.
  Qed.

  Lemma wkPolyRedTm {Δ} `(ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) `(pFG : PolyRed Γ l F F' G G')
    `(pt : PolyRedTm pFG t t') :
    PolyRedTm (wkPolyRed ρ wfΔ pFG) t⟨wk_up F ρ⟩ t'⟨wk_up F' ρ⟩.
  Proof.
    constructor.
    intros Ξ wfΞ ρΞ ???.
    eapply irrLREq.
    shelve.
    rewrite ! wk_comp_ren_on, (wk_up_wk_comp (A:=F) ρ),
      (wk_up_wk_comp (A:=F') ρ).
    unshelve eapply pt; tea.
    eapply irrLREq, Rab.
    now rewrite wk_comp_ren_on.
    Unshelve.
    now rewrite wk_comp_ren_on, <- wk_up_wk_comp.
  Qed.


  Definition SbetaRedTy `{RF : [Γ ||-S< l > F ≅ F']}
    `(pGG' : PolyRed Γ l F F' G G')
    `(Rab : [Γ ||-S< l > a ≅ b : F | RF]) :
      [Γ ||-< l > G[a..] ≅ G'[b..]].
  Proof.
    intros.
    unshelve eapply PolyRedNow, Wpack_return', Rab.
    2: eapply pGG'.
  Defined.

  Lemma SbetaRed `{RF : [Γ ||-S< l > F ≅ F']}
    `(pGG' : PolyRed Γ l F F' G G')
    `(Rab : [Γ ||-S< l > a ≅ b : F | RF])
    `(ptt' : PolyRedTm pGG' t t') :
    [Γ ||-< l > tApp (tLambda F t) a ≅ t[a..] : term_decl G[a..] | SbetaRedTy pGG' Rab].
  Proof.
    pose (Rtt' := PolyRedTmRed _ ptt').
    eapply redSubstLeftTmEq.
    2: eapply redtm_beta; now escape.
    unshelve eapply lrefl, irrLR, PolyRedTmNow, ptt'.
    2: eapply Wpack_return', Rab.
  Qed.

  Lemma SbetaRed' `{RF : [Γ ||-S< l > F ≅ F']}
    `(pGG' : PolyRed Γ l F F' G G')
    `(Rab : [Γ ||-S< l > a ≅ b : F | RF])
    `(ptt' : PolyRedTm pGG' t t') :
    [Γ ||-< l > tApp (tLambda F' t) a ≅ t[a..] : term_decl G[a..] | SbetaRedTy pGG' Rab].
  Proof.
    pose (Rtt' := PolyRedTmRed' _ ptt').
    eapply redSubstLeftTmEq.
    2: eapply redtm_beta; escape; tea; eapply ty_conv; tea.
    unshelve eapply lrefl, irrLR, PolyRedTmNow, ptt'.
    2: eapply Wpack_return', Rab.
  Qed.

  Section Strong.

  Context {Γ F F' G G' l}
    {RF : [Γ ||-S< l > F ≅ F']}
    `(pGG' : PolyRed Γ l F F' G G').
  Let wfΓ : [|-Γ].
  Proof. escape; gtyping. Qed.

  Let pFG : PolyRed Γ l F F G G.
  Proof. eapply lrefl.
    unshelve econstructor.
    - eapply lrefl, pGG'.
    - intros ??????.
      now unshelve eapply pGG', irrLR, Rab.
  Qed.

  Let wfΓF : [|- Γ,, F ].
  Proof. now eapply wfc_cons; escape. Qed.
  Let wfΓF' : [|- Γ,, F' ].
  Proof. now eapply wfc_cons; escape. Qed.

  Let RGG' : [Γ,,F ||-< l > G ≅ G' ].
  Proof.
    now eapply PolyRedRed, pGG'.
  Defined.
  Let RGG'' : [Γ,,F' ||-< l > G ≅ G' ].
  Proof.
    now eapply PolyRedRed', pGG'.
  Defined.
  Lemma LambdaPiRed : [Γ ||-S< l > tProd F G ≅ tProd F' G'].
  Proof.
    eapply LRPi'.
    econstructor; escape.
    + constructor; [eapply redtywf_refl, wft_prod| |]; tea.
    + constructor; [eapply redtywf_refl, wft_prod| |]; tea.
    + tea.
    + now eapply convty_prod.
    + unshelve econstructor.
      - intros ?? wfΔ.
        now eapply SwkLR.
      - intros ????? Rab.
        now unshelve eapply pGG', Wpack_return', Rab.
  Qed.
  Let RΠFG := LambdaPiRed.

  Section Cong.

  Context `(ptt' : PolyRedTm pGG' t t').

  Let pt : PolyRedTm pGG' t t.
  Proof. eapply lrefl, ptt'. Qed.

  Let pt' : PolyRedTm pGG' t' t'.
  Proof. eapply urefl, ptt'. Qed.


  Let Rtt' : [Γ,,F ||-< l > t ≅ t' : G | RGG' ].
  Proof.
    now eapply PolyRedTmRed.
  Qed.
  Let Rtt'' : [Γ,,F' ||-< l > t ≅ t' : G | RGG'' ].
  Proof.
    now eapply PolyRedTmRed'.
  Qed.

  Let pGG'now : forall `(Rab : [Γ ||-S< l > a ≅ b : F | RF]),
      [Γ ||-< l > G[a..] ≅ G'[b..]].
  Proof.
    intros.
    unshelve eapply PolyRedNow, Wpack_return', Rab.
    2: easy.
  Defined.

  Let ptt'now : forall `(Rab : [Γ ||-S< l > a ≅ b : F | RF]),
      [Γ ||-< l > t[a..] ≅ t'[b..] : _ | pGG'now Rab].
  Proof.
    intros.
    eapply PolyRedTmNow, ptt'.
  Qed.


(*   Lemma SbetaRed `(Rab : [Γ ||-S< l > a ≅ b : F | RF]) :
    [Γ ||-< l > tApp (tLambda F t) a ≅ t[a..] : term_decl G[a..] | pGG'now Rab].
  Proof.
    eapply redSubstLeftTmEq.
    2: eapply redtm_beta; now escape.
    eapply lrefl, ptt'now.
  Qed. *)

  Lemma lamPiRedTm :
    PiRedTm (normRedΠ RΠFG) (tLambda F t).
  Proof.
    set (R := normRedΠ RΠFG).
    exists (tLambda F t).
    1: now escape; eapply redtmwf_refl, ty_lam.
    eapply LamLRFun'; escape; tea; [now eapply lrefl|].
    intros ????? Rab.
    unshelve eapply irrLR, pt; tea.
    eapply Wpack_return', Rab.
  Defined.

  Lemma lamPiRedTm' :
    PiRedTm (normRedΠ RΠFG) (tLambda F' t').
  Proof.
    set (R := normRedΠ RΠFG).
    exists (tLambda F' t').
    { escape. eapply redtmwf_refl, ty_conv.
      + eapply ty_lam; tea.
      + eapply convty_prod, lrefl; tea.
        now symmetry. }
    eapply LamLRFun'; escape ;tea.
    intros ????? Rab.
    unshelve eapply irrLR, pt'; tea.
    eapply Wpack_return', Rab.
  Defined.


  Lemma SlamCongRed :
    [Γ ||-S<l> tLambda F t ≅ tLambda F' t' : tProd F G | RΠFG ].
  Proof.
    eapply canonPi_inv.
    unshelve eapply Pi.Build_PiRedTmEq'.
    { eapply lamPiRedTm. }
    { eapply lamPiRedTm'. }
    + cbn. unshelve (eapply lambda_cong; try (escape; eassumption)).
      1,2: now eapply lrefl; escape.
    + intros ????? Rab.
      unfold lamPiRedTm, lamPiRedTm';
        cbn [PiRedTmEq.nf].
      rewrite <-! wk_lam.
      etransitivity; [|etransitivity].
      - unshelve eapply irrLR, SbetaRed, wkPolyRedTm, ptt'; tea.
      - unshelve eapply irrLR, ptt'; tea.
        now eapply Wpack_return'.
      - symmetry.
        unshelve eapply irrLRConv, SbetaRed', PER_Symmetric, wkPolyRedTm, ptt'; tea.
        * shelve.
        * eapply urefl; tea.
        * unshelve eapply posRed, PER_Symmetric, irrLR, Wpack_return, Rab; tea.
  Qed.

(*   Let pGG'now : forall `(Rab : [Γ ||-S< l > a ≅ b : F | RF]),
      [Γ ||-< l > G[a..] ≅ G'[b..]].
  Proof.
    intros.
    now unshelve eapply PolyRedNow, Wpack_return', Rab.
  Defined.

  Let ptt'now : forall `(Rab : [Γ ||-S< l > a ≅ b : F | RF]),
      [Γ ||-< l > t[a..] ≅ t'[b..] : _ | pGG'now Rab].
  Proof.
    intros.
    eapply PolyRedTmNow, ptt'.
  Qed. *)

  Lemma SbetaRed'' `(Rab : [Γ ||-S< l > a ≅ b : F | RF]) :
    [Γ ||-< l > tApp (tLambda F t) a ≅ t[a..] : term_decl G[a..] | pGG'now Rab].
  Proof.
    eapply redSubstLeftTmEq.
    2: eapply redtm_beta; now escape.
    eapply lrefl, ptt'now.
  Qed.

  End Cong.

  Section Eta.

  Lemma etaNfRed `(Rt : [Γ ||-S< l > t : _ | RΠFG]) :
    [Γ,, F ||-< l > eta_expand' Γ F t ≅
      eta_expand' Γ F (canonPi Rt).(PiRedTmEq.redL).(PiRedTmEq.nf) : _ | RGG'].
  Proof.
    set (Πt := canonPi Rt).
    destruct Πt.
    eapply redSubstLeftTmEq.
    + cbn delta iota.
      unshelve eapply PER_Symmetric, irrLREq, eqApp.
      shelve.
      - tea.
      - eapply Svar0; now escape.
      - eapply wk1_eta.
    + rewrite <- (@wk1_eta Γ F G).
      eapply redtm_app, ty_var; tea.
      - rewrite wk_prod.
        eapply redtm_wk; tea.
        eapply redR.
      - eapply in_here'.
  Qed.

  Context `(ptt' : PolyRedTm pGG' (eta_expand' Γ F t) (eta_expand' Γ F t')).

  Lemma SetaeqRed
    (Rt : [Γ ||-S< l > t : _ | RΠFG])
    (Rt' : [Γ ||-S< l > t' : _ | RΠFG]) :
    [Γ ||-S< l > t ≅ t' : _ | RΠFG].
  Proof.
    set (Πt := canonPi Rt).
    set (Πt' := canonPi Rt').
    unshelve eapply canonPi_inv, Build_PiRedTmEq'.
    + eapply Πt.
    + eapply Πt'.
    + eapply convtm_eta.
      - now escape.
      - now escape.
      - now destruct Πt as [[nft []]].
      - destruct Πt as [[nft []]].
        now eapply isLRFun_isWfFun.
      - now destruct Πt' as [[nft' []]].
      - destruct Πt' as [[nft' []]].
        now eapply isLRFun_isWfFun.
      - cbn.
        etransitivity; [etransitivity|].
        3 : eapply escapeSplitTm, etaNfRed.
        1: symmetry; eapply escapeSplitTm, etaNfRed.
        now unshelve eapply escapeSplitTm, PolyRedTmRed, ptt'.
    + intros ????? Rab.
      cbn zeta.
      etransitivity; [symmetry | etransitivity]; cycle 2.
      - destruct Πt' as [[nft' []]].
        eapply redSubstLeftTmEq.
        cbn delta iota.
        1:{ unshelve eapply lrefl, irrLRConv, eqApp.
          + shelve.
          + tea.
          + now eapply urefl.
          + now unshelve eapply pFG, PER_Symmetric,
            Wpack_return', Rab. }
        eapply redtm_conv.
        * eapply redtm_app.
          2: now escape.
          erewrite wk_prod.
          eapply redtm_wk; tea.
        * now unshelve eapply escapeSplitTy, pFG, PER_Symmetric,
            Wpack_return', Rab.
      - destruct Πt as [[nft []]].
        eapply redSubstLeftTmEq.
        1: now unshelve eapply lrefl, irrLR, eqApp.
        eapply redtm_app.
        1: now rewrite wk_prod; eapply redtm_wk.
        now escape.
      - replace (tApp _ _) with (eta_expand' Γ F t)⟨wk_up F ρ⟩[a..].
        replace (tApp _ b) with (eta_expand' Γ F t')⟨wk_up F ρ⟩[b..].
        2-3: rewrite <- wk_app, to_subst_sound, <- subst_app;
          f_equal;
          now rewrite <- wk_up_wk1, <- to_subst_sound, shift_subst1.
        unshelve eapply irrLR, ptt'; tea.
        eapply Wpack_return', Rab.
  Qed.


  End Eta.

  End Strong.
Lemma RedΠdom  {Γ F F' G G' l} {wfΓ:[|-Γ]}
    (RΠFG : [Γ ||-S< l > tProd F G ≅ tProd F' G']) :
    [Γ ||-S< l > F ≅ F'].
Proof.
  rewrite <- (wk_id_ren_on Γ), <- (wk_id_ren_on Γ F).
  now eapply (normRedΠ RΠFG).(ParamRedTy.polyRed).(Helper.PolyRed.shpRed).
Qed.
  Section Weak.

  Lemma SProdPolyRed `(RΠFG : [Γ ||-S< l> tProd F G ≅ tProd F' G']) :
    PolyRed Γ l F F' G G'.
  Proof.
    assert (wfΓ : [|-Γ]) by now escape; gtyping.
    pose proof (pΠ := (normRedΠ RΠFG).(ParamRedTy.polyRed)).
    Search PolyRed.PolyRed.
    cbn in pΠ.
    destruct pΠ as [RF eG].
    opector.
    - rewrite <- (wk_id_ren_on Γ), <- (wk_id_ren_on Γ F).
      now eapply WAd_return, RF.
    - intros.
      eapply (dSplit_bind Rab).
      intros Ξ wfΞ ρΞ ow oRab.
      eapply WAdrefold.
      erewrite ! subst_ren_wk_up, ! wk_comp_ren_on, ! wk_up_wk_comp.
      unshelve eapply eG, SirrLREq, Rab; tea.
      now rewrite wk_comp_ren_on.
  Qed.

  Lemma ProdPolyRed `(RΠFG : [Γ ||-< l> tProd F G ≅ tProd F' G']) :
    PolyRed Γ l F F' G G'.
  Proof.
    opector.
    - eapply (Split_bind RΠFG).
      intros ??? oRΠFG.
      eapply WAdrefold.
      eapply SProdPolyRed.
      erewrite ! wk_prod.
      now eapply RΠFG.
    - intros ??????.
      unshelve eapply (Split_wk_bind RΠFG); tea.
      intros ??? oRΠFG.
      eapply WAdrefold.
      erewrite ! subst_ren_wk_up, ! wk_comp_ren_on, ! wk_up_wk_comp.
      unshelve eapply PolyRedNow, irrLR, wkLR, Rab.
      1: shelve.
      2: tea.
      rewrite wk_comp_ren_on.
      eapply SProdPolyRed.
      rewrite ! wk_prod.
      now eapply RΠFG.
  Qed.

  Lemma PolyRedProd `(pGG' : PolyRed Γ l F F' G G') :
    [Γ ||-< l > tProd F G ≅ tProd F' G'].
  Proof.
    destruct pGG' as [RFF' eGG'] eqn: pGG'def.
    eapply (Split_bind_return RFF').
    intros Δ wfΔ ρ oRF.
    rewrite <-! wk_prod.
    unshelve eapply LambdaPiRed; tea.
    + now eapply RFF'.
    + now eapply wkPolyRed, pGG'.
  Qed.

  Section Early.

  Context `(pGG' : PolyRed Γ l F F' G G').
  Let wfΓ := wfc_PolyRed pGG'.

  Let RF := pGG'.(shpRed).

  Let RΠFG := PolyRedProd pGG'.

  Section Cong.

  Context `(ptt' : PolyRedTm pGG' t t').

  Lemma lamCongRed :
    [Γ ||-<l> tLambda F t ≅ tLambda F' t' : tProd F G | RΠFG ].
  Proof.
    eapply (Split_bind_return pGG'.(shpRed)).
    intros ??? oRFF' oRΠFG.
    rewrite <-! wk_lam.
    unshelve eapply SirrLREq, SlamCongRed, wkPolyRedTm, ptt'; tea.
    + now eapply pGG'.(shpRed).
    + now rewrite <- wk_prod.
  Qed.


  Let pGG'now `(Rab : [Γ ||-< l > a ≅ b : F | pGG'.(shpRed)]) :
      [Γ ||-< l > G[a..] ≅ G'[b..]] := PolyRedNow _ Rab.

  Let ptt'now `(Rab : [Γ ||-< l > a ≅ b : F | pGG'.(shpRed)]) :
      [Γ ||-< l > t[a..] ≅ t'[b..] : _ | pGG'now Rab] := PolyRedTmNow _ ptt' Rab.

  Let Rtt' : [Γ,,F ||-< l > t ≅ t' : G | PolyRedRed pGG' ] := PolyRedTmRed _ ptt'.

  Lemma betaRed `(Rab : [Γ ||-< l > a ≅ b : F | pGG'.(shpRed)]) :
    [Γ ||-< l > tApp (tLambda F t) a ≅ t[a..] : term_decl G[a..] | pGG'now Rab].
  Proof.
    eapply redSubstLeftTmEq.
    2: eapply redtm_beta; escape; tea.
    eapply lrefl, ptt'now.
  Qed.

  End Cong.


  Lemma etaeqRed `(ett' : PolyRedTm pGG' (eta_expand' Γ F t) (eta_expand' Γ F t'))
    (Rt : [Γ ||-< l > t : _ | RΠFG])
    (Rt' : [Γ ||-< l > t' : _ | RΠFG]) :
    [Γ ||-< l > t ≅ t' : _ | RΠFG].
  Proof.
    eapply (dSplit_bind Rt).
    intros ??? _ oRt.
    unshelve eapply (dSplit_wk_bind_return Rt'); tea.
    intros ??? _ oRt' oRΠ.
    unshelve eapply SirrLREq, SetaeqRed.
    - exact F⟨ρΞ ∘w ρ⟩.
    - exact F'⟨ρΞ ∘w ρ⟩.
    - exact G⟨wk_up F (ρΞ ∘w ρ)⟩.
    - exact G'⟨wk_up F' (ρΞ ∘w ρ)⟩.
    - eapply RedΠdom.
      erewrite ! wk_prod.
      now eapply RΠFG, oRΠ.
      Unshelve. tea.
    - now eapply wkPolyRed, pGG'.
    - now rewrite wk_prod.
    - replace (tApp t⟨_⟩⟨_⟩ _)
        with (eta_expand' Γ F t)⟨wk_up F (ρΞ ∘w ρ)⟩.
      replace (tApp t'⟨_⟩⟨_⟩ _)
        with (eta_expand' Γ F' t')⟨wk_up F' (ρΞ ∘w ρ)⟩.
      2-3: now rewrite <- wk_app, <- wk_up_wk1.
      now eapply wkPolyRedTm.
    - unshelve eapply SirrLREq, Rt, overtree_PSh; tea.
      now rewrite wk_prod.
    - unshelve eapply SirrLREq, Rt'; tea.
      now rewrite wk_prod.
  Qed.

  End Early.

  Context `{wfΓ:[|-Γ]} `(pGG' : PolyRed Γ l F F' G G').


  Lemma etaRed
    `(ptt' : PolyRedTm pGG' (eta_expand' Γ F t) (eta_expand' Γ F' t'))
    (Rt : [Γ ||-< l > t : _ | PolyRedProd pGG' ]) :
    [Γ ||-< l > tLambda F (eta_expand' Γ F t) ≅ t : _ | PolyRedProd pGG'].
  Proof.
    eapply etaeqRed, Rt.
    + constructor; intros ??????.
      rewrite eta_expand'_one_subst, <- wk_lam.
      etransitivity.
      unshelve eapply irrLR, betaRed, wkPolyRedTm, ptt'; tea.
      - now eapply irrLR.
      - eapply lrefl in ptt' as pt.
        eapply pt.
    + eapply lrefl, lamCongRed, ptt'.
  Qed.

  End Weak.

  Lemma lamRedEq `(RΠFG : [Γ ||-< l > tProd F G ≅ tProd F' G'])
    `(ptt' : PolyRedTm (ProdPolyRed RΠFG) t t') :
    [Γ ||-<l> tLambda F t ≅ tLambda F' t' : tProd F G | RΠFG ].
  Proof.  eapply irrLR, lamCongRed, ptt'. Qed.


  End LambdaRed.
