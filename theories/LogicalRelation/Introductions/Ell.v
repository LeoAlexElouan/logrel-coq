From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation Monad.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Poly Pi (* Application *) Nat Bool Tree (* Id *) SimpleArr Lambda.

Section Ell.
  Context `{GenericTypingProperties}.

  Lemma SNtoBRed {Γ : context} (wfΓ : [|-Γ]) {l} : [Γ ||-S< l > arr' Γ tNat tBool ].
  Proof.
    eapply SArrRedTy.
    + intros. eapply SnatRed; tea.
    + intros. eapply SboolRed; tea.
  Qed.
  Lemma NtoBRed {Γ : context} (wfΓ : [|-Γ]) {l} : [Γ ||-< l > arr' Γ tNat tBool ].
  Proof. now eapply WAd_return, SNtoBRed. Qed.

(*   Lemma SNtoNRed {Γ : context} (wfΓ : [|-Γ]) {l} : [Γ ||-S< l > arr' Γ tNat tNat ].
  Proof.
    eapply SArrRedTy.
    + intros. eapply SnatRed; tea.
    + intros. eapply SnatRed; tea.
  Qed.
  Lemma NtoNRed {Γ : context} (wfΓ : [|-Γ]) {l} : [Γ ||-< l > arr' Γ tNat tNat ].
  Proof. now eapply WAd_return, SNtoNRed. Qed. *)

  Lemma SEllRed {Γ l ℓ} : [|-Γ] -> [Γ ||-EllS< l > ℓ].
  Proof. now repeat constructor; eapply SNtoBRed. Qed.
  Lemma EllRed {Γ l ℓ} : [|-Γ] -> [Γ ||-Ell< l > ℓ].
  Proof. intros wfΓ. eapply Split_return; tea. intros. now eapply SEllRed. Qed.


  Lemma evalRelRedEqAux {ℓ : ell} {Γ l v} (wfΓ : [|-Γ]) : in_ctx Γ v ℓ -> (forall tL tR (Rt : [Γ ||-Nat tL ≅ tR :Nat]), forall k,
    [Γ ||-S< l > tApp (tEval ℓ (tRel v)) (nSucc k tL) ≅ tApp (tEval ℓ (tRel v)) (nSucc k tR) : _ | SboolRed (l:=l) wfΓ]) ×
    (forall tL tR (propt : NatPropEq Γ tL tR), forall k,
    [Γ ||-S< l > tApp (tEval ℓ (tRel v)) (nSucc k tL) ≅ tApp (tEval ℓ (tRel v)) (nSucc k tR) : _ | SboolRed (l:=l) wfΓ]).
  Proof.
    intros inv.
    apply NatRedEqInduction.
    + intros * [gL RL] [gR RR] nfeq nfprop ihnfprop ?.
      eapply SredSubstTmEq.
      { eapply (ihnfprop k). }
      1,2 : eapply redtm_eval; tea; now eapply ty_var.
    + intros k.
      destruct (decide_in ℓ k).
      - eapply SredSubstTmEq.
        2,3: eapply redtm_evalRel; tea.
        destruct b.
        * eapply StrueRed.
        * eapply SfalseRed.
      - assert [Γ |- tApp (tEval ℓ (tRel v)) (nSucc k tZero) : tBool] as ty_evalRel.
         { eapply (ty_app (B:=tBool)), ty_nSucc, ty_zero; tea; eapply ty_eval, ty_var; tea. }
        eapply SneNfTermEq.
        constructor; tea.
        change k with (newnat_nat _ (Build_newnat _ k n)).
        eapply convneu_evalrel, ty_var; tea.
    + intros * Rnn' ihRnn' k.
      rewrite 2 nSuccswap.
      eapply ihRnn' with (k:=S k).
    + intros * [] k.
      eapply SneNfTermEq.
      constructor; tea.
      1,2 : eapply (ty_app (B:=tBool)), ty_nSucc; tea;
        eapply ty_eval, ty_var; tea.
      eapply convneu_eval; tea.
      now eapply convtm_varEll.
  Qed.

  Lemma SevalRelRedEq {ℓ : ell} {Γ l v t t' k} (wfΓ :[|-Γ]):  in_ctx Γ v ℓ -> [Γ ||-S< l > t ≅ t' : tNat | SnatRed (l:=l) wfΓ ] ->
    [ Γ ||-S< l > tApp (tEval ℓ (tRel v)) (nSucc k t) ≅ tApp (tEval ℓ (tRel v)) (nSucc k t') : tBool |SboolRed (l:=l) wfΓ].
  Proof.
    cbn.
    intros inv Rtt'.
    eapply (fst (evalRelRedEqAux wfΓ inv)); tea.
    Unshelve. tea.
  Qed.


  Lemma SwkEll {Γ wfΓ Δ l t t'} {ℓ : ell} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) :
    [Γ ||-S< l > t ≅ t' : ℓ | SEllRed wfΓ (l:=l)] -> [Δ ||-S< l > t⟨ρ⟩ ≅ t'⟨ρ⟩ : ℓ | SEllRed wfΔ (l:=l)].
  Proof. now eapply SwkEllTm; tea. Qed.
  Lemma wkEll {Γ wfΓ Δ l t t'} {ℓ : ell} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) :
    [Γ ||-< l > t ≅ t' : ℓ | EllRed wfΓ (l:=l)] -> [Δ ||-< l > t⟨ρ⟩ ≅ t'⟨ρ⟩ : ℓ | EllRed wfΔ (l:=l)].
  Proof. now eapply wkEllTm; tea. Qed.

  Lemma WEll_return {Γ wfΓ l t t'} {ℓ : ell} :
    [Γ ||-S< l > t ≅ t' : ℓ | SEllRed wfΓ (l:=l)] -> [Γ ||-< l > t ≅ t' : ℓ | EllRed wfΓ (l:=l)].
  Proof.
    intros Rt.
    eapply Split_return; tea.
    intros ??? oRNtoB.
    unshelve eapply SirrEll, SwkEll; tea.
  Qed.

  Lemma isLREll_isWfEll {Γ l ℓ t} (Rℓ : [Γ ||-EllS< l > ℓ]):
    EllRedTmEq.isLREll Rℓ t -> isWfEll Γ ℓ t.
  Proof.
    intros isellt.
    assert (wfΓ :[|-Γ]) by (destruct Rℓ; escape; gtyping).
    destruct isellt as [t Rt Rtnb|]; constructor; tea.
    + escape; tea.
    + intros n b inℓ.
      eapply escapeTm.
      change [?Γ ||-Bool ?tL ≅ ?tR :Bool]
        with [Γ ||-S< l > tL ≅ tR :_ | SboolRed (l:=l) wfΓ] in *.
      now eapply Rtnb.
  Qed.


  Lemma SreflectEll {Γ l} {ℓ ℓ': ell} {v} (Rℓ : [Γ ||-EllS< l > ℓ ≅ ℓ']) :
    in_ctx Γ v ℓ -> [Γ ||-S< l > tRel v : ℓ | Rℓ ].
  Proof.
    assert (wfΓ : [|-Γ]) by (destruct Rℓ; escape; gtyping).
    intros inΓ.
    constructor.
    1,2: constructor; tea.
    1,2: eapply ty_var; tea.
    1: eapply convtm_varEll; tea.
    assert [ |- Γ ,, tNat] as wfΓN by (eapply wfc_cons; gtyping).
    assert [Γ,,tNat |- tBool] as gB by
      (eapply wft_term, ty_bool; tea).
    assert [Γ |-[ ta ] arr' Γ tNat tBool ≅ arr' Γ tNat tBool] as gNtoB by
      (eapply convty_term, convtm_prod, convtm_bool; tea; gtyping).
    eapply canonPi_inv.
    unshelve eapply Build_PiRedTmEq'.
    1,2: econstructor; cbn ; [eapply redtmwf_refl, ty_eval, ty_var; tea
      | eapply EvalLRFun; cbn; tea].
    - cbn. eapply convtm_eta, convtm_convneu, (convneu_eval (k:=0)),
        convneu_var; tea.
      2,4: eapply ty_eval, ty_var; tea.
      1:gtyping.
      1,2: constructor; tea.
      1: constructor.
      1: now rewrite wk1_ren;
        eapply convtm_varEll, in_there' with (A:=ℓ).
      1: now eapply ty_var, in_here.
    - cbn[PiRedTmEq.nf].
      intros *.
      unshelve eapply Wpack_return'.
      2: unshelve eapply SboolRed; tea.
      eapply (SevalRelRedEq (k:=0)), SirrLR, hab.
      eapply in_ctx_wk with (d:=ℓ); tea.
  Qed.
  Lemma Svar0Ell {Γ l} {ℓ ℓ': ell} (Rℓ : [Γ,,ℓ ||-EllS< l > ℓ ≅ ℓ']) : [Γ,,ℓ ||-S< l > tRel 0 : ℓ | Rℓ].
  Proof.
    eapply SreflectEll.
    constructor.
  Qed.
  Lemma reflectEll {Γ l} {ℓ ℓ': ell} {v} (Rℓ : [Γ ||-Ell< l > ℓ ≅ ℓ']) :
    in_ctx Γ v ℓ -> [Γ ||-< l > tRel v : ℓ | Rℓ ].
  Proof.
    assert (wfΓ : [|-Γ]) by (destruct Rℓ; escape; gtyping).
    intros inℓ.
    now unshelve now eapply irrEll, WEll_return, SreflectEll.
  Qed.
  Lemma var0Ell {Γ l} {ℓ ℓ': ell} (Rℓ : [Γ,,ℓ ||-Ell< l > ℓ ≅ ℓ']) : [Γ,,ℓ ||-< l > tRel 0 : ℓ | Rℓ].
  Proof.
    eapply reflectEll.
    constructor.
  Qed.

  Lemma SevalRedEq {Γ wfΓ l t t'} {ℓ : ell} :
    [ Γ ||-S< l > t ≅ t' : ℓ | SEllRed wfΓ (l:=l)] ->
    [ Γ ||-S< l > tEval ℓ t ≅ tEval ℓ t' : _ | SNtoBRed (l:=l) wfΓ].
  Proof.
    intros Rtt'. eapply SirrLR, Rtt'.
  Qed.

  Lemma evalRedEq {Γ wfΓ l t t'} {ℓ : ell} :
    [ Γ ||-< l > t ≅ t' : ℓ | EllRed wfΓ (l:=l)] ->
    [ Γ ||-< l > tEval ℓ t ≅ tEval ℓ t' : _ | NtoBRed (l:=l) wfΓ].
  Proof.
    intros Rtt'.
    eapply (dSplit_bind_return Rtt').
    intros ??? oEll oRtt' oRNtoB.
    rewrite <-! wk_eval.
    unshelve eapply SirrLR, SevalRedEq, SirrEll, Rtt'; tea.
  Qed.

  Lemma SappEvalBoxRedEq {ℓ : ell} {Γ l t k} {wfΓ : [|-Γ]} :
    [Γ ||-S< l > t : _ | SNtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-S< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    [Γ ||-< l> tApp (tEval ℓ (tBox ℓ t)) (nat_to_term k) ≅ tApp t (nat_to_term k) : _ | boolRed (l:=l) wfΓ].
  Proof.
    intros Rt Rtnb.
    eapply redSubstLeftTmEq, redtm_evalBox.
    + unshelve (eapply Ssimple_appcongTerm, Snat_to_termReq; tea); tea.
    + now escape.
    + intros n b inn.
      now eapply escapeTm.
  Qed.

  Lemma dSplit_bind_ell {Γ} (wfΓ : [|-Γ]) {A} {ℓ : ell} {P : nat -> bool -> Monad.dPSh Γ A}
    {hA : Split A} (hP : forall n b, in_ell ℓ n b -> dSplit (P n b) hA) :
    dSplit (fun Δ wfΔ ρ hA => forall n b, in_ell ℓ n b -> P n b Δ wfΔ ρ hA) hA.
  Proof.
    induction ℓ as [| ℓ n b ihℓ] using ell_rect .
    + eapply Split_return; tea.
      intros ?????? [].
    + assert (hP' : forall n b, in_ell ℓ n b -> dSplit (P n b) hA).
      { intros n' b' inℓ'.
        eapply hP. eapply in_cons_ell. now right. }
      specialize (ihℓ hP'); clear hP'.
      specialize (hP n b ltac:(eapply in_cons_ell; left; repeat constructor)).
      eapply (dSplit_bind hP).
      intros ??? ohA ohP.
      unshelve eapply (dSplit_wk_bind_return ihℓ); tea.
      intros ??? _ oihℓ ohA' n' b' [[-> ->]| [inℓ]]%in_cons_ell_relevant.
      - now eapply hP, overtree_PSh.
      - eapply ihℓ; tea.
  Qed.

  Lemma appEvalBoxRedEq {ℓ : ell} {Γ l t k} {wfΓ : [|-Γ]} :
    [Γ ||-< l > t : _ | NtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) ->
    [Γ ||-< l> tApp (tEval ℓ (tBox ℓ t)) (nat_to_term k) ≅ tApp t (nat_to_term k) : _ | boolRed (l:=l) wfΓ].
  Proof.
    intros Rt Rtnb.
    eapply dSplit_bind_ell in Rtnb; tea.
    eapply (dSplit_bind Rt).
    intros ??? oNtoB oRt.
    unshelve eapply Wpackrefold; tea.
    unshelve eapply (dSplit_wk_bind Rtnb); tea.
    intros ??? oB oRtnb.
    unshelve eapply Wpackrefold; tea.
    rewrite <-! wk_app, <-! wk_eval, <-! wk_box, ! wk_nat_to_term.
    unshelve eapply irrLR, SappEvalBoxRedEq.
    1,2: tea.
    + rewrite wk_comp_ren_on.
      unshelve eapply SirrLR, Rt; tea; now eapply overtree_PSh.
    + intros n b inn.
      erewrite <-2 wk_nat_to_term, <-2 wk_bool_to_term, 2 wk_app, 2 wk_comp_ren_on.
      now unshelve now eapply SirrLREq, Rtnb.
  Qed.

  Lemma evalBoxRedEqAux {ℓ : ell} {Γ l t t'} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t ≅ t' : _ | SNtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-S< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    (forall n b, in_ell ℓ n b -> [Γ ||-S< l > tApp t' (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    (forall tL tR (Rt : [Γ ||-Nat tL ≅ tR :Nat]), forall k,
    [Γ ||-< l > tApp (tEval ℓ (tBox ℓ t)) (nSucc k tL) ≅ tApp (tEval ℓ (tBox ℓ t')) (nSucc k tR) : _ | boolRed (l:=l) wfΓ]) ×
    (forall tL tR (propt : NatPropEq Γ tL tR), forall k,
    [Γ ||-< l > tApp (tEval ℓ (tBox ℓ t)) (nSucc k tL) ≅ tApp (tEval ℓ (tBox ℓ t')) (nSucc k tR) : _ | boolRed (l:=l) wfΓ]).
  Proof.
    intros Rt Rtnb Rt'nb.
    assert (Rappt : forall k,
      [Γ ||-< l > tApp t (nat_to_term k) ≅ tApp t' (nat_to_term k) : _ | boolRed (l:=l) wfΓ]).
    { intros k.
      unshelve (now eapply Ssimple_appcongTerm, Snat_to_termReq); tea. }
(*     assert (Rt'nb : forall n b, in_ell ℓ n b ->
      [_ ||-< l > tApp t' (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]).
    { intros n b inb.
      etransitivity; eauto; now symmetry. } *)
    apply NatRedEqInduction.
    + intros * [gL RL] [gR RR] nfeq nfprop ihnfprop ?.
      eapply redSubstTmEq.
      { eapply (ihnfprop k). }
      1,2: eapply redtm_eval; tea; eapply ty_box; escape; tea.
      1,2: intros n b inb; eapply escapeTm; eauto.
    + intros k.
      etransitivity; [etransitivity|symmetry].
      1,3: eapply SappEvalBoxRedEq; tea.
      - now eapply lrefl.
      - now eapply urefl.
      - eapply Rappt.
    + intros * Rnn' ihRnn' k.
      rewrite 2 nSuccswap.
      eapply ihRnn' with (k:=S k).
    + intros * [] k.
      eapply neNfTermEq.
      constructor; tea.
      1,2 : eapply (ty_app (B:=tBool)), ty_nSucc; tea;
        eapply ty_eval, ty_box; escape; tea.
      1,2: intros n b inb; eapply escapeTm; eauto.
      eapply convneu_eval; tea.
      eapply convtm_box; escape; tea.
      intros n b inb; eapply escapeTm; eauto.
  Qed.

  Lemma SevalBoxRedEq  {ℓ : ell} {Γ l u u' t t' k} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t ≅ t' : _ | SNtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    (forall n b, in_ell ℓ n b -> [Γ ||-< l > tApp t' (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    [Γ ||-S< l > u ≅ u' : _ | SnatRed (l:=l) wfΓ] ->
    [ Γ ||-< l > tApp (tEval ℓ (tBox ℓ t)) (nSucc k u) ≅ tApp (tEval ℓ (tBox ℓ t')) (nSucc k u') : tBool |boolRed (l:=l) wfΓ].
  Proof.
    intros Rtt' Rtnb Rt'nb Ruu'.
    eapply (fst (evalBoxRedEqAux wfΓ Rtt' Rtnb Rt'nb)); tea.
  Qed.

  Lemma SevalBoxRed {ℓ : ell} {Γ l t t'} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t ≅ t' : _ | SNtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-S< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    (forall n b, in_ell ℓ n b -> [Γ ||-S< l > tApp t' (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    [ Γ ||-S< l > tEval ℓ (tBox ℓ t) ≅ tEval ℓ (tBox ℓ t') : _ |SNtoBRed (l:=l) wfΓ].
  Proof.
    intros Rtt' Rtnb Rt'nb. escape.
    assert (gtnb : forall n b, in_ell ℓ n b -> [Γ |- tApp t (nat_to_term n) ≅ bool_to_term b : tBool])
     by (intros n b inb; now eapply escapeTm).
    assert (gt'nb : forall n b, in_ell ℓ n b -> [Γ |- tApp t' (nat_to_term n) ≅ bool_to_term b : tBool])
     by (intros n b inb; now eapply escapeTm).
    unshelve eapply canonPi_inv, Build_PiRedTmEq'.
    1,2: econstructor; [eapply redtmwf_refl, ty_eval, ty_box; tea|
      constructor; cbn; unshelve eapply escapeTy, SNtoBRed; tea].
    1,2: cbn [PiRedTmEq.nf].
    + eapply convtm_evalCong, convtm_box; tea.
    + intros ??? n n' Rn.
      rewrite <-! wk_eval, <-! wk_box.
      unshelve eapply irrLR, (SevalBoxRedEq (k:=0)); tea.
      - now unshelve eapply SirrLREq, SwkLR, Rtt'.
      - clear n n' Rn.
        intros n b inn.
        erewrite <- wk_nat_to_term, <- wk_bool_to_term, wk_app.
        now unshelve eapply SirrLREq, SwkLR, Rtnb.
      - clear n n' Rn.
        intros n b inn.
        erewrite <- wk_nat_to_term, <- wk_bool_to_term, wk_app.
        now unshelve eapply SirrLREq, SwkLR, Rt'nb.
      - eapply SirrLR, Rn.
  Qed.

  Lemma ellConv {ℓ : ell}  {Γ l t t'} (wfΓ : [|-Γ]) :
    [Γ ||-< l > t ≅ t' : _ | NtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) ->
    forall n b, in_ell ℓ n b -> [Γ ||-< l > tApp t' (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ].
  Proof.
    intros Rt Rtnb n b inn.
    etransitivity; [symmetry|eapply Rtnb]; tea.
    eapply simple_appcongTerm; tea.
    unshelve eapply nat_to_termReq; tea.
  Qed.

  Lemma evalBoxRed {ℓ : ell} {Γ l t t'} (wfΓ : [|-Γ]) :
    [Γ ||-< l > t ≅ t' : _ | NtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-S< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) ->
    [ Γ ||-< l > tEval ℓ (tBox ℓ t) ≅ tEval ℓ (tBox ℓ t') : _ |NtoBRed (l:=l) wfΓ].
  Proof.
    intros Rt Rtnb.
    assert (Rt'nb : forall n b, in_ell ℓ n b ->
      [ _ ||-< l > tApp t' (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) by
      now intros n b inn; eapply ellConv in Rtnb.
    eapply dSplit_bind_ell in Rtnb; tea.
    eapply dSplit_bind_ell in Rt'nb; tea.
    eapply (dSplit_bind Rt).
    intros ??? oNtoB oRtt'.
    unshelve eapply (dSplit_wk_bind Rtnb); tea.
    intros ??? oB oRtnb.
    set (ρΞΓ := wk_well_wk_compose ρΞ ρ : Ξ ≤ Γ).
    unshelve eapply (dSplit_wk_bind_return Rt'nb); tea.
    intros Ω wfΩ ρΩ oB' oRtnb' oNtoB'.
    rewrite <-! wk_eval, <-! wk_box.
    unshelve eapply SirrLR, SevalBoxRed; tea.
    + unshelve eapply SirrLR, Rt; tea.
      now eapply overtree_PSh.
    + intros n b inn. erewrite <- wk_nat_to_term, <- wk_bool_to_term, wk_app.
      unshelve eapply SirrLR, Rtnb; tea; rewrite wk_comp_assoc;
        now eapply overtree_PSh.
    + intros n b inn. erewrite <- wk_nat_to_term, <- wk_bool_to_term, wk_app.
      unshelve eapply SirrLR, Rt'nb; rewrite ? wk_comp_assoc; tea.
  Qed.

  Lemma evalBoxRedEq {ℓ : ell} {Γ l u u' t t' k} (wfΓ : [|-Γ]) :
    [Γ ||-< l > t ≅ t' : _ | NtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) ->
    [Γ ||-< l > u ≅ u' : _ | natRed (l:=l) wfΓ] ->
    [ Γ ||-< l > tApp (tEval ℓ (tBox ℓ t)) (nSucc k u) ≅ tApp (tEval ℓ (tBox ℓ t')) (nSucc k u') : tBool |boolRed (l:=l) wfΓ].
  Proof.
    intros Rtt' Rtnb Ruu'.
    eapply simple_appcongTerm.
    + now eapply evalBoxRed.
    + now eapply nSuccRed.
  Qed.

  Lemma SboxRed {Γ l t t'} {ℓ : ell} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t ≅ t' : _ | SNtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b ->
      [Γ ||-S< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ ]) ->
    (forall n b, in_ell ℓ n b ->
      [Γ ||-S< l > tApp t' (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    [Γ ||-S< l > tBox ℓ t ≅ tBox ℓ t' : ℓ | SEllRed (l:=l) wfΓ].
  Proof.
    intros Rtt' Btnb Bt'nb.
    escape.
    assert (gtnb : forall n b, in_ell ℓ n b -> [Γ |- tApp t (nat_to_term n) ≅ bool_to_term b : tBool])
     by (intros n b inb; specialize (Btnb _ _ inb); now escape).
    assert (gt'nb : forall n b, in_ell ℓ n b -> [Γ |- tApp t' (nat_to_term n) ≅ bool_to_term b : tBool])
     by (intros n b inb; specialize (Bt'nb _ _ inb); now escape).
    cbn in Btnb, Bt'nb.
    constructor.
    1,2: constructor; tea.
    1: eapply lrefl, SirrLR; tea.
    1: eapply urefl, SirrLR; tea.
    1,2: eapply ty_box; tea.
    1: eapply convtm_box; tea.
    now eapply SirrLR, SevalBoxRed.
  Qed.

  Lemma boxRed {Γ l t t'} {ℓ : ell} (wfΓ : [|-Γ]) :
    [Γ ||-< l > t ≅ t' : _ | NtoBRed (l:=l) wfΓ] ->
    (forall n b, in_ell ℓ n b ->
      [Γ ||-< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) ->
    [Γ ||-< l > tBox ℓ t ≅ tBox ℓ t' : ℓ | EllRed (l:=l) wfΓ].
  Proof.
    intros Rtt' Rtnb.
    assert (Rt'nb : forall n b, in_ell ℓ n b ->
      [Γ ||-< l > tApp t' (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) by
      now intros n b inn; eapply ellConv in Rtnb.
    eapply dSplit_bind_ell in Rtnb; tea.
    eapply dSplit_bind_ell in Rt'nb; tea.
    eapply (dSplit_bind Rtt').
    intros Δ wfΔ ρ oNtoB oRtt'.
    unshelve eapply (dSplit_wk_bind Rtnb); tea.
    intros Ξ wfΞ ρΞ _ oRtnb.
    unshelve eapply (dSplit_wk_bind_return Rt'nb); tea.
    { eapply wk_well_wk_compose; tea. }
    intros Ω wfΩ ρΩ obool oRt'nb oEll.
    rewrite <-! wk_box.
    unshelve eapply SirrEll, SboxRed; tea.
    - now unshelve eapply SirrLR, Rtt'; tea; eapply overtree_PSh.
    - intros n b inℓ.
      rewrite <- (wk_nat_to_term ((ρΩ ∘w ρΞ) ∘w ρ)),
        <- (wk_bool_to_term ((ρΩ ∘w ρΞ) ∘w ρ)).
      unshelve eapply SirrLR, Rtnb; tea.
      all: rewrite wk_comp_assoc; tea.
      now eapply overtree_PSh.
    - intros n b inℓ.
      rewrite <- (wk_nat_to_term ((ρΩ ∘w ρΞ) ∘w ρ)),
        <- (wk_bool_to_term ((ρΩ ∘w ρΞ) ∘w ρ)).
      unshelve eapply SirrLR, Rt'nb; tea.
      all: now rewrite wk_comp_assoc.
  Qed.



  Lemma Sevalnat_to_termRed {Γ l n k b} {ℓ : ell} (wfΓ : [|-Γ]) : in_ell ℓ k b ->
    [Γ ||-S< l > n : ℓ | SEllRed (l:=l) wfΓ] ->
    [Γ ||-S< l > tApp (tEval ℓ n) (nat_to_term k) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ].
  Proof.
    intros inb Rnn'.
    destruct Rnn' as [[t Rt Rtb|] elln' gn gn' geqnn' Reval].
    - eapply SredSubstLeftTmEq.
      1: now eapply Rtb.
      eapply redtm_evalBox.
      1: now escape.
      clear k b inb.
      intros k b inb.
      now unshelve eapply (escapeTm (SboolRed wfΓ)), Rtb.
    - eapply SredSubstLeftTmEq, redtm_evalRel; tea.
      eapply Sbool_to_termRed.
  Qed.
  Lemma evalnat_to_termRed {Γ l n k b} {ℓ : ell} (wfΓ : [|-Γ]) : in_ell ℓ k b -> [Γ ||-< l > n : ℓ | EllRed (l:=l) wfΓ] ->
    [Γ ||-< l > tApp (tEval ℓ n) (nat_to_term k) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ].
  Proof.
    intros inℓ Rnn'.
    eapply (dSplit_bind_return Rnn').
    intros * oNtoR oRnn' oB.
    rewrite <- wk_app, <- wk_eval, wk_nat_to_term, wk_bool_to_term.
    now unshelve eapply SirrLR, Sevalnat_to_termRed, SirrEll, Rnn'.
  Qed.


  Lemma SboxEvalRedEq {Γ l} {ℓ : ell} {t t'} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t ≅ t' : ℓ | SEllRed (l:=l) wfΓ] ->
    [Γ ||-S< l > tBox ℓ (tEval ℓ t) ≅ tBox ℓ (tEval ℓ t') : ℓ | SEllRed wfΓ (l:=l)].
  Proof.
    intros Rt.
    unshelve eapply SboxRed; tea.
    { eapply SevalRedEq, Rt. }
    1,2: intros; eapply Sevalnat_to_termRed; tea.
    + eapply lrefl; tea.
    + eapply urefl; tea.
  Qed.

  Lemma boxEvalRedEq {Γ l} {ℓ ℓ': ell} {t t'} (wfΓ : [|-Γ]) :
    ℓ' ≤ε ℓ ->
    [Γ ||-< l > t ≅ t' : ℓ' | EllRed (l:=l) wfΓ] ->
    [Γ ||-< l > tBox ℓ (tEval ℓ' t) ≅ tBox ℓ (tEval ℓ' t') : ℓ | EllRed wfΓ (l:=l)].
  Proof.
    intros ρε Rt.
    unshelve eapply boxRed; tea.
    { eapply evalRedEq, Rt. }
    intros; eapply evalnat_to_termRed, lrefl; tea.
    now eapply ρε.
  Qed.

  Lemma SetaEllRedEqAux {Γ l} {ℓ : ell} {t} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t  : ℓ | SEllRed wfΓ (l:=l)] ->
    (forall tL tR (Rt : [Γ ||-Nat tL ≅ tR :Nat]), forall k,
    [Γ ||-< l > tApp (tEval ℓ (tBox ℓ (tEval ℓ t))) (nSucc k tL) ≅ tApp (tEval ℓ t) (nSucc k tR) : _ | boolRed (l:=l) wfΓ]) ×
    (forall tL tR (propt : NatPropEq Γ tL tR), forall k,
    [Γ ||-< l > tApp (tEval ℓ (tBox ℓ (tEval ℓ t))) (nSucc k tL) ≅ tApp (tEval ℓ t) (nSucc k tR) : _ | boolRed (l:=l) wfΓ]).
  Proof.
    intros Rt.
    eapply NatRedEqInduction.
    + intros tL tR ?? [gL redL] [gR redR] gnf prop ihprop k.
      eapply redSubstTmEq.
      { eapply (ihprop k). }
      1,2: eapply redtm_eval; escape; tea.
      eapply ty_box.
      1: now eapply ty_eval.
      intros n b inn.
      now eapply escapeTm, Sevalnat_to_termRed. Unshelve.
    + intros k.
      eapply SappEvalBoxRedEq.
      - now eapply SevalRedEq.
      - intros n b inn.
        now eapply Sevalnat_to_termRed.
    + intros n n' Nn ihNn k.
      rewrite 2 nSuccswap.
      eapply ihNn with (k:= S k). Unshelve.
    + intros ?? [] k.
      eapply Wpack_return, SneNfTermEq.
      escape.
      constructor.
      - eapply (ty_app (B:=tBool)), ty_nSucc; tea.
        eapply ty_eval, ty_box.
        { now eapply ty_eval. }
        intros n b inn.
        now eapply escapeTm, Sevalnat_to_termRed.
      - eapply (ty_app (B:=tBool)), ty_nSucc; tea.
        now eapply ty_eval.
      - eapply convneu_eval; tea.
        now eapply convtm_etaexp_ell.
  Qed.

  Lemma SetaEllRedEq {Γ l} {ℓ : ell} {t k tL tR} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t  : ℓ | SEllRed wfΓ (l:=l)] ->
    [Γ ||-S< l > tL ≅ tR : _ | SnatRed  (l:=l) wfΓ] ->
    [Γ ||-< l > tApp (tEval ℓ (tBox ℓ (tEval ℓ t))) (nSucc k tL) ≅ tApp (tEval ℓ t) (nSucc k tR) : _ | boolRed (l:=l) wfΓ].
  Proof.
    intros Rt RLR.
    now unshelve eapply (fst (SetaEllRedEqAux _ _)).
  Qed.

  Lemma SetaEllRed {Γ l} {ℓ : ell} {t} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t : ℓ | SEllRed wfΓ (l:=l)] ->
    [Γ ||-S< l > tBox ℓ (tEval ℓ t) ≅ t : ℓ | SEllRed wfΓ (l:=l)].
  Proof.
    intros Rt.
    destruct Rt eqn:eRt.
    constructor; tea.
    + constructor; tea.
      intros n b inℓ; unshelve eapply Sevalnat_to_termRed, lrefl, SirrEll; tea.
    + eapply escapeEll.
      eapply SboxEvalRedEq; tea.
    + escape.
      eapply convtm_eta_ell; tea.
      - eapply escapeEll.
        eapply SboxEvalRedEq; tea.
      - constructor; tea.
        intros n b inℓ.
        eapply escapeTm, Sevalnat_to_termRed; tea.
      - now eapply isLREll_isWfEll.
      - now eapply convtm_evalCong, convtm_etaexp_ell. Unshelve.
    + unshelve eapply canonPi_inv, Build_PiRedTmEq'.
      1,2 : econstructor; [eapply redtmwf_refl, ty_eval; tea|].
      - now eapply escapeEll, SboxEvalRedEq.
      - constructor. now unshelve eapply escapeTy, SNtoBRed.
      - constructor. now unshelve eapply escapeTy, SNtoBRed.
      - cbn[PiRedTmEq.nf].
        now eapply convtm_evalCong, convtm_etaexp_ell.
      - intros ????? Rab. cbn[PiRedTmEq.nf].
        rewrite <- wk_eval, <- wk_box, <-! wk_eval.
        unshelve eapply irrLR, (SetaEllRedEq (k:=0)), SirrLR, Rab; tea.
        now eapply SwkEll.
  Qed.
  Lemma etaEllRed {Γ l} {ℓ : ell} {t} (wfΓ : [|-Γ]) :
    [Γ ||-< l > t : ℓ | EllRed wfΓ (l:=l)] ->
    [Γ ||-< l > tBox ℓ (tEval ℓ t) ≅ t : ℓ | EllRed wfΓ (l:=l)].
  Proof.
    intros Rt.
    eapply (dSplit_bind_return Rt).
    intros * _ oRt oNtoB.
    rewrite <- wk_box, <- wk_eval.
    now unshelve eapply SirrEll, SetaEllRed, SirrEll, Rt.
  Qed.

  Lemma castEllRedEqAux {Γ l} {ℓ ℓ': ell} {t} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t : _ | SNtoBRed wfΓ (l:=l)] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-S< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    (forall n b, in_ell ℓ' n b -> [Γ ||-S< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    (forall tL tR, [Γ ||-S< l > tL ≅ tR : _ | SnatRed wfΓ (l:=l)] -> forall k,
    [Γ ||-< l > tApp (tEval ℓ (tBox ℓ t)) (nSucc k tL) ≅
      tApp (tEval ℓ' (tBox ℓ' t)) (nSucc k tR) : _ | boolRed wfΓ (l:=l)]) ×
    (forall tL tR, NatPropEq Γ tL tR -> forall k,
    [Γ ||-< l > tApp (tEval ℓ (tBox ℓ t)) (nSucc k tL) ≅
      tApp (tEval ℓ' (tBox ℓ' t)) (nSucc k tR) : _ | boolRed wfΓ (l:=l)]).
  Proof.
    intros Rt Rtnb Rtnb'.
    eapply NatRedEqInduction.
    + intros tL tR ?? [gL redL] [gR redR] gnf prop ihprop k.
      eapply redSubstTmEq.
      { eapply ihprop. }
      1,2: eapply redtm_eval; tea.
      1,2: eapply escapeEll, SboxRed; tea.
    + intros k.
      etransitivity; [etransitivity| symmetry].
      1,3: eapply SappEvalBoxRedEq; tea.
      eapply Ssimple_appcongTerm; tea.
      unshelve eapply Snat_to_termReq; tea.
    + intros tL tR NtLtR ihNtLtR k.
      rewrite 2 nSuccswap.
      eapply (ihNtLtR (S k)).
    + intros ?? [] k.
      eapply Wpack_return, SneNfTermEq.
      escape.
      constructor.
      - eapply (ty_app (B:=tBool)), ty_nSucc; tea.
        eapply ty_eval, ty_box; tea.
        intros n b inn.
        now eapply escapeTm.
      - eapply (ty_app (B:=tBool)), ty_nSucc; tea.
        eapply ty_eval, ty_box; tea.
        intros n b inn.
        now eapply escapeTm.
      - eapply convneu_cast; tea.
        1,2: intros n b inn; now eapply escapeTm.
  Qed.

  Lemma ScastEllRedEq {Γ l} {ℓ ℓ': ell} {t k tL tR} (wfΓ : [|-Γ]) :
    [Γ ||-S< l > t : _ | SNtoBRed wfΓ (l:=l)] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-S< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    (forall n b, in_ell ℓ' n b -> [Γ ||-S< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    [Γ ||-S< l > tL ≅ tR : _ | SnatRed wfΓ (l:=l)] ->
    [Γ ||-< l > tApp (tEval ℓ (tBox ℓ t)) (nSucc k tL) ≅ tApp (tEval ℓ' (tBox ℓ' t)) (nSucc k tR) : _ | boolRed wfΓ (l:=l)].
  Proof.
    intros Rt Rtnb Rtnb' RtLtR.
    now unshelve eapply (fst (castEllRedEqAux _ _ _ _)).
  Qed.

  Lemma ScastEllRed {Γ l} {ℓ ℓ': ell} {t} (wfΓ : [|-Γ]) :
    [Γ ||-< l > t : _ | SNtoBRed wfΓ (l:=l)] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    (forall n b, in_ell ℓ' n b -> [Γ ||-< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | SboolRed (l:=l) wfΓ]) ->
    [Γ ||-< l > tEval ℓ (tBox ℓ t) ≅ tEval ℓ' (tBox ℓ' t) : _ | SNtoBRed wfΓ (l:=l)].
  Proof.
    intros Rt Rtnb Rtnb'.
    unshelve eapply canonPi_inv, Build_PiRedTmEq'.
    1,2 : econstructor; [unshelve eapply redtmwf_refl, escapeTm, SevalBoxRed; tea
      | constructor; unshelve now eapply escapeTy, SNtoBRed]; tea.
    1,2 : cbn[PiRedTmEq.nf].
    + eapply convtm_castEll; escape ; tea.
      1,2: intros n b inn; now eapply escapeTm.
    + intros ??? u u' Ru.
      rewrite <-! wk_eval, <-! wk_box.
      unshelve eapply irrLR, (ScastEllRedEq (k:=0)), SirrLR, Ru; tea.
      - now unshelve eapply SirrLREq, SwkLR, Rt.
      - intros n b inn.
        erewrite <- wk_nat_to_term, <- wk_bool_to_term, wk_app.
        now unshelve eapply SirrLREq, SwkLR, Rtnb.
      - intros n b inn.
        erewrite <- wk_nat_to_term, <- wk_bool_to_term, wk_app.
        now unshelve eapply SirrLREq, SwkLR, Rtnb'.
  Qed.

  Lemma castEllRed {Γ l} {ℓ ℓ': ell} {t} (wfΓ : [|-Γ]) :
    [Γ ||-< l > t : _ | NtoBRed wfΓ (l:=l)] ->
    (forall n b, in_ell ℓ n b -> [Γ ||-< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) ->
    (forall n b, in_ell ℓ' n b -> [Γ ||-< l > tApp t (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) ->
    [Γ ||-< l > tEval ℓ (tBox ℓ t) ≅ tEval ℓ' (tBox ℓ' t) : _ | NtoBRed wfΓ (l:=l)].
  Proof.
    intros Rt Rtnb Rtnb'.
    eapply dSplit_bind_ell in Rtnb, Rtnb'; tea.
    eapply (dSplit_bind Rt).
    intros ??? oNtoB oRt.
    unshelve eapply (dSplit_wk_bind Rtnb); tea.
    intros Ξ wfΞ ρΞ oB oRtnb.
    set (ρΞΓ := wk_well_wk_compose ρΞ ρ : Ξ ≤ Γ).
    unshelve eapply (dSplit_wk_bind_return Rtnb'); tea.
    intros Ω wfΩ ρΩ oB' oRtnb' oNtoB'.
    rewrite <-! wk_eval, <-! wk_box.
    unshelve eapply SirrLR, ScastEllRed; tea.
    + unshelve eapply SirrLR, Rt; tea.
      now eapply overtree_PSh.
    + intros n b inn. erewrite <- wk_nat_to_term, <- wk_bool_to_term, wk_app.
      unshelve eapply SirrLR, Rtnb; tea; rewrite wk_comp_assoc;
        now eapply overtree_PSh.
    + intros n b inn. erewrite <- wk_nat_to_term, <- wk_bool_to_term, wk_app.
      unshelve eapply SirrLR, Rtnb'; rewrite ? wk_comp_assoc; tea.
  Qed.

  Lemma castEtaEllRed {Γ l} {ℓ ℓ': ell} {t} (wfΓ : [|-Γ]) :
    [Γ ||-< l > t : ℓ | EllRed wfΓ (l:=l)] ->
    (forall n b, in_ell ℓ' n b -> [Γ ||-< l > tApp (tEval ℓ t) (nat_to_term n) ≅ bool_to_term b : _ | boolRed (l:=l) wfΓ]) ->
    ℓ' ≤ε ℓ ->
    [Γ ||-< l > tBox ℓ (tEval ℓ' (tBox ℓ' (tEval ℓ t))) ≅ t : ℓ | EllRed (l:=l) wfΓ].
  Proof.
    intros Rt Rtnb ρε.
    etransitivity; [|etransitivity].
    + eapply boxRed; tea.
      * eapply (castEllRed (ℓ':=ℓ)); tea.
        - eapply evalRedEq, Rt; tea.
        - intros n b inn.
          eapply evalnat_to_termRed; tea.
      * intros n b inn.
        eapply evalnat_to_termRed, boxRed; tea.
        - now eapply ρε.
        - now eapply evalRedEq.
    + eapply etaEllRed, boxRed; tea.
      * eapply evalRedEq, Rt.
      * intros n b inn; eapply evalnat_to_termRed, lrefl; tea.
    + eapply etaEllRed; tea.
  Qed.

Lemma Fwk_F1 ℓ k b : cons_ell ℓ k b ≤ε ℓ.
Proof. eapply Fwk_Fstep, Fwk_id. Qed.

Generalizable All Variables.
  Section Ext.
  Context (Γ : context) (l : TypeLevel) (ℓ : ell).
(*   Context `(Rℓ : [Γ ||-Ell< l > ℓ ≅ ℓ']). *)

  Definition LREllExt G G' :=
    forall Δ `(wfΔ : [|-Δ]) (ρ : Δ ≤ Γ)
      `(Rab : [Δ ||-< l > a ≅ b : ℓ | EllRed (l:=l) wfΔ]),
      [Δ ||-< l > G⟨wk_up ℓ ρ⟩[a..] ≅ G'⟨wk_up ℓ ρ⟩[b..]].

  #[global]Instance perExt : PER LREllExt.
  Proof.
    constructor.
    + intros G G' eGG' ??????.
      symmetry; unshelve eapply eGG'; tea.
      symmetry; eapply Rab.
    + intros G G' G'' eGG' eG'G'' ??????.
      etransitivity; [unshelve eapply eGG' | unshelve eapply eG'G'']; tea.
      eapply urefl, Rab.
  Qed.

  Context (wfΓ : [|-Γ]).

  Let wfΓF : [|- Γ,, ℓ ].
  Proof. now eapply wfc_consell; escape. Qed.

  Lemma LREllExtRed `(eGG' : LREllExt G G') :
    [Γ,, ℓ ||-< l > G ≅ G'].
  Proof.
    rewrite <- (@wk1_eta Γ ℓ G), <- (@wk1_eta Γ ℓ G').
    unshelve eapply eGG'; tea.
    now eapply var0Ell.
  Qed.

  Lemma LREllExtnow `(eGG' : LREllExt G G') `(Rab : [Γ ||-< l > a ≅ b : ℓ | EllRed (l:=l) wfΓ]) :
    [Γ ||-< l > G[a..] ≅ G'[b..]].
  Proof.
    replace G with G⟨wk_up ℓ (@wk_id Γ)⟩.
    replace G' with G'⟨wk_up ℓ (@wk_id Γ)⟩.
    2,3 : now rewrite wk_up_wk_id, wk_id_ren_on.
    unshelve eapply eGG'; tea.
  Qed.



  Definition LREllExtTm `(eGG' : LREllExt G G') t t' := forall Δ `(wfΔ : [|-Δ]) (ρ : Δ ≤ Γ)
      `(Rab : [Δ ||-< l > a ≅ b : ℓ | EllRed (l:=l) wfΔ]),
      [Δ ||-< l > t⟨wk_up ℓ ρ⟩[a..] ≅ t'⟨wk_up ℓ ρ⟩[b..] : _ | eGG' _ _ ρ _ _ Rab].

  #[global]Instance perEllExtTm `(eGG' : LREllExt G G') : PER (LREllExtTm eGG').
  Proof.
    constructor.
    + intros t t' ett' ??????.
      symmetry.
      unshelve eapply irrLRConv, ett'; tea.
      { now symmetry. }
      set (eG := lrefl eGG').
      eapply eG, PER_Symmetric, Rab.
    + intros t t' t'' ett' et't'' ??????.
      etransitivity.
      - eapply ett'.
      - unshelve eapply irrLRConv, et't''; tea.
        { now eapply urefl. }
        set (eG := lrefl eGG').
        eapply eG, PER_Symmetric, Rab.
  Qed.

  Lemma LREllExtTmRed `(eGG' : LREllExt G G') `(ett' : LREllExtTm eGG' t t') :
    [Γ,, ℓ ||-< l > t ≅ t' : G | LREllExtRed eGG' ].
  Proof.
    rewrite <- (@wk1_eta Γ ℓ t), <- (@wk1_eta Γ ℓ t').
    unshelve eapply irrLREq, ett'; tea.
    + now eapply var0Ell.
    + now rewrite wk1_eta.
  Qed.

  Lemma LREllExtTmnow `(eGG' : LREllExt G G') `(ett' : LREllExtTm eGG' t t')
      `(Rab : [Γ ||-< l > a ≅ b : ℓ | EllRed (l:=l) wfΓ]) :
    [Γ ||-< l > t[a..] ≅ t'[b..] : term_decl G[a..] | LREllExtnow eGG' Rab].
  Proof.
    replace t with t⟨wk_up ℓ (@wk_id Γ)⟩.
    replace t' with t'⟨wk_up ℓ (@wk_id Γ)⟩.
    2,3 : now rewrite wk_up_wk_id, wk_id_ren_on.
    unshelve eapply irrLREq, ett'; tea.
    now rewrite wk_up_wk_id, wk_id_ren_on.
  Qed.


  End Ext.

Arguments LREllExtTm {_ _ _ _ _}.

  Lemma wkLREllExt {l} `(ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) `(eGG' : LREllExt Γ l ℓ G G') :
    LREllExt Δ l ℓ G⟨wk_up ℓ ρ⟩ G'⟨wk_up ℓ ρ⟩.
  Proof.
    intros Ξ wfΞ ρΞ ???.
    rewrite ! wk_comp_ren_on, (wk_up_wk_comp (A:=ℓ) ρ),
      (wk_up_wk_comp (A:=ℓ) ρ).
    eapply eGG', Rab.
  Qed.

  Lemma irrLREllExtTm {Γ l ℓ} `(eGG' : LREllExt Γ l ℓ G G')
    (eGG'' : LREllExt Γ l ℓ  G G') `(ett' : LREllExtTm eGG' t t'):
      LREllExtTm eGG'' t t'.
  Proof.
    intros ??????.
    unshelve eapply irrLR, ett'; tea.
  Qed.

  Lemma irrLREllExtEqTm {Γ l ℓ} `(eGG' : LREllExt Γ l ℓ G G')
    `(eFF' : LREllExt Γ l ℓ F F') (e : F = G) `(ett' : LREllExtTm eGG' t t') :
      LREllExtTm eFF' t t'.
  Proof.
    destruct e.
    intros ??????.
    now unshelve eapply irrLREq, ett'.
  Qed.

  Lemma wkLREllExtTm {l} `(ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) `(eGG' : LREllExt Γ l ℓ G G')
    `(ett' : LREllExtTm eGG' t t') :
    LREllExtTm (wkLREllExt ρ wfΔ eGG') t⟨wk_up ℓ ρ⟩ t'⟨wk_up ℓ ρ⟩.
  Proof.
    intros Ξ wfΞ ρΞ ???.
    eapply irrLREq.
    shelve.
    rewrite ! wk_comp_ren_on, (wk_up_wk_comp (A:=ℓ) ρ),
      (wk_up_wk_comp (A:=ℓ) ρ).
    unshelve eapply ett'; tea.
    Unshelve.
    now rewrite wk_comp_ren_on, <- wk_up_wk_comp.
  Qed.


  Definition cowk Γ (ℓ ℓ' : ell) P :=
    P⟨wk_up ℓ (@wk1 Γ ℓ')⟩[(tBox ℓ (tEval ℓ' (tRel 0)))..].

  Lemma cowk_up `(ρ : Δ ≤ Γ) {ℓ ℓ' : ell} {P} : (cowk Γ ℓ ℓ' P)⟨wk_up ℓ' ρ⟩ = cowk Δ ℓ ℓ' P⟨wk_up ℓ ρ⟩.
  Proof.
    unfold cowk.
    now erewrite subst_ren_wk_up, <-! up_wk_up_wk1.
  Qed.

  Lemma cowk_spec {Γ} {ℓ ℓ' : ell} {P a} : (cowk Γ ℓ ℓ' P)[a..] =
      P[(tBox ℓ (tEval ℓ' a))..].
  Proof.
    unfold cowk.
    now rewrite to_subst_sound,
      ! subst_ren_subst_up, ! wk_subst_comp_on with (ρ:= wk_up _ (wk1 _)),
      ! wk_up_subst, wk1_tail, tail_scons, up_subst_id, <- subst_id_on.
  Qed.

  Lemma cowk_ext `{ρ : Δ ≤ Γ} {ℓ ℓ' : ell} {P a} : (cowk Γ ℓ ℓ' P)⟨wk_up ℓ' ρ⟩[a..] =
      P⟨wk_up ℓ ρ⟩[(tBox ℓ (tEval ℓ' a))..].
  Proof.
    now rewrite cowk_up, cowk_spec.
  Qed.

  Lemma LREllExtcowk {Γ l} {ℓ ℓ' : ell} (ρε : ℓ' ≤ε ℓ) {P P'} :
    LREllExt Γ l ℓ P P' -> LREllExt Γ l ℓ' (cowk Γ ℓ ℓ' P) (cowk Γ ℓ ℓ' P').
  Proof.
    intros ePP' ??????.
    rewrite ! cowk_ext.
    eapply ePP', boxEvalRedEq; tea.
  Qed.

  Lemma appEvalcons_ell `(wfΓ : [|-Γ]) l a a' (ℓ : ell) k b (ℓb := cons_ell ℓ k b) :
      [Γ ||-< l > a ≅ a' : ℓ | EllRed (l:=l) wfΓ] ->
      [ _ ||-< l > tApp (tEval ℓ a) (nat_to_term k) ≅
        bool_to_term b : _ | boolRed (l:=l) wfΓ] ->
      forall k' b', in_ell ℓb k' b' ->
          [_ ||-< l > tApp (tEval ℓ a) (nat_to_term k') ≅ bool_to_term b' : _ | boolRed (l:=l) wfΓ].
  Proof.
    intros Ra Rakb k' b' [[-> ->]| [inℓ]]%in_cons_ell_relevant; tea.
    eapply evalnat_to_termRed, lrefl; tea.
  Qed.


  Section SEllElimRedEq.
  Context {Γ l ℓ k P P' a a' (* b *) (* b' *)} (wfΓ : [|-Γ])
    (ℓt := cons_ell ℓ k true) (ℓf := cons_ell ℓ k false)
    (SRB := SboolRed (l:=l) wfΓ) (RB := boolRed (l:=l) wfΓ) (* (RN := SnatRed (l:=l) wfΓ) *)
    (RNtoB := NtoBRed (l:=l) wfΓ) (Rℓ := EllRed (l:=l) wfΓ)
(*     (gP : [Γ,,ℓ |- P]) (gP' : [Γ,,ℓ |- P']) (gPP' : [Γ,,ℓ |- P ≅ P']) *)
    (ePP' : LREllExt Γ l ℓ P P')
    (Ra  : [Γ ||-< l > a ≅ a' : ℓ | Rℓ])
    (wfΓℓ := wfc_consell (ℓ:=ℓ) wfΓ)
    (wfΓℓt := wfc_consell (ℓ:=ℓt) wfΓ)
    (wfΓℓf := wfc_consell (ℓ:=ℓf) wfΓ).
  Let RPP' : [Γ,,ℓ ||-< l > P ≅ P'].
  Proof.
    now eapply LREllExtRed.
  Qed.

  Let ePP'b b (ℓb := cons_ell ℓ k b):
      LREllExt Γ l ℓb (cowk Γ ℓ ℓb P) (cowk Γ ℓ ℓb P').
  Proof.
    eapply LREllExtcowk, ePP'.
    eapply Fwk_F1.
  Qed.

  Let ePP't := ePP'b true.
  Let ePP'f := ePP'b false.


  Let RPP'a : [Γ ||-< l > P[a..] ≅ P'[a'..]].
  Proof.
    now eapply LREllExtnow, Ra.
  Qed.
  Context 
    `(ehtht' : LREllExtTm ePP't ht ht')
    `(ehfhf' : LREllExtTm ePP'f hf hf').

  Let eP : LREllExt Γ l ℓ P P.
  Proof.
    now eapply lrefl.
  Qed.

(*   Let RPP'tt := RPP'extt _ (wk1 ℓt) wfΓℓt _ _ (var0Ell _). *)
  Let Rht := LREllExtTmRed _ _ _ wfΓ _ ehtht' : [Γ,,ℓt ||-< l > ht ≅ ht' : _|_].
(*   Let RPP'ff := RPP'extf _ (wk1 ℓf) wfΓℓf _ _ (var0Ell _). *)
  Let Rhf := LREllExtTmRed _ _ _ wfΓ _ ehfhf' : [Γ,,ℓf ||-< l > hf ≅ hf' : _|_].

  Lemma SEllElimRedEqAux : forall b b' (Rbb' : BoolPropEq Γ b b')
    (Rnb : [Γ ||-< l > tApp (tEval ℓ a) (nat_to_term k) ≅ b : tBool | RB])
    (Rn'b : [Γ ||-< l > tApp (tEval ℓ a') (nat_to_term k) ≅ b : tBool | RB]),
    [Γ ||-< l > tEllElim k ℓ P ht hf a b ≅ tEllElim k ℓ P' ht' hf' a' b' : term_decl P[a..] | RPP'a].
  Proof.
(*     clear dependent b. clear b'. *)
    intros ?? propbb' Rnb Rn'b.
    destruct propbb'.
    - eapply redSubstTmEq.
      2: eapply redtm_ellElimTrue; escape; tea.
      2:{ eapply redtm_ellElimTrue; escape; tea.
        1,2 : eapply ty_conv; tea;
          eapply escapeSplitTy, LREllExtRed, ePP'b; tea. }
      assert (Rboxeval : [Γ ||-< l > tBox ℓt (tEval ℓ a) ≅ tBox ℓt (tEval ℓ a'): ℓt | EllRed (l:=l) wfΓ]).
      { eapply boxRed, appEvalcons_ell; tea.
        eapply evalRedEq, Ra. }
      unshelve eapply irrLRConv, LREllExtTmnow, ehtht'; tea.
      rewrite cowk_spec.
      unshelve (eapply LREllExtnow, castEtaEllRed; tea); tea.
      + now eapply lrefl.
      + now eapply appEvalcons_ell.
      + eapply Fwk_Fstep, Fwk_id.
    - eapply redSubstTmEq.
      2: eapply redtm_ellElimFalse; escape; tea.
      2:{ eapply redtm_ellElimFalse; escape; tea.
        1,2 : eapply ty_conv; tea;
          eapply escapeSplitTy, LREllExtRed, ePP'b; tea. }
      assert (Rboxeval : [Γ ||-< l > tBox ℓf (tEval ℓ a) ≅ tBox ℓf (tEval ℓ a'): ℓf | EllRed (l:=l) wfΓ]).
      { eapply boxRed, appEvalcons_ell; tea.
        eapply evalRedEq, Ra. }
      unshelve eapply irrLRConv, LREllExtTmnow, ehfhf'; tea.
      rewrite cowk_spec.
      unshelve (eapply LREllExtnow, castEtaEllRed; tea); tea.
      + now eapply lrefl.
      + now eapply appEvalcons_ell.
      + eapply Fwk_Fstep, Fwk_id.
  - epose proof (SneNfTermEq SRB r).
    escape.
    unshelve eapply irrLR, neNfTermEq; tea.
    { now eapply lrefl. }
    constructor.
    + eapply ty_ellElim; tea.
    + eapply ty_conv.
      { eapply ty_ellElim; tea.
        - eapply ty_conv; tea.
          now eapply escapeSplitTy, LREllExtRed.
        - eapply ty_conv; tea.
          now eapply escapeSplitTy, LREllExtRed.
        - etransitivity; tea. }
      now symmetry.
    + destruct r; eapply convneu_ellElim; tea.
  Qed.

  Lemma SEllElimRedEq {b b'} : [Γ ||-S< l > b ≅ b' : tBool | SRB] ->
    [Γ ||-< l > tApp (tEval ℓ a) (nat_to_term k) ≅ b : tBool | RB] ->
    [Γ ||-< l > tEllElim k ℓ P ht hf a b ≅ tEllElim k ℓ P' ht' hf' a' b' : term_decl P[a..] | RPP'a].
  Proof.
    intros SRb Rtkb.
    assert (Rb: [Γ ||-< l > b ≅ b' : _ | RB])
      by now eapply Wpack_return'.
    assert ([Γ ||-< l > tApp (tEval ℓ a') (nat_to_term k) ≅ b' : tBool | RB]).
    { etransitivity; tea;
        etransitivity; tea.
      symmetry; unshelve eapply simple_appcongTerm, nat_to_termReq; tea.
      now eapply evalRedEq. }
    destruct SRb as [?? [] []].
    escape.
    eapply redSubstTmEq.
    2,3: eapply redtm_ellElim; tea.
    2,3: eapply ty_conv; tea.
    eapply SEllElimRedEqAux; tea.
    1,2: etransitivity; tea.
    2: symmetry; etransitivity; [| eapply Rb]; symmetry.
    1,2: eapply (Wpack_return' (RAB :=SRB)), SredSubstLeftTmEq; tea; eapply lrefl; tea;
      eexists nfL nfR; tea; eapply redtmwf_refl; tea.
    1,2: eapply escapeSplitTy, LREllExtRed; tea.
  Qed.

End SEllElimRedEq.

Section EllElimRedEq.
  Context {Γ l ℓ k P P' a a'} (wfΓ : [|-Γ]) (ℓt := cons_ell ℓ k true) (ℓf := cons_ell ℓ k false)
    (SRB := SboolRed (l:=l) wfΓ) (RB := boolRed (l:=l) wfΓ)
    (RNtoB := NtoBRed (l:=l) wfΓ) (Rℓ := EllRed (l:=l) wfΓ)
    (ePP' : LREllExt Γ l ℓ P P')
    (Ra  : [Γ ||-< l > a ≅ a' : ℓ | Rℓ])
    (wfΓℓ := wfc_consell (ℓ:=ℓ) wfΓ)
    (wfΓℓt := wfc_consell (ℓ:=ℓt) wfΓ)
    (wfΓℓf := wfc_consell (ℓ:=ℓf) wfΓ).
  Let RPP' : [Γ,,ℓ ||-< l > P ≅ P'].
  Proof. now eapply LREllExtRed. Qed.

  Lemma ePP'b b (ℓb := cons_ell ℓ k b):
      LREllExt Γ l ℓb (cowk Γ ℓ ℓb P) (cowk Γ ℓ ℓb P').
  Proof. eapply LREllExtcowk, ePP'. eapply Fwk_F1. Qed.

  Let RPP'a : [Γ ||-< l > P[a..] ≅ P'[a'..]].
  Proof.
    rewrite <- (wk_id_ren_on (Γ,,ℓ) P), <- (wk_id_ren_on (Γ,,ℓ) P'),
      <- 2 wk_up_wk_id.
    unshelve eapply ePP'; tea.
  Qed.
  Context
    `(ehtht' : LREllExtTm (ePP'b true) ht ht')
    `(ehfhf' : LREllExtTm (ePP'b false) hf hf').

  Let eP : LREllExt Γ l ℓ P P.
  Proof. now eapply lrefl. Qed.

  Let Rht := LREllExtTmRed _ _ _ wfΓ _ ehtht' : [Γ,,ℓt ||-< l > ht ≅ ht' : _|_].
  Let Rhf := LREllExtTmRed _ _ _ wfΓ _ ehfhf' : [Γ,,ℓf ||-< l > hf ≅ hf' : _|_].

  Lemma EllElimRedEq {b b'} : [Γ ||-< l > b ≅ b' : tBool | RB] ->
    [Γ ||-< l > tApp (tEval ℓ a) (nat_to_term k) ≅ b : tBool | RB] ->
    [Γ ||-< l > tEllElim k ℓ P ht hf a b ≅ tEllElim k ℓ P' ht' hf' a' b' : term_decl P[a..] | RPP'a].
  Proof.
    intros Rb Rakb.
    eapply (dSplit_bind Rb).
    intros ??? oB oRb.
    unshelve eapply Wpackrefold; tea.
    rewrite <-2 wk_ellElim.
    eapply irrLREq, SEllElimRedEq.
    1: now rewrite <- subst_ren_wk_up.
    Unshelve. all:cycle 4; tea.
    + now eapply wkLREllExt.
    + eapply wkEll; tea.
    + unshelve eapply irrLREllExtEqTm, wkLREllExtTm, ehtht'; tea.
      now rewrite cowk_up.
    + unshelve eapply irrLREllExtEqTm, wkLREllExtTm, ehfhf'; tea.
      now rewrite cowk_up.
    + now unshelve eapply SirrLR, Rb.
    + rewrite <- (wk_nat_to_term ρ), wk_eval, wk_app.
      now unshelve now eapply irrLREq, wkLRTm, Rakb.
  Qed.
  Lemma EllElimTrueRedEq :
    [Γ ||-< l > tApp (tEval ℓ a) (nat_to_term k) ≅ tTrue : tBool | RB] ->
    [Γ ||-< l > tEllElim k ℓ P ht hf a tTrue ≅ ht[(tBox ℓt (tEval ℓ a))..] : term_decl P[a..] | RPP'a].
  Proof.
    intros Rakt.
    eapply redSubstLeftTmEq.
    2: eapply redtm_ellElimTrue; escape; tea.
    unshelve eapply irrLRConv, LREllExtTmnow, lrefl, ehtht'; tea.
    { eapply boxRed, appEvalcons_ell; tea.
      now eapply evalRedEq, lrefl. }
    rewrite cowk_spec.
    unshelve eapply LREllExtnow, castEtaEllRed; tea.
    + now eapply lrefl.
    + now eapply appEvalcons_ell.
    + eapply Fwk_F1.
  Qed.
End EllElimRedEq.
Lemma redtm_simple_beta :
forall {Γ : context} {A B t u : term},
[Γ |- A] -> [Γ |- B] ->
[Γ,, A |- t : term_decl B⟨@wk1 Γ A⟩] ->
[Γ |- u : A] -> [Γ |- tApp (tLambda A t) u ⤳* t[u..] : B].
Proof.
  intros.
  replace B with B⟨@wk1 Γ A⟩[u..] by now rewrite shift_subst1.
  eapply redtm_beta; tea.
Qed.

Create HintDb paupergtyping.

Lemma wfc_consnat `(wfΓ : [|-Γ ]) : [|-Γ ,, tNat].
Proof. eapply wfc_cons, wft_term, ty_nat; tea. Qed.
Lemma wfc_consbool `(wfΓ : [|-Γ ]) : [|-Γ ,, tBool].
Proof. eapply wfc_cons, wft_term, ty_bool; tea. Qed.
Lemma wfc_constree `(wfΓ : [|-Γ ]) : [|-Γ ,, tTree].
Proof. eapply wfc_cons, wft_term, ty_tree; tea. Qed.


Hint Resolve wfc_consnat wfc_consbool wfc_constree | 0 : paupergtyping.
Hint Resolve wft_term ty_nat ty_bool ty_tree | 2 : paupergtyping.


Ltac paupergtyping := eauto 20 with paupergtyping typeclass_instances.

  Lemma dEvalNodeRed `{wfΓ : [|-Γ]} {l : TypeLevel} {n n' f f' dt dt' df df'} :
    [Γ ||-< l > f ≅ f': _ | NtoBRed (l:=l) wfΓ] ->
    [Γ ||-< l > n ≅ n': _ | natRed (l:=l) wfΓ] ->
    [Γ ||-< l > dt ≅ dt': _ | treeRed (l:=l) wfΓ] ->
    [Γ ||-< l > df ≅ df': _ | treeRed (l:=l) wfΓ] ->
    [Γ ||-< l > dEval' Γ (tNode n dt df) f ≅
      tBoolElim tNat (dEval' Γ dt' f') (dEval' Γ df' f') (tApp f' n') : _ | natRed (l:=l) wfΓ].
  Proof.
    intros Rf Rn Rdt Rdf.
    unfold dEval' at 1.
    pose (RN := natRed (l:=l) wfΓ).
    pose (RT := treeRed (l:=l) wfΓ).
    assert (Revalt : [Γ||-< l > dEval' Γ dt f ≅ dEval' Γ dt' f' : tNat | RN] )
      by (eapply dEvalRed; now eapply irrLR).
    assert (Revalf : [Γ||-< l > dEval' Γ df f ≅ dEval' Γ df' f' : tNat | RN] )
      by (eapply dEvalRed; now eapply irrLR).
    eapply redSubstLeftTmEq; cycle 1.
    + escape.
      etransitivity.
      eapply (redtm_treeElimNode (P:=tNat)); paupergtyping.
      now eapply (ty_id' (A:=tNat)).
      now unshelve (eapply escapeSplitTm, dEvalNodeRed, irrLR, lrefl; tea).
      change (tTreeElim _ _ (dEvalNode' ?Γ ?f) ?d) with (dEval' Γ d f).
      set (T0 := tNat).
      etransitivity.
      eapply (redtm_app (B:=T0)); tea.
      set (T1 := tProd tNat T0).
      etransitivity.
      eapply (redtm_app (B:=T1)); tea.
      set (T2 := tProd tNat T1).
      etransitivity.
      eapply (redtm_app (B:=T2)); tea.
      set (T3 := tProd tTree T2).
      etransitivity.
      eapply (redtm_app (B:=T3)); tea.
      set (T4 := tProd tTree T3).
      unfold dEvalNode'.
      eapply (redtm_beta (B:=T4)); tea.
      eapply ty_lam, ty_lam, ty_lam, ty_lam, (ty_boolElim (P:= T0));
        paupergtyping.
      eapply ty_var, in_there' with (A:=T0), in_here'; paupergtyping.
      eapply ty_var, in_here'; paupergtyping.
      eapply ty_simple_app, ty_var; paupergtyping.
      rewrite ! wk_comp_ren_on.
      unshelve eapply (ty_wk _ _ EscLRf); paupergtyping.
      repeat eapply in_there' with (A:=tNat); eapply in_here'.
      rewrite to_subst_sound.
      repeat change (tLambda ?X ?Y)[?σ] with (tLambda X Y[up_subst σ]).
      change (tBoolElim ?X ?v1 ?v0 (tApp ?f ?v4))[?σ]
        with (tBoolElim X v1 v0 (tApp f[σ] v4[σ])).
      erewrite ! subst_rel_S, subst_rel_O,
        <- ! subst_up_wk1.
      change tNat[_] with tNat; change tTree[_] with tTree.
      rewrite <- to_subst_sound, shift_subst1, ! wk_app.
      eapply (redtm_beta (B:=T3)); tea.
      eapply ty_lam, ty_lam, ty_lam, (ty_boolElim (P:= T0));
        paupergtyping.
      eapply ty_var, in_there' with (A:=T0), in_here'; paupergtyping.
      eapply ty_var, in_here'; paupergtyping.
      rewrite ! wk_comp_ren_on.
      eapply (ty_wk (A:=tBool)); paupergtyping.
      now eapply ty_simple_app.
      rewrite to_subst_sound.
      repeat change (tLambda ?X ?Y)[?σ] with (tLambda X Y[up_subst σ]).
      change (tBoolElim ?X ?v1 ?v0 ?f)[?σ]
        with (tBoolElim X v1 v0 f[σ]).
      erewrite <- !  subst_up_wk1.
      change tNat[_] with tNat; change tTree[_] with tTree.
      rewrite <- to_subst_sound, shift_subst1.
      eapply (redtm_beta (B:=T2)); tea.
      eapply ty_lam, ty_lam, (ty_boolElim (P:= T0));
        paupergtyping.
      eapply ty_var, in_there' with (A:=T0), in_here'; paupergtyping.
      eapply ty_var, in_here'; paupergtyping.
      rewrite ! wk_comp_ren_on.
      eapply (ty_wk (A:=tBool)); paupergtyping.
      now eapply ty_simple_app.
      rewrite to_subst_sound.
      repeat change (tLambda ?X ?Y)[?σ] with (tLambda X Y[up_subst σ]).
      change (tBoolElim ?X ?v1 ?v0 ?f)[?σ]
        with (tBoolElim X v1 v0 f[σ]).
      erewrite <- !  subst_up_wk1.
      change tNat[_] with tNat.
      rewrite <- to_subst_sound, shift_subst1.
      eapply (redtm_beta (B:=T1)); tea.
      eapply ty_lam, (ty_boolElim (P:= T0));
        paupergtyping.
      eapply ty_var, in_there' with (A:=T0), in_here'; paupergtyping.
      eapply ty_var, in_here'; paupergtyping.
      rewrite ! wk_comp_ren_on.
      eapply (ty_wk (A:=tBool)); paupergtyping.
      now eapply ty_simple_app.
      rewrite to_subst_sound.
      change (tLambda ?X ?Y)[?σ] with (tLambda X Y[up_subst σ]).
      change (tBoolElim ?X ?v1 ?v0 ?f)[?σ]
        with (tBoolElim X v1[σ] v0 f[σ]).
      erewrite ! subst_rel_S, subst_rel_O,
        <- ! subst_up_wk1.
      change tNat[_] with tNat.
      rewrite <- to_subst_sound, shift_subst1.
      eapply (redtm_beta (B:=T0)); tea.
      eapply (ty_boolElim (P:= T0));
        paupergtyping.
      eapply (ty_wk (A:=T0)); paupergtyping.
      eapply ty_var, in_here'; paupergtyping.
      eapply (ty_wk (A:=tBool)); paupergtyping.
      now eapply ty_simple_app.
    + rewrite to_subst_sound.
      change (tBoolElim ?X ?ht ?v0 ?f)[?σ]
        with (tBoolElim X ht[σ] v0[σ] f[σ]).
      rewrite subst_rel_O,
        <- ! to_subst_sound, ! shift_subst1.
      unshelve eapply irrLR, (boolElimRedEq (P:=tNat) (Q:=tNat)); tea.
      - eapply (Tree.shiftPolyRed (boolRed wfΓ) (natRed wfΓ)).
      - unshelve now eapply irrLR, simple_appcongTerm.
        now eapply boolRed.
      - now eapply irrLR.
      - now eapply irrLR.
  Qed.






Section Xi.

  Inductive RedAlgSucc (L : list ell) : term -> term -> Type :=
    | redSucc {t u v} : @RedClosureAlg L t (tSucc u) -> RedAlgSucc L u v -> RedAlgSucc L t (tSucc v)
    | redOther {t u} : @RedClosureAlg L t u -> RedAlgSucc L t u.

  Lemma RedAlgSuccpredRedC L t u v : [ L | t ⤳* u] -> RedAlgSucc L u v -> RedAlgSucc L t v.
  Proof.
    intros rtu ruv.
    induction ruv.
    - eapply redSucc, ruv.
      now etransitivity.
    - constructor; now etransitivity.
  Qed.


  Definition RedNatDNFConcl Γ n n' := 
    ∑ (k : nat), (RedAlgSucc Γ.(Fctx) n (nat_to_term k) × RedAlgSucc Γ.(Fctx) n' (nat_to_term k)) +
      ∑ (ne ne' : term), [Γ ||-NeNf ne ≅ ne' : tNat] × RedAlgSucc Γ.(Fctx) n (nSucc k ne) × RedAlgSucc Γ.(Fctx) n' (nSucc k ne').

  Lemma RedNatDNFaux Γ l
    (NN : [Γ ||-Nat tNat ≅ tNat])
    (RN := LRNat_ l NN) :
    (forall n n' (Rnn' : [Γ ||-S<l> n ≅ n' : _ | RN]),
      RedNatDNFConcl Γ n n') ×
    (forall n n' (Rnn' : NatPropEq Γ n n'),
      RedNatDNFConcl Γ n n').
  Proof.
    apply NatRedEqInduction.
    + intros n n' nf nf' [_ r%redtm_sound] [_ r'%redtm_sound] _ _ rnf.
      destruct rnf as [k [[rnf rnf']| (ne&ne'&Rne&rne&rne')]].
      - exists k; left.
        split; eapply RedAlgSuccpredRedC; tea.
      - exists k; right.
        exists ne, ne'.
        split; tea; split; eapply RedAlgSuccpredRedC; tea.
    + exists 0; left.
      split; do 2 constructor.
    + intros ?? _ [k [[rnf rnf']| (ne&ne'&Rne&rne&rne')]].
      - exists (S k); left. cbn.
        split; eapply redSucc.
        1,3: constructor.
        all: tea.
      - exists (S k); right; exists ne, ne'; cbn.
        split; tea; split; eapply redSucc.
        1,3: constructor.
        all: tea.
    + intros ne ne' Rne.
      exists 0; right; exists ne, ne'.
      split; tea; split; do 2 constructor.
  Qed.

  Lemma RedNatDNF 
    `(wfΓ : [|- Γ]) `(Rn : [Γ ||-S< l > n ≅ n' : _ | SnatRed (l:=l) wfΓ]) :
      RedNatDNFConcl Γ n n'.
  Proof.
    now eapply (SirrLR (LRNat_ l (natRedTy wfΓ))), RedNatDNFaux in Rn.
  Qed.

  Fixpoint head2 (t : term) : option (nat × nat) :=
    match t with
   | tApp (tAlpha v) t => term_under_nSucc (headCandidate v head2) 0 t
   | tApp (tEval _ _) t
   | tXi _ t
   | tXXi _ t _ => term_under_nSucc (headNone head2) 0 t
   | tApp t _
   | tNatElim _ _ _ t
   | tBoolElim _ _ _ t
   | tEmptyElim _ t
   | tTreeElim _ _ _ t
   | tFst t
   | tSnd t
   | tIdElim _ _ _ _ _ t
   | tEllElim _ _ _ _ _ _ t => head2 t
   | _ => None
  end.


  Lemma under_nSucc_nSucc {A} n i k head : term_under_nSucc head i (nSucc k n) = term_under_nSucc head (k + i) n :> A.
  Proof.
    induction k in i |-*.
    - cbn. reflexivity.
    - cbn. etransitivity. eapply IHk.
      f_equal. symmetry. eapply plus_n_Sm.
  Qed.

  Lemma headCandidate_nat_to_term v i k head:
    term_under_nSucc (headCandidate v head) i (nat_to_term k) = Some (i + k, v).
  Proof.
    etransitivity. eapply under_nSucc_nSucc.
    cbn. do 2 f_equal. eapply PeanoNat.Nat.add_comm.
  Qed.

  Lemma headAppNe n t : whne n -> head (tApp n t) = head n.
  Proof.
    intros nen.
    induction nen.
    all: try reflexivity.
  Qed.

  Lemma head2App u t k v : head2 u = Some (k, v) -> head2 (tApp u t) = Some (k, v).
  Proof.
    intros hu.
    destruct u; try eapply hu; try inversion hu.
  Qed.

  Lemma substIntoAlpha i n (σ : nat -> term) : tAlpha i = n[σ] -> n = tAlpha i \/ exists v, n = tRel v.
  Proof.
    intros sn.
    destruct n; try now inversion sn.
  Qed.

  Lemma substIntoEval ℓ t n (σ : nat -> term) : tEval ℓ t = n[σ] -> (exists n', n = tEval ℓ n')  \/ exists v, n = tRel v.
  Proof.
    intros sn.
    destruct n; try now inversion sn.
  Qed.

Arguments list_index' : clear implicits.

  Definition Fcons_index L i k b : list_index L -> list_index (Fcons L i k b).
  Proof.
    induction L, i  as [a L |a L] using index_induction.
    - exact id.
    - intros [|j].
      + exact index_0.
      + change (list_index' (list_index (Fcons L i k b))).
          eapply index_S, IHi, j.
  Defined.

  Lemma Fcons_index_to_nat L i k b j :
    index_to_nat (Fcons_index L i k b j) = index_to_nat j.
  Proof.
    induction L, i  as [a L |a L] using index_induction.
    - reflexivity.
    - destruct j as [|j].
      + reflexivity.
      + refine (f_equal S (IHi _ _)).
  Qed.

  Lemma Fcons_at L i k b : list_at (Fcons L i k b) (Fcons_index L i k b i) =
    cons_ell (list_at L i) k b.
  Proof.
    induction L, i  as [a L |a L] using index_induction.
    + reflexivity.
    + eapply IHi.
  Qed.
  Fixpoint head2CandidateRed (L : list ell) v (k : newnat (list_at L v))
    (head2Red : forall t, head2 t = Some (k : nat, v : nat) -> forall b, {t' & [Fcons L v k b | t ⤳ t']})
    t n m {struct t} : term_under_nSucc (headCandidate n head2) m t = Some (k : nat, v : nat) ->
      forall b, {t' & [Fcons L v k b | tApp (tAlpha n) (nSucc m t) ⤳ t']}.
  Proof.
    intros ht b.
    specialize (head2Red t) as IHt.
    destruct t; try solve [inversion ht].
    all: try (specialize (IHt ht b) as [t' rt'];
      eexists; eapply alphaSubst, rt').
    + cbn in ht.
      inversion ht; subst.
      erewrite <- Fcons_index_to_nat.
      eexists.
      eapply alphaRed.
      rewrite Fcons_at. exact in_cons_ell_head.
    + rewrite nSuccswap.
      exact (head2CandidateRed L v k head2Red t n (S m) ht b).
  Defined.

  Fixpoint head2NoneRed (L : list ell) v (k : newnat (list_at L v))
    (head2Red : forall t, head2 t = Some (k : nat, v : nat) -> forall b, {t' & [Fcons L v k b | t ⤳ t']})
    t m {struct t} : term_under_nSucc (headNone head2) m t = Some (k : nat, v : nat) ->
      forall b, ∑ m' u t', (t = nSucc m' u) × [Fcons L v k b | u ⤳ t'].
  Proof.
    intros ht b.
    specialize (head2Red t) as IHt.
    destruct t; try solve [inversion ht].
    all: try (specialize (IHt ht b) as [t' rt'];
    exists 0; do 2 eexists;
    eapply pair, rt'; reflexivity).
    clear IHt.
    specialize (head2NoneRed _ _ k head2Red t (S m) ht b ) as IHt.
    destruct IHt as (m'&u&t'&->&ru).
    exists (S m'); do 2 eexists.
    eapply pair, ru; reflexivity.
  Defined.


  Fixpoint head2Red (L : list ell) v (k : newnat (list_at L v)) t {struct t}: head2 t = Some (k : nat, v : nat) ->
    forall b, {t' & [Fcons L v k b | t ⤳ t'] }.
  Proof.
    intros ht b.
    destruct t; try solve [inversion ht].
    all: try solve [cbn in ht;
      specialize (head2Red L v k _ ht b) as [t' rt'];
      eexists; constructor; eapply rt'].
    + pose proof (IHt1 := fun L v k => head2Red L v k t1).
      destruct t1; try solve [inversion ht].
      all: try (specialize (IHt1 L _ _ ht b);
        destruct IHt1;
        eexists; now constructor).
      - cbn in ht.
        eapply (head2CandidateRed L v k (head2Red L v k) t2 n O), ht.
      - destruct (head2NoneRed L v k (head2Red L v k) t2 O ht b)
          as (m'&u&t'&->&ru).
        eexists.
        eapply evalSubst, ru.
    + cbn in ht.
      destruct (head2NoneRed L v k (head2Red L v k) _ O ht b)
        as (m'&u&t'&->&ru).
      eexists; constructor; eapply ru.
    + cbn in ht.
      destruct (head2NoneRed L v k (head2Red L v k) _ O ht b)
        as (m'&u&t'&->&ru).
      eexists; constructor; eapply ru.
  Qed.

  Lemma headevalrelnat_to_term ℓ k v : head (tApp (tEval ℓ (tRel v)) (nat_to_term k)) = Some (k, v).
  Proof.
    cbn. change (k, v) with (0+ k, v).
    generalize 0 as n.
    induction k; intros n.
    + now rewrite <- plus_n_O.
    + rewrite <- plus_n_Sm. eapply IHk.
  Qed.

  Lemma headalphanSucc i k t : whne t -> head (tApp (tAlpha i) (nSucc k t)) = head t.
  Proof.
    intros net.
    cbn.
    generalize 0 as n.
    induction k.
    + inversion net; subst; reflexivity.
    + cbn. easy.
  Qed.

  Lemma headevalnSucc ℓ k u t : whne t -> head (tApp (tEval ℓ u) (nSucc k t)) = head t.
  Proof.
    intros net.
    cbn.
    generalize 0 as n.
    induction k.
    + destruct u; inversion net; subst; reflexivity.
    + cbn. easy.
  Qed.

  Lemma headBinderhead n k v m :
    head n = Some (k, S v) ->
    term_under_nSucc (headBinder head) m n = Some (k, v).
  Proof.
    intros hn.
    destruct n; try exact (f_equal headBinder_aux hn).
    inversion hn.
  Qed.

  Lemma headxinSucc ℓ t k v kv : whne t -> head t = Some (kv, S v) -> head (tXi ℓ (nSucc k t)) = Some (kv, v).
  Proof.
    intros et.
    cbn.
    rewrite under_nSucc_nSucc.
    now eapply headBinderhead.
  Qed.

  Lemma headxxinSucc ℓ t k v kv u : head t = Some (kv, S v) -> head (tXXi ℓ (nSucc k t) u) = Some (kv, v).
  Proof.
    intros et.
    cbn.
    rewrite under_nSucc_nSucc.
    now eapply headBinderhead.
  Qed.


  Lemma subst_Alpha {n} {σ : substitution} : tAlpha (subst_alpha σ n) = (tAlpha n)[σ].
  Proof. reflexivity. Qed.

  Lemma headheadBinder_aux {o k v} : headBinder_aux o = Some (k, v) ->
    ∑ v', o = Some (k, S v').
  Proof.
    intros ho.
    destruct o as [[k' [|v']]|]; inversion ho; subst.
    eexists; reflexivity.
  Qed.

  Lemma headheadBinder {i m k v} :
    term_under_nSucc (headBinder head) i m = Some (k, v) ->
    ∑ m' j v', m = nSucc j m' × head m' = Some (k, S v').
  Proof.
    intros hm.
    induction m in i, hm |- *; try solve [inversion hm |
      specialize (headheadBinder_aux hm) as [v' ho];
      eexists; exists O; eexists; split; [reflexivity|eapply ho]].
    specialize (IHm (S i) hm) as (m'&j&v'&->&hm').
    now exists m', (S j), v'.
  Defined.

Axiom TODO : forall {A}, A.

  Fixpoint headNonewhne {m i k v} (headwhne : forall m k v, head m = Some(k, v) -> whne m) :
    term_under_nSucc (headNone head) i m = Some (k, v) ->
    ∑ m' j, whne m' × m = nSucc j m'.
  Proof.
    intros hm.
    destruct m; try solve [inversion hm|
      eexists; exists O; split; [|reflexivity];
      constructor; eapply headwhne, hm].
    + eapply TODO.
    + specialize (headNonewhne m _ k v headwhne hm) as (m'&j&nem'&em').
      exists m', (S j).
      split.
      - assumption.
      - eapply (f_equal tSucc em').
    + cbn in hm.
      eexists; exists O; split; [|reflexivity].
      eapply headheadBinder in hm as (m'&j&v'&->&hm').
      eapply whne_tXi, hm'.
      eapply headwhne, hm'.
    + cbn in hm.
      eexists; exists O; split; [|reflexivity].
      eapply headheadBinder in hm as (m'&j&v'&->&hm').
      eapply whne_tXXi, hm'.
      eapply headwhne, hm'.
  Qed.

  Fixpoint headwhne {m k v} {struct m} : head m = Some (k, v) -> whne m.
  Proof.
    intros hm.
    destruct m; try solve [inversion hm| constructor; eauto].
    + specialize (headwhne m1) as IHm1. Guarded.
      destruct m1; try solve [inversion hm| constructor; eapply IHm1, hm].
      -  cbn in hm. 
      cbn in hm.
    
    induction m in k, v, hm |-*; try solve [inversion hm| constructor; eauto].
    + destruct m1; try solve [inversion hm| constructor; eauto].
      - cbn in hm.
      - inversion hm.
      admit.
    + destruct m.
      - 
      cbn in hm.

  Lemma whne_head_subst {m k v σ} : whne m -> head m = Some (k, v) -> (forall v', (tRel v)[σ] <> tRel v') ->
    head m[σ] = None.
  Proof.
    intros nem hm hv.
    induction nem; try solve [eapply IHnem, hm].
    + inversion hm.
    + rewrite headevalrelnat_to_term in hm.
      inversion hm; subst; clear hm.
      rewrite <- subst_app, subst_nat_to_term, <- subst_eval.
      revert hv.
      generalize (tRel v)[σ].
      intros t hv.
      destruct t.
      all: try (unfold nat_to_term; cbn; rewrite under_nSucc_nSucc; reflexivity).
      specialize (hv n0 eq_refl) as [].
    + destruct nem; try solve [eapply IHnem, hm].
      inversion hm.
    + 


  Lemma whne_head_subst {m k σ v v'} : whne m -> head m = Some (k, v) -> (tRel v)[σ] = tRel v' ->
    whne m[σ] × head m[σ] = Some (k, v').
  Proof.
    intros nem em substv.
    induction nem in σ, v, v', substv, k, em |- *; try solve [inversion em |
      specialize (IHnem _ _ _ _ em substv) as [IHne IHe]; split; tea; now constructor].
    + rewrite headevalrelnat_to_term in em. inversion em; subst; clear em.
      rewrite <- subst_app, <- subst_eval, subst_nat_to_term, substv.
      split.
      - now eapply whne_tEvalRel.
      - eapply headevalrelnat_to_term.
    + destruct nem; try solve [specialize (IHnem _ _ _ _ em substv) as [IHne IHe];
        split; tea; now constructor].
      inversion em.
    + rewrite headalphanSucc in em by tea.
      specialize (IHnem _ _ _ _ em substv) as [IHne IHe].
      rewrite <- subst_app, <- subst_Alpha, subst_nSucc.
      rewrite headalphanSucc by tea.
      split; tea.
      now constructor.
    + rewrite headevalnSucc in em by eapply nem.
      specialize (IHnem _ _ _ _ em substv) as [IHne IHe].
      rewrite <- subst_app, <- subst_eval, subst_nSucc.
      rewrite headevalnSucc by tea.
      split; tea.
      now constructor.
    + erewrite headxinSucc in em by tea.
      inversion em; subst; clear em.
      specialize (IHnem _ (up_subst σ) (S v) (S v') e
        (f_equal (ren_term shift) substv)) as [IHne IHe].
      rewrite <- subst_xi, subst_nSucc.
      erewrite headxinSucc by tea.
      split; now econstructor.
    + erewrite headxxinSucc in em by tea.
      inversion em; subst; clear em.
      specialize (IHnem _ (up_subst σ) (S v) (S v') e
        (f_equal (ren_term shift) substv)) as [IHne IHe].
      rewrite <- subst_xxi, subst_nSucc.
      erewrite headxxinSucc by tea.
      split; now econstructor.
  Qed.

  Lemma whne_up_subst {m k σ} : whne m -> head m = Some (k, 0) ->
    whne m[up_subst σ] × head m[up_subst σ] = Some (k, 0).
  Proof.
    intros nem em.
    now eapply whne_head_subst.
  Qed.


  Lemma whne_up_term_term {m k σ} : whne m -> head m = Some (k, 0) ->
    whne m[up_term_term σ] × head m[up_term_term σ] = Some (k, 0).
  Proof.
    intros nem em.
    rewrite to_subst_sound, up_to_subst.
    now eapply whne_up_subst.
  Qed.

  Lemma headsubsthead2 t (net : whne t) (σ : nat -> term) v v' k ℓ L t' :
    head t = Some (k, v) -> tBox ℓ (tAlpha v') = σ v -> [L | t[σ] ⤳ t'] -> head2 t' = Some (k, v').
  Proof.
    intros ht sv rt.
    induction net in k, σ, v', v, sv, t', ht, rt |-*.
    - inversion ht.
    - cbn in *.
      rewrite headCandidate_nat_to_term in ht; cbn in ht.
      inversion ht; subst; clear ht.
      destruct sv.
      rewrite <- nat_to_term_subst in rt.
      inversion rt; subst; clear rt.
      { inversion H11. }
      { eapply symmetry, nSucc_nat_to_term in H11 as [[] <-]; inversion H12. }
      eapply nat_to_term_inj in H12 as <-.
      eapply headCandidate_nat_to_term.
    - rewrite headAppNe in ht by eapply net.
      cbn in rt; inversion rt; subst; clear rt.
      + inversion net; subst; clear net.
        { inversion ht. }
        all: inversion H9.
      + now eapply head2App, IHnet, H11.
      + eapply substIntoAlpha in H8 as [-> | [w ->] ];
          inversion ht.
      + eapply substIntoAlpha in H9 as [-> | [w ->] ];
          inversion ht.
      + eapply substIntoEval in H8 as [[m ->] | [w ->] ];
          inversion ht.
      + eapply substIntoEval in H8 as [[m ->] | [w ->] ];
          inversion ht.
      + eapply substIntoEval in H9 as [[m ->] | [w ->] ];
          inversion ht.
    - cbn in ht.
      inversion rt; subst; clear rt.
      + cbn. now eapply IHnet, H13.
      + destruct n; try now inversion H12; inversion ht.
      + destruct n; try now inversion H12; inversion ht.
    - cbn in ht.
      inversion rt; subst; clear rt.
      + cbn. now eapply IHnet, H13.
      + destruct n; try now inversion H12; inversion ht.
      + destruct n; try now inversion H12; inversion ht.
    - cbn in ht.
      inversion rt; subst; clear rt.
      cbn. now eapply IHnet, H11.
    - cbn in ht.
      inversion rt; subst; clear rt.
      + cbn. now eapply IHnet, H13.
      + destruct n; try now inversion H12; inversion ht.
      + destruct n; try now inversion H12; inversion ht.
    - cbn in ht.
      inversion rt; subst; clear rt.
      + cbn. now eapply IHnet, H9.
      + destruct p; try now inversion H9; inversion ht.
    - cbn in ht.
      inversion rt; subst; clear rt.
      + cbn. now eapply IHnet, H9.
      + destruct p; try now inversion H9; inversion ht.
    - cbn in ht.
      inversion rt; subst; clear rt.
      + destruct e; try now inversion H14; inversion ht.
      + cbn. now eapply IHnet, H15.
    - cbn in ht.
      inversion rt; subst; clear rt.
      + inversion H11.
      + rewrite <- nSucc_subst in H10.
        eapply nSucc_eq_inv in H10 as [[-> ->] | [(m&->&<-) |(m&?&->) ]].
        * assert (head t = Some (k, v)).
          { rewrite under_nSucc_nSucc in ht.
            destruct t; try apply ht.
            inversion net. }
          specialize (IHnet _ _ _ _ _ H8 sv H11).
          cbn. rewrite under_nSucc_nSucc.
          destruct n'; try eapply IHnet.
          all: inversion IHnet.
        * inversion H11.
        * rewrite under_nSucc_nSucc in ht.
          destruct t; try now inversion H8.
          { inversion ht. }
          { inversion net. }
      + rewrite <- nSucc_subst in H10.
        eapply nSucc_nat_to_term in H10 as [k'].
        destruct k'.
        * cbn in H8. rewrite under_nSucc_nSucc in ht.
          destruct t; try inversion H8.
          { inversion ht. }
          { inversion ht. }
        * cbn in H8. rewrite under_nSucc_nSucc in ht.
          destruct t; try inversion H8.
          { inversion ht. }
          { inversion net. }
    - inversion rt; subst; clear rt.
      + inversion H11.
      + rewrite <- nSucc_subst in H11.
        eapply nSucc_eq_inv in H11 as [[-> ->] | [(m&->&<-) |(m&?&->) ]].
        * assert (head t = Some (k, v)).
          { destruct u; cbn in ht; rewrite under_nSucc_nSucc in ht;
            destruct t; try apply ht; inversion net. }
          specialize (IHnet _ _ _ _ _ H8 sv H12).
          cbn. rewrite under_nSucc_nSucc.
          destruct t'0; try eapply IHnet.
          inversion IHnet.
        * inversion H12.
        * destruct t; try now inversion H8.
          { cbn in ht. rewrite under_nSucc_nSucc in ht.
            destruct u; inversion ht.
            rewrite under_nSucc_nSucc in ht.
            cbn in ht. inversion ht. }
          { inversion net. }
      + rewrite <- nSucc_subst in H11.
        destruct u; inversion H10; clear H10.
        cbn in ht.
        eapply nSucc_nat_to_term in H11 as [k'].
        destruct k'.
        * rewrite under_nSucc_nSucc in ht.
          destruct t; inversion H8.
          { inversion ht. }
          { inversion net. }
        * rewrite under_nSucc_nSucc in ht.
          destruct t; inversion H8.
          { inversion ht. }
          { inversion net. }
      + rewrite <- nSucc_subst in H11.
        eapply nSucc_nat_to_term in H11 as [k'].
        destruct k'.
        * destruct t; inversion H8.
          { destruct u; inversion H10; clear H10.
            { cbn in ht. rewrite under_nSucc_nSucc in ht.
              inversion ht. }
            { cbn in ht. rewrite under_nSucc_nSucc in ht.
              inversion ht. } }
          { inversion net. }
        * destruct t; inversion H8.
          { destruct u; inversion H10; clear H10.
            { cbn in ht. rewrite under_nSucc_nSucc in ht.
              inversion ht. }
            { cbn in ht. rewrite under_nSucc_nSucc in ht.
              inversion ht. } }
          { inversion net. }
    - cbn in ht.
      rewrite under_nSucc_nSucc in ht.
      erewrite headBinderhead in ht by eapply e.
      inversion ht; subst; clear ht.
      inversion rt; subst; clear rt.
      + rewrite <- nSucc_subst in H10.
        eapply nSucc_eq_inv in H10 as [[-> ->] | [(m&->&<-) |(m&?&->) ]].
        * specialize (IHnet (up_term_term σ) (S v) v' _ n' e).
          cbn in IHnet. rewrite <- sv in IHnet. specialize (IHnet eq_refl H11).
          cbn. rewrite under_nSucc_nSucc, <- IHnet.
          destruct n'; try reflexivity.
          inversion IHnet.
        * inversion H11.
        * destruct n; inversion H8.
          { inversion e. }
          { inversion net. }
      + rewrite <- nSucc_subst in H10.
        eapply nSucc_nat_to_term in H10 as [k'].
        destruct k'.
        * destruct n; inversion H8.
          { inversion e. }
          { inversion net. }
        * destruct n; inversion H8.
          { inversion e. }
          { inversion net. }
      + rewrite <- nSucc_subst in H9.
        eapply nSucc_eq_inv in H9 as [[-> ->] | [(m&->&<-) |(m&?&->) ]].
        * cbn.
        
        
          
          cbn in ht. cbn.
      
       cbn.
      cbn in ht.
            cbn in ht.
        destruct u; inversion H10; clear H10.
        * cbn in ht.
          destruct 
          destruct t; 
        
          cbn in ht.
        admit.
        * cbn in ht. inversion H11.
      
          cbn. rewrite under_nSucc_nSucc.
          destruct n'.
          -- cbn.
        in ht.
        
       cbn.
        inversion ht.
      specialize (IHnet _ ht). ; clear IHnet.
      + 
      inversion ht.
        destruct n; inversion H8; subst.
        inversion ht. inversion ht.
        specialize (IHnet _ (eq_trans (eq_sym (headAppNe _ _ net)) ht) H11).
        clear H11.
        destruct u; try eapply IHnet.
        inversion IHnet.
        inversion IHnet.
        all: try inversion IHnet.
        
    specialize (IHnet (tApp t' t[σ])).
      + erewrite <- headAppNE; eassumption.
      + clear IHnet.
        cbn in rt.
        inversion rt; subst; clear rt.
        * inversion net; subst; clear net. inversion ht.
        * 
          
         cbn in H9. cbn in ht. inversion H9. 
        eapply ht.
    inversion net; subst.
      inversion 1.
      shelve.
      inversion 1.
     
      cbn.
        inversion H12.
       nSucc_handler.
      + 
      c
    change (tApp (tEval ?ℓ ?t) ?n)[?σ] with (tApp (tEval ℓ t[σ]) n[σ]). cbn. intros.
    
      


  Inductive FactoredRedAlg ℓ ℓ' (ρε : ℓ' ≤ε ℓ) : term -> term 

(*   Lemma treeOfRed_to_RedOfTree {Γ n n'}: Split (fun Δ wfΔ (ρ : Δ ≤ Γ) => RedNatDNFConcl Δ n⟨ρ⟩ n'⟨ρ⟩) -> True. *)


  Context {Γ l ℓ m m'} {wfΓ : [|- Γ]}
    (RD := treeRed (l:=l) wfΓ)
    (Rℓ := EllRed (l:=l) (ℓ:=ℓ) wfΓ)
    (Rmm'ext : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), forall t t', [Δ ||-< l > t ≅ t' : ℓ | EllRed (l:=l) wfΔ] ->
      [Δ ||-< l > m⟨wk_up ℓ ρ⟩[t..] ≅ m'⟨wk_up ℓ ρ⟩[t'..] : _ | natRed (l:=l) wfΔ ]).


  Lemma xiRed : [Γ ||-< l > tXi ℓ m ≅ tXi ℓ m' : _ |RD].
  Admitted.

  Context {n n'}
    (Rnn' : [Γ ||-< l > n ≅ n' : _ | Rℓ]).
  Lemma xxiTyRed : [Γ ||-< l > tId tNat (dEval' Γ (tXi ℓ m) (tEval ℓ n)) m[n..]].
  Proof.
    eapply IdRed.
    + eapply dEval'Red.



  Lemma xxiTyValid {Γ Γ' l t t' u u'} {ℓ : ell} (VΓ : [||-v Γ ≅ Γ']) :
    [Γ,, ℓ ||-v< l > t ≅ t': tNat | validSnocℓ (l:=l) VΓ (ellValid VΓ) | natValid _ ] ->
    [ Γ ||-vEll< l > u ≅ u' : ℓ | _ | ellValid VΓ] ->
    [Γ ||-v< l > tId tNat (dEval' Γ (tXi ℓ t) (tEval ℓ u)) t[u..] | VΓ].
  Lemma xxiRed : [Γ ||-< l > tXXi ℓ m n ≅ tXXi ℓ m' n' : _ | 
    
    
  Lemma xiValid {Γ Γ' l m m' ℓ} (VΓ : [||-v Γ ≅ Γ'])
    (Vℓ := ellValid (l:=l) (ℓ:=ℓ) VΓ) (VΓℓ := validSnocℓ VΓ Vℓ) :
    [Γ,, ℓ ||-v< l > m ≅ m' : _ | _ | natValid VΓℓ] ->
    [Γ ||-v< l > tXi ℓ m ≅ tXi ℓ m' : _ | _ |treeValid VΓ].



End Ell.
