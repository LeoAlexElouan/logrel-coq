
From LogRel Require Import Utils Syntax.All GenericTyping Monad LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe SimpleArr Application Lambda.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.
From Equations Require Import Equations.

Section Bool.
Context `{GenericTypingProperties}.

Set Printing Primitive Projection Parameters.

Lemma boolRedTy {Γ} : [|- Γ] -> [Γ ||-Bool tBool ≅ tBool].
Proof.
  constructor; eapply redtywf_refl; gen_typing.
Qed.

Definition SboolRed {Γ l} (wfΓ : [|- Γ]) : [Γ ||-S<l> tBool] :=
  LRBool_ l (boolRedTy wfΓ).

Definition boolRed {Γ l} (wfΓ : [|- Γ]) : [Γ ||-<l> tBool] :=
  WAd_return (SboolRed wfΓ).


Lemma boolURedTm {Δ} (wfΔ : [|-Δ]) : URedTm zero Δ tBool.
Proof.
  exists tBool; [| constructor].
  eapply redtmwf_refl; gen_typing.
Defined.

Lemma boolTermRed {Δ} (wfΔ : [|-Δ]) : [Δ ||-<one> tBool : U | LRU_ (redUOneCtx wfΔ)].
Proof.
  unshelve econstructor; try now eapply boolURedTm.
  1: cbn; gtyping.
  eapply redTyRecBwd; now eapply SboolRed.
Defined.

Lemma StrueRed {Γ l A B} {NN : [Γ ||-Bool A ≅ B]} : [Γ ||-<l> tTrue : _ | LRBool_ l NN].
Proof.
  assert [|-Γ] by (pose (LRBool_ l NN); escape; gtyping).
  exists tTrue tTrue.
  1-3: gtyping.
  constructor.
Defined.

Lemma trueRed {Γ l} (wfΓ : [|-Γ]) : [Γ ||-<l> tTrue : _ | boolRed (l:=l) wfΓ].
Proof.
  eapply Wpack_return, SirrLR, StrueRed.
  Unshelve.
  3: eapply boolRedTy.
  all: tea.
Qed.

Lemma SfalseRed {Γ l A B} {NN : [Γ ||-Bool A ≅ B]} : [Γ ||-<l> tFalse : _ | LRBool_ l NN].
Proof.
  assert [|-Γ] by (pose (LRBool_ l NN); escape; gtyping).
  exists tFalse tFalse.
  1-3: gtyping.
  constructor.
Defined.

Lemma falseRed {Γ l} (wfΓ : [|-Γ]) : [Γ ||-<l> tFalse : _ | boolRed (l:=l) wfΓ].
Proof.
  eapply Wpack_return, SirrLR, SfalseRed.
  Unshelve.
  3: eapply boolRedTy.
  all: tea.
Qed.

Lemma Sbool_to_termRed {Γ l A B b} {NN : [Γ ||-Bool A ≅ B]} : [Γ ||-S<l> bool_to_term b : _ | LRBool_ l NN].
Proof.
  destruct b.
  - eapply StrueRed.
  - eapply SfalseRed.
Qed.

Lemma bool_to_termRed {Γ l b} (wfΓ : [|-Γ]) : [Γ ||-<l> bool_to_term b : _ | boolRed (l:=l) wfΓ].
Proof.
  destruct b.
  - eapply trueRed.
  - eapply falseRed.
Qed.

Lemma liftSubst_singleSubst_eq {t u v: term} : t[u]⇑[v..] = t[u[v..]..].
Proof. now bsimpl. Qed.

Generalizable All Variables.
Section SBoolElimRedEq.
  Context `(pPQ : PolyRed Γ l tBool tBool P Q).
  Let  wfΓ : [|- Γ] := wfc_PolyRed pPQ.
  Let NB : [Γ ||-Bool tBool ≅ tBool] := boolRedTy wfΓ.
  Let RB := LRBool_ l NB.

  Let RPQt : [Γ ||-< l > P[tTrue..] ≅ Q[tTrue..]] :=
    PolyRedNow pPQ (irrLR _ _ _ _ (trueRed (l:=l) wfΓ)).
  Let RPQf : [Γ ||-< l > P[tFalse..] ≅ Q[tFalse..]] :=
    PolyRedNow pPQ (irrLR _ _ _ _ (falseRed (l:=l) wfΓ)).

  Context `(Rht : [Γ ||-<l> ht ≅ ht' : _ | RPQt])
    `(Rhf : [Γ ||-<l> hf ≅ hf' : _ | RPQf]).

  Let RPQ := PolyRedRed pPQ.
  Let pP := lrefl pPQ.

(*   Context {Γ l P Q ht ht' hf hf'}
    (NN : [Γ ||-Bool tBool ≅ tBool])
    (RN := LRBool_ l NN)
    (WtP : [Γ ,, tBool |- P])
    (WtQ : [Γ ,, tBool |- Q])
    (eqPQ : [Γ,, tBool |- P ≅ Q])
    (RPQext : forall n n' (Rn : [Γ ||-S<l> n ≅ n' : _ | RN]),
      [Γ ||-<l> P[n..] ≅ Q[n'..]])
    (RPQt := RPQext _ _ StrueRed)
    (RPQf := RPQext _ _ SfalseRed)
    (Rht : [Γ ||-<l> ht ≅ ht' : _ | RPQt])
    (Rhf : [Γ ||-<l> hf ≅ hf' : _ | RPQf]).

  Let RPext : forall n n' (Rn : [Γ ||-S<l> n ≅ n' : _ | RN]),
      [Γ ||-<l> P[n..] ≅ P[n'..]].
  Proof.
    intros; etransitivity; [|symmetry];  eapply RPQext; tea; now eapply urefl.
  Qed. *)

  Lemma SboolElimRedEqAux :
    forall `(Rnn' : BoolPropEq Γ n n') (RP : [Γ ||-<l> P[n..] ≅ Q[n'..]]),
      [Γ ||-<l> tBoolElim P ht hf n ≅ tBoolElim Q ht' hf' n' : _ | RP ].
  Proof.
    intros ???.
    destruct Rnn'.
    - intros; eapply redSubstTmEq.
      + eapply irrLR, Rht.
      + escape; eapply redtm_boolElimTrue; tea.
      + escape; eapply redtm_boolElimTrue; tea.
        1,2: now eapply ty_conv.
    - intros; eapply redSubstTmEq.
      + eapply irrLR, Rhf.
      + escape; eapply redtm_boolElimFalse; tea.
      + escape; eapply redtm_boolElimFalse; tea.
        1,2: now eapply ty_conv.
    - intros RP.
      pose proof (SneNfTermEq RB r).
      escape.
      eapply irrLR.
      eapply neNfTermEq; constructor.
      + now eapply ty_boolElim.
      + eapply ty_conv.
        eapply ty_boolElim; tea.
        * now eapply ty_conv.
        * now eapply ty_conv.
        * now symmetry.
      + destruct r; now eapply convneu_boolElim.
      Unshelve.
      2: now eapply lrefl.
  Qed.

  Lemma SboolElimRedEq :
    (forall n n' (Rnn' : [Γ ||-S<l> n ≅ n' : _ | RB]),
      [Γ ||-<l> tBoolElim P ht hf n ≅ tBoolElim Q ht' hf' n' : _  | PolyRedNow pPQ (Wpack_return' Rnn') ]).
  Proof.
    intros ???.
    pose proof (redTmFwd' Rnn') as [].
    depelim Rnn'; eapply redSubstTmEq; cycle 1.
    + escape; eapply redtm_boolelim; tea; gen_typing.
    + escape; eapply redtm_boolelim; tea; gen_typing.
    + unshelve eapply irrLRConv, SboolElimRedEqAux, prop.
      - eapply (PolyRedNow pPQ), Wpack_return'; tea.
      - eapply (PolyRedNow pP), Wpack_return'; now symmetry.
  Qed.

End SBoolElimRedEq.

Section BoolElimRedEq.
  Context `(pPQ : PolyRed Γ l tBool tBool P Q).
  Let  wfΓ : [|- Γ] := wfc_PolyRed pPQ.

  Let RPQt : [Γ ||-< l > P[tTrue..] ≅ Q[tTrue..]] :=
    PolyRedNow pPQ (irrLR _ _ _ _ (trueRed (l:=l) wfΓ)).
  Let RPQf : [Γ ||-< l > P[tFalse..] ≅ Q[tFalse..]] :=
    PolyRedNow pPQ (irrLR _ _ _ _ (falseRed (l:=l) wfΓ)).

  Context `(Rht : [Γ ||-<l> ht ≅ ht' : _ | RPQt])
    `(Rhf : [Γ ||-<l> hf ≅ hf' : _ | RPQf]).

  Let RPQ := PolyRedRed pPQ.
  Let pP := lrefl pPQ.

  Let pPQnow `(Rdd' : [Γ ||-< l > d ≅ d' : _ | boolRed (l:=l) wfΓ]) :
    [Γ ||-< l > P[d..] ≅ Q[d'..]] :=
    PolyRedNow pPQ (irrLR _ _ _ _ Rdd').

  Lemma boolElimRedEq `(Rnn' : [Γ ||-<l> n ≅ n' : _ | boolRed wfΓ]):
      [Γ ||-<l> tBoolElim P ht hf n ≅ tBoolElim Q ht' hf' n' : _ | pPQnow Rnn' ].
  Proof.
    eapply (dSplit_bind Rnn').
    intros Δ wfΔ ρ oRN oRnn'.
    unshelve eapply Wpackrefold; tea.
    rewrite <- 2wk_boolElim.
    unshelve eapply irrLREq, SboolElimRedEq.
    + eapply (wkPolyRed _ wfΔ pPQ).
    + now unshelve eapply SirrLR, Rnn'.
    + now rewrite <- subst_ren_wk_up.
    + unshelve eapply irrLREq, wkLR, Rht; tea.
      now erewrite subst_ren_wk_up.
    + unshelve eapply irrLREq, wkLR, Rhf; tea.
      now erewrite subst_ren_wk_up.
  Qed.

End BoolElimRedEq.






End Bool.
