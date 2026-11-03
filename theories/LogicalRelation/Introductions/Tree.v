
From LogRel Require Import Utils Syntax.All GenericTyping Monad LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe SimpleArr Application Nat Bool Pi Lambda.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Tree.
Context `{GenericTypingProperties}.

Set Printing Primitive Projection Parameters.

Lemma treeRedTy {Γ} : [|- Γ] -> [Γ ||-Tree tTree ≅ tTree].
Proof.
  constructor; eapply redtywf_refl; gen_typing.
Qed.

Definition StreeRed {Γ l} (wfΓ : [|- Γ]) : [Γ ||-S<l> tTree] :=
  LRTree_ l (treeRedTy wfΓ).

Definition treeRed {Γ l} (wfΓ : [|- Γ]) : [Γ ||-<l> tTree] :=
  WAd_return (StreeRed wfΓ).


Lemma treeURedTm {Δ} (wfΔ : [|-Δ]) : URedTm zero Δ tTree.
Proof.
  exists tTree; [| constructor].
  eapply redtmwf_refl; gen_typing.
Defined.

Lemma treeTermRed {Δ} (wfΔ : [|-Δ]) : [Δ ||-<one> tTree : U | LRU_ (redUOneCtx wfΔ)].
Proof.
  unshelve econstructor; try now eapply treeURedTm.
  1: cbn; gtyping.
  eapply redTyRecBwd; now eapply StreeRed.
Defined.

Lemma SleafRed {Γ l A A' B B' n n'} {NN : [Γ ||-Nat A ≅ A' ]} {NT : [Γ ||-Tree B ≅ B']} : [Γ ||-<l> n ≅ n' : _ | LRNat_ l NN] ->
  [Γ ||-S<l> tLeaf n ≅ tLeaf n' : _ | LRTree_ l NT].
Proof.
  assert [|-Γ] by (pose (LRTree_ l NT); escape; gtyping).
  intros Rn. inversion Rn; subst. escape.
  eapply (Build_TreeRedTmEq (tLeaf n) (tLeaf n')).
  1,2: eapply redtmwf_refl; eapply ty_leaf; gen_typing.
  + destruct redL, redR.
    eapply convtm_leaf; eapply convtm_exp; tea;
    [eapply wft_term|eapply convty_term]; gtyping.
  + now constructor.
Defined.

Lemma leafRed {Γ l n n'} (wfΓ : [|-Γ]) :
  [Γ ||-< l > n ≅ n' : _ | natRed (l:=l) wfΓ] ->
  [Γ ||-< l > tLeaf n ≅ tLeaf n' : _ | treeRed (l:=l) wfΓ].
Proof.
  intros Rn.
  eapply (dSplit_bind_return Rn).
  intros ??? onatRed oRn oir. cbn.
  unshelve now eapply SirrLR, SleafRed, SirrLR, Rn.
  4: eapply natRedTy.
  4: eapply treeRedTy.
  all: tea.
Defined.

Lemma SnodeRed {Γ l A A' B B' n n' tl tl' tr tr'}
  {NN : [Γ ||-Nat A ≅ A']} {NT : [Γ ||-Tree B ≅ B']} :
  [Γ ||-S<l> n ≅ n' : _ |LRNat_ l NN] ->
  [Γ ||-S<l> tl ≅ tl' : _ |LRTree_ l NT] ->
  [Γ ||-S<l> tr ≅ tr' : _ |LRTree_ l NT] ->
  [Γ ||-S<l> tNode n tl tr ≅ tNode n' tl' tr' : _ |LRTree_ l NT].
Proof.
  assert [|-Γ] by (pose (LRTree_ l NT); escape; gtyping).
  intros Rn Rtl Rtr; inversion Rn; inversion Rtl; inversion Rtr; subst.
  escape; econstructor.
  1,2: eapply redtmwf_refl; eapply ty_node; gen_typing.
  + destruct redL, redR, redL0, redR0, redL1, redR1.
    eapply convtm_node; eapply convtm_exp; tea;
    first [eapply wft_term| eapply convty_term]; gtyping.
  + now constructor.
Defined.

Lemma nodeRed {Γ l n n' tl tl' tr tr'} (wfΓ : [|-Γ]) :
  [Γ ||-< l > n ≅ n' : _ | natRed (l:=l) wfΓ] ->
  [Γ ||-< l > tl ≅ tl' : _ | treeRed (l:=l) wfΓ] ->
  [Γ ||-< l > tr ≅ tr' : _ | treeRed (l:=l) wfΓ] ->
  [Γ ||-< l > tNode n tl tr ≅ tNode n' tl' tr' : _ | treeRed (l:=l) wfΓ].
Proof.
  intros Rn Rtl Rtr.
  eapply (dSplit_bind Rn).
  intros ??? onatRed oRn.
  unshelve eapply Wpackrefold; tea.
  eapply (Split_wk_bind Rtl wfΔ ρ).
  intros ??? oRtl.
  unshelve eapply Wpackrefold; tea.
  eapply (dSplit_wk_bind_return Rtr wfΞ (ρΞ ∘w ρ)).
  intros Ω wfΩ ρΩ otree oRtr oirr.
  rewrite 4 wk_comp_ren_on.
  unshelve eapply SirrLR, SnodeRed; refold.
  5: now eapply natRedTy.
  3: now eapply treeRedTy.
  tea.
  + unshelve eapply SirrLR, Rn; tea.
    1,2: now eapply overtree_PSh.
  + unshelve eapply SirrLR, Rtl; tea;
      rewrite wk_comp_assoc; tea.
    now eapply overtree_PSh.
  + unshelve eapply SirrLR, Rtr; tea;
      rewrite wk_comp_assoc; tea.
Qed.

Lemma elimLeafHypTy_subst {Γ Δ P} (σ : substitution) :
  elimLeafHypTy' Γ P[up_subst σ] = (elimLeafHypTy' Δ P)[σ].
Proof.
  rewrite <- subst_prod. f_equal.
  rewrite subst_ren_subst_up. f_equal.
  rewrite 2up_wk1_ren_on. now bsimpl.
Qed.


(* Lemma liftSubst_can {t u} : t[u]⇑ = t⟨upRen_term_term ↑⟩[u..].
Proof.
  rewrite <- up_single_subst.
  f_equal.
  rewrite rinstInst'_term.
  now bsimpl.
Qed. *)

(* Lemma up_shift_up_eq t σ : t⟨upRen_term_term ↑⟩[up_term_term (up_term_term σ)] = t[up_term_term σ]⟨upRen_term_term ↑⟩.
Proof.
  now bsimpl.
Qed.

Lemma up_shift_one_eq t a : t⟨upRen_term_term ↑⟩[up_term_term a..] = t.
Proof.
  now bsimpl.
Qed. *)

Lemma wk1_irr {Γ Δ A B t u} : t = u :> term -> t⟨@wk1 Γ A⟩ = u⟨@wk1 Δ B⟩.
Proof. intros <-. now rewrite 2wk1_ren_on. Qed.

Lemma elimNodeHypTyCod_subst {Γ Δ P} σ (σ' := up_subst (up_subst (up_subst σ))):
  elimNodeHypTyCod Δ P[up_subst σ'] = (elimNodeHypTyCod Γ P)[σ'].
Proof.
  unfold elimNodeHypTyCod.
  erewrite <- 2(subst_arr' (Δ:= (((Δ,, tNat),, tTree),, tTree))).
  f_equal.
  { now rewrite subst_ren_subst_up. }
  eapply wk1_irr.
  f_equal.
  { now rewrite subst_ren_subst_up. }
  eapply wk1_irr.
  { now rewrite subst_ren_subst_up. }
Qed.

Lemma elimNodeHypTy_subst {Γ Δ P} σ :
  elimNodeHypTy' Δ P[up_subst σ] = (elimNodeHypTy' Γ P)[σ].
Proof.
  unfold elimNodeHypTy'.
  rewrite <- 3subst_prod. f_equal. f_equal. f_equal.
  rewrite <- (elimNodeHypTyCod_subst (Δ:=Δ)).
  f_equal.
  now repeat erewrite subst_ren_wk, eq_upwk, up_subst_wk1.
Qed.
(* 
Lemma liftSubst_singleSubst_eq {t u v: term} : t[u]⇑[v..] = t[u[v..]..].
Proof. now bsimpl. Qed. *)

Lemma elimNodeHypTyCod_subst_terms_aux t n tl tr :
  t[up_subst (up_subst (to_subst n..))][up_subst (to_subst tl..)][to_subst tr..] = t[to_subst (tr .: (tl .: n..))].
Proof.
  rewrite ! subst_comp_on.
  eapply subst_subst_eq; [|reflexivity].
  constructor.
  2: reflexivity.
  cbn. now bsimpl.
Qed.

Lemma elimNodeHypTyCod_subst_terms_aux' {Γ P n tl tr } :
  P⟨wk_up tTree (@wk1 Γ tNat)⟩⟨wk_up tTree (@wk1 (Γ,,tNat) tTree)⟩⟨wk_up tTree (@wk1 (Γ,,tNat,,tTree) tTree)⟩[up_term_term (tr .: (tl .: n..))] = P.
Proof. rewrite !up_wk1_ren_on. bsimpl. cbn. now bsimpl. Qed.

Lemma elimNodeHypTyCod_subst_terms {Γ P n tl tr } :
  (elimNodeHypTyCod Γ 
    P⟨wk_up tTree (@wk1 Γ tNat)⟩⟨wk_up tTree (@wk1 (Γ,,tNat) tTree)⟩⟨wk_up tTree (@wk1 (Γ,,tNat,,tTree) tTree)⟩)[tr .: (tl .: n..)] =
  arr' Γ P[tl..] (arr' Γ P[tr..] P[(tNode n tl tr)..]).
Proof.
  rewrite to_subst_sound.
  unfold elimNodeHypTyCod.
  erewrite <- (subst_arr' (Δ:=Γ)).
  eapply (f_equal2 tProd).
  { rewrite subst_ren_subst_up. f_equal.
    now rewrite <- up_to_subst, <- to_subst_sound, elimNodeHypTyCod_subst_terms_aux'. }
  erewrite <- (subst_arr' (Δ:=Γ)).
  eapply wk1_irr, (f_equal2 tProd).
  { rewrite subst_ren_subst_up. f_equal.
    now rewrite <- up_to_subst, <- to_subst_sound, elimNodeHypTyCod_subst_terms_aux'. }
  eapply wk1_irr.
  { rewrite subst_ren_subst_up. f_equal.
    now rewrite <- up_to_subst, <- to_subst_sound, elimNodeHypTyCod_subst_terms_aux'. }
Qed.

Generalizable All Variables.
Definition preleaf Γ P := P⟨wk_up tTree (@wk1 Γ tNat)⟩[(tLeaf (tRel 0))..].
Lemma preleaf_wk_up `(ρ : Δ ≤ Γ) P :
  (preleaf Γ P)⟨wk_up tNat ρ⟩ = preleaf Δ P⟨wk_up tTree ρ⟩.
Proof.
  unfold preleaf.
  now erewrite subst_ren_wk_up, <-! up_wk_up_wk1.
Qed.
Lemma preleaf_spec Γ P a : (preleaf Γ P)[a..] = P[(tLeaf a)..].
Proof.
  unfold preleaf.
  now rewrite to_subst_sound,
    ! subst_ren_subst_up, ! wk_subst_comp_on with (ρ:= wk_up _ (wk1 _)),
    ! wk_up_subst, wk1_tail, tail_scons, up_subst_id, <- subst_id_on.
Qed.

Lemma PolyRedpreleaf `(pPQ : PolyRed Γ l tTree tTree P Q) :
  PolyRed Γ l tNat tNat (preleaf Γ P) (preleaf Γ Q).
Proof.
  assert (wfΓ : [|-Γ]) by now eapply wfc_PolyRed.
  unshelve econstructor.
  - now eapply natRed.
  - intros ??????.
    rewrite ! preleaf_wk_up, ! preleaf_spec.
    now unshelve eapply pPQ, irrLR, leafRed, irrLR, Rab.
Qed.

Lemma inner_subst_ren_wk_up A n `(ρ : Δ ≤ Γ) : (to_subst n..)⟨ρ⟩ =s (to_subst (n⟨ρ⟩..)) ∘r (wk_up A ρ) .
Proof.
  constructor.
  2: reflexivity.
  intros []; reflexivity.
Qed.
Lemma up_subst_ren_wk_up t A B `(ρ : Δ ≤ Γ) n : t[(up_subst (to_subst n..))]⟨wk_up A ρ⟩ =
  t⟨wk_up A (wk_up B ρ)⟩[up_subst (to_subst n⟨ρ⟩..)].
Proof.
  now rewrite subst_ren_wk, ! eq_upwk, inner_subst_ren_wk_up,
    <- ! wk_up_subst, <- wk_subst_comp_on.
Qed.
Lemma up2_subst_ren_wk_up t A B C `(ρ : Δ ≤ Γ) n : t[(up_subst (up_subst (to_subst n..)))]⟨wk_up A (wk_up B ρ)⟩ =
  t⟨wk_up A (wk_up B (wk_up C ρ))⟩[up_subst (up_subst (to_subst n⟨ρ⟩..))].
Proof.
  now rewrite subst_ren_wk, ! eq_upwk, inner_subst_ren_wk_up,
    <- ! wk_up_subst, <- wk_subst_comp_on.
Qed.


Lemma Prod3Red `(wfΓ : [|-Γ]) l P Q :
  (forall Δ (wfΔ : [|-Δ]) (ρ : Δ ≤ Γ) `([ _ ||-< l > n ≅ n' : _ | natRed (l:=l) wfΔ])
      `([ _ ||-< l > dl ≅ dl' : _ | treeRed (l:=l) wfΔ])
      `([ _ ||-< l > dr ≅ dr' : _ | treeRed (l:=l) wfΔ]),
      [ Δ ||-< l > P⟨wk_up tTree (wk_up tTree (wk_up tNat ρ))⟩[dr .: (dl .: n ..)] ≅
        Q⟨wk_up tTree (wk_up tTree (wk_up tNat ρ))⟩[dr' .: (dl' .: n' ..)]]) ->
    [Γ ||-< l > tProd tNat (tProd tTree (tProd tTree P)) ≅
      tProd tNat (tProd tTree (tProd tTree Q))].
Proof.
  intros pPQ.
  eapply PolyRedProd.
  unshelve econstructor.
  { now eapply natRed. }
  intros Δ wfΔ ρΔ n n' Rnn'.
  rewrite <- ! wk_prod, ! to_subst_sound, <- ! subst_prod.
  change tTree⟨_⟩[_] with tTree.
  eapply PolyRedProd.
  unshelve econstructor.
  { now eapply treeRed. }
  intros Ξ wfΞ ρΞ dl dl' Rdldl'.
  rewrite <- ! wk_prod, ! to_subst_sound, <- ! subst_prod.
  change tTree⟨_⟩[_] with tTree.
  eapply PolyRedProd.
  unshelve econstructor.
  { now eapply treeRed. }
  intros Ω wfΩ ρΩ dr dr' Rdrdr'.
  rewrite ! up_subst_ren_wk_up with (B:= tTree),
    ! up2_subst_ren_wk_up with (C:= tNat).
  rewrite ! to_subst_sound, ! elimNodeHypTyCod_subst_terms_aux, <- ! to_subst_sound.
  replace P⟨_⟩⟨_⟩⟨_⟩
    with P⟨wk_up tTree (wk_up tTree (wk_up tNat ((ρΩ ∘w ρΞ) ∘w ρΔ)))⟩.
  replace Q⟨_⟩⟨_⟩⟨_⟩
    with Q⟨wk_up tTree (wk_up tTree (wk_up tNat ((ρΩ ∘w ρΞ) ∘w ρΔ)))⟩.
  2,3: now rewrite ! wk_comp_ren_on.
  unshelve eapply pPQ; tea.
  - rewrite ! wk_comp_ren_on.
    now unshelve eapply irrLREq, wkLR, Rnn'.
  - now unshelve eapply irrLREq, wkLR, Rdldl'.
  - eapply irrLR, Rdrdr'.
Qed.

Lemma elimLeafHypTyRed `(pPQ : PolyRed Γ l tTree tTree P Q) :
  [Γ ||-<l> elimLeafHypTy' Γ P ≅ elimLeafHypTy' Γ Q].
Proof.
  eapply PolyRedProd.
  unshelve eapply PolyRedpreleaf, pPQ.
Qed.

(* Lemma LRExtElimNodeHypTyCod `{wfΓ : [|-Γ]} `(RT : [Γ ||-< l > tTree ≅ tTree]) `(ePQ : LRExt RT P Q)
  `([Γ ||-< l > n ≅ n' : _ | natRed (l:=l) wfΓ])
  `([ _ ||-< l > dl ≅ dl' : _ | treeRed (l:=l) wfΓ])
  `([ _ ||-< l > dr ≅ dr' : _ | treeRed (l:=l) wfΓ]) :
  [Γ ||-< l > (elimNodeHypTyCod Γ P⟨wk_up tTree (@wk1 Γ tNat)⟩⟨wk_up tTree (@wk1 (Γ,,tNat) tTree)⟩
    ⟨wk_up tTree (@wk1 (Γ,,tNat,,tTree) tTree)⟩)[dr .: (dl .: n..)] ≅
    (elimNodeHypTyCod Γ P⟨wk_up tTree (@wk1 Γ tNat)⟩⟨wk_up tTree (@wk1 (Γ,,tNat) tTree)⟩
    ⟨wk_up tTree (@wk1 (Γ,,tNat,,tTree) tTree)⟩)[dr' .: (dl' .: n'..)]].
Proof.
  rewrite ! elimNodeHypTyCod_subst_terms. *)

Lemma elimNodeHypTyRed `(pPQ : PolyRed Γ l tTree tTree P Q) :
  [Γ ||-<l> elimNodeHypTy' Γ P ≅ elimNodeHypTy' Γ Q].
Proof.
  eassert ([|-Γ]) as wfΓ by now eapply wfc_PolyRed.
  unfold elimNodeHypTy'.
  eapply Prod3Red; tea.
  intros * Rnn' * Rdldl' * Rdrdr'.
  rewrite <- ! wk_elimNodeHypTyCod, <- ! (up_wk_up_wk1 (A:=tTree)).
  rewrite ! elimNodeHypTyCod_subst_terms.
  eapply ArrRedTy, ArrRedTy.
  + unshelve eapply pPQ, irrLR, Rdldl'; tea.
  + unshelve eapply pPQ, irrLR, Rdrdr'; tea.
  + unshelve eapply pPQ, irrLR, nodeRed, irrLR, Rdrdr'; tea.
Qed.


  Lemma treeElimNodeRed_aux `(pPQ : PolyRed Γ l tTree tTree P Q)
   `(Rhlhl' : [Γ ||-<l> hl ≅ hl' : _ | elimLeafHypTyRed pPQ])
    `(Rhnhn' : [Γ ||-<l> hn ≅ hn' : _ | elimNodeHypTyRed pPQ ])
    `(Rnn' : [Γ ||-<l> n ≅ n' : _ | natRed wfΓ])
    `(Rdldl' : [Γ ||-< l > dl ≅ dl' : _ | treeRed wfΓ])
    `(Rdrdr' : [Γ ||-< l > dr ≅ dr' : _ | treeRed wfΓ])
    `(Rihl : [Γ ||-< l > tTreeElim P hl hn dl ≅ tTreeElim Q hl' hn' dl' : _ | PolyRedNow pPQ (irrLR _ _ _ _ Rdldl')])
    `(Rihr : [Γ ||-< l > tTreeElim P hl hn dr ≅ tTreeElim Q hl' hn' dr' : _ | PolyRedNow pPQ (irrLR _ _ _ _ Rdrdr')]) :
      [Γ ||-<l> tApp (tApp (tApp (tApp (tApp hn n) dl) dr) (tTreeElim P hl hn dl)) (tTreeElim P hl hn dr) ≅
        tApp (tApp (tApp (tApp (tApp hn' n') dl') dr') (tTreeElim Q hl' hn' dl')) (tTreeElim Q hl' hn' dr') :
        _ | PolyRedNow pPQ (irrLR _ _ _ _ (nodeRed (l:=l) wfΓ Rnn' Rdldl' Rdrdr'))].
  Proof.
    assert (RPQdr : [Γ ||-< l > P[dr..] ≅ Q[dr'..]]) by now eapply (PolyRedNow pPQ), irrLR, Rdrdr'.
    assert (RPdl : [Γ ||-< l > P[dl..] ≅ Q[dl'..]]) by now eapply (PolyRedNow pPQ), irrLR, Rdldl'.
    assert (RPnode : [Γ ||-< l > P[(tNode n dl dr)..] ≅ Q[(tNode n' dl' dr')..]])
      by now eapply (PolyRedNow pPQ), irrLR, nodeRed.
    unshelve eapply simple_appcongTerm, Rihr.
    1: eapply ArrRedTy; tea.
    unshelve eapply simple_appcongTerm, Rihl.
    1: eapply ArrRedTy, ArrRedTy; tea.
    pose proof (Rapp1hn := appcongTerm' _ Rhnhn' Rnn').
    change (tProd ?X ?Y)[?σ] with (tProd X[σ] Y[up_term_term σ]) in Rapp1hn.
    pose proof (Rapp2hn := appcongTerm' _ Rapp1hn Rdldl').
    do 2 change (tProd ?X ?Y)[?σ] with (tProd X[σ] Y[up_term_term σ]) in Rapp2hn.
    pose proof (Rapp3hn := appcongTerm' _ Rapp2hn Rdrdr').
    eapply irrLREq, Rapp3hn.
    rewrite ! to_subst_sound, ! up_to_subst.
    rewrite elimNodeHypTyCod_subst_terms_aux.
    rewrite <- ! to_subst_sound.
    eapply elimNodeHypTyCod_subst_terms.
  Qed.

Section STreeElimRedEq.
  Context `(pPQ : PolyRed Γ l tTree tTree P Q).
  Let wfΓ := wfc_PolyRed pPQ.
  Let NT : [Γ ||-Tree tTree ≅ tTree] := treeRedTy wfΓ.
  Let RT := LRTree_ l NT.

  Let RPQl : [Γ ||-<l> elimLeafHypTy' Γ P ≅ elimLeafHypTy' Γ Q] :=
    elimLeafHypTyRed pPQ.

  Let RPQn : [Γ ||-<l> elimNodeHypTy' Γ P ≅ elimNodeHypTy' Γ Q] :=
    elimNodeHypTyRed pPQ.

  Context `(Rhl : [Γ ||-<l> hl ≅ hl' : _ | RPQl])
    `(Rhn : [Γ ||-<l> hn ≅ hn' : _ | RPQn ]).


  Let WtP : [Γ ,, tTree |- P].
  Proof. now eapply escapeSplit, PolyRedRed, pPQ. Qed.
  Let WtQ : [Γ ,, tTree |- Q].
  Proof. now eapply escapeSplitTy, PolyRedRed, pPQ. Qed.

  Let pP : PolyRed Γ l tTree tTree P P.
  Proof. now eapply lrefl. Qed.

  Let pPQnow `(Rdd' : [Γ ||-S< l > d ≅ d' : _ | RT]) : [Γ ||-< l > P[d..] ≅ Q[d'..]].
  Proof.
    unshelve eapply PolyRedNow, Wpack_return', Rdd'.
    2: tea.
  Qed.

(*   Let RPext : forall n n' (Rn : [Γ ||-S<l> n ≅ n' : _ | RT]),
      [Γ ||-<l> P[n..] ≅ P[n'..]].
  Proof.
    intros; etransitivity; [|symmetry];  eapply RPQext; tea; now eapply urefl.
  Qed.
 *)
(*   Lemma redΠcod Γ F F' G G'  *)


  Lemma StreeElimRedEq :
    (forall t t' (Rt : [Γ ||-S<l> t ≅ t' : _ | RT]),
      [Γ ||-<l> tTreeElim P hl hn t ≅ tTreeElim Q hl' hn' t' : _ |  PolyRedNow pPQ (Wpack_return' Rt) ]).
  Proof.
(*     eassert ([|-Γ]) as wfΓ by (escape; gtyping). *)
    intros t t' Rt.
    set (RPt := PolyRedNow _ _); clearbody RPt.
    induction Rt as [ ??????? prop ih| | ??????? Rtl ihl Rtr ihr| ].
    - set (Rtu := Build_TreeRedTmEq _ _ redL redR eq prop : [Γ ||-S<l> t ≅ u : _ | RT]).
      pose proof (redTmFwd' Rtu) as []; eapply redSubstTmEq.
      + symmetry in e.
        unshelve eapply irrLRConv, ih.
        * now eapply (PolyRedNow pPQ), Wpack_return'.
        * now eapply (PolyRedNow pP), Wpack_return'.
      + escape; eapply redtm_treeelim; tea; gtyping.
      + escape; eapply redtm_treeelim; tea; [..| gtyping].
        1,2: now eapply ty_conv.
    - change [Γ ||-S<l> n ≅ n' : _ | LRNat_ l (natRedTy wfΓ)] in Rn.
      change ?P⟨_⟩[_] with (preleaf Γ P) in Rhl.
      intros; eapply redSubstTmEq; cycle 1.
      + escape; eapply redtm_treeElimLeaf; tea.
      + escape; eapply redtm_treeElimLeaf; tea.
        1,2: now eapply ty_conv.
      + eapply Wpack_return in Rn as WRn.
        unshelve (eapply irrLREq, appcongTerm, WRn; tea).
        all: now rewrite ! preleaf_spec.
    - change [Γ ||-S<l> n ≅ n' : _ | LRNat_ l (natRedTy wfΓ)] in Rn.
      change [Γ ||-S<l> tl ≅ tl' : _ | RT] in Rtl.
      change [Γ ||-S<l> tr ≅ tr' : _ | RT] in Rtr.
      intros; eapply redSubstTmEq; cycle 1.
      + escape; eapply redtm_treeElimNode; tea.
      + escape; eapply redtm_treeElimNode; tea.
        1,2: now eapply ty_conv.
      + (unshelve now eapply irrLR, treeElimNodeRed_aux); tea;
          now eapply Wpack_return'.
    - epose proof (SneNfTermEq RT r).
      escape.
      eapply irrLR.
      eapply neNfTermEq; constructor.
      + now eapply ty_treeElim.
      + eapply ty_conv.
        eapply ty_treeElim; tea.
        * now eapply ty_conv.
        * now eapply ty_conv.
        * now symmetry.
      + destruct r; eapply convneu_treeElim; tea.
        eapply escapeSplitTy, PolyRedRed; tea.
      Unshelve.
      2: now eapply lrefl.
  Qed.

End STreeElimRedEq.

Section TreeElimRedEq.
  Context `(pPQ : PolyRed Γ l tTree tTree P Q).
  Let  wfΓ : [|- Γ] := wfc_PolyRed pPQ.

  Let RPQl : [Γ ||-<l> elimLeafHypTy' Γ P ≅ elimLeafHypTy' Γ Q] :=
    elimLeafHypTyRed pPQ.
  Let RPQn : [Γ ||-<l> elimNodeHypTy' Γ P ≅ elimNodeHypTy' Γ Q] :=
    elimNodeHypTyRed pPQ.

  Context `(Rhl : [Γ ||-<l> hl ≅ hl' : _ | RPQl])
    `(Rhn : [Γ ||-<l> hn ≅ hn' : _ | RPQn ]).

  Let pPQnow `(Rdd' : [Γ ||-< l > d ≅ d' : _ | treeRed (l:=l) wfΓ]) :
    [Γ ||-< l > P[d..] ≅ Q[d'..]] :=
    PolyRedNow pPQ (irrLR _ _ _ _ Rdd').
  Let pP : PolyRed Γ l tTree tTree P P := lrefl pPQ.

  Lemma treeElimRedEq `(Rd : [Γ ||-<l> d ≅ d' : _ | treeRed wfΓ]):
      [Γ ||-<l> tTreeElim P hl hn d ≅ tTreeElim Q hl' hn' d' : _ | pPQnow Rd].
  Proof.
    eapply (dSplit_bind Rd).
    intros Δ wfΔ ρ oRT oRd.
    unshelve eapply Wpackrefold; tea.
    rewrite <- 2wk_treeElim.
    unshelve eapply irrLREq, StreeElimRedEq.
    + eapply (wkPolyRed _ wfΔ pPQ).
    + now unshelve eapply SirrLR, Rd.
    + now rewrite <- subst_ren_wk_up.
    + unshelve eapply irrLREq, wkLR, Rhl; tea.
      symmetry; eapply wk_elimLeafHypTy'.
    + unshelve eapply irrLREq, wkLRTm, Rhn; tea.
      now rewrite wk_elimNodeHypTy'.
  Qed.
  Let RP : [Γ,,tTree ||-< l > P ≅ Q ].
  Proof. now eapply PolyRedRed, pPQ. Qed.

  Lemma treeElimLeafRed `(Rn : [Γ ||-<l> n ≅ n' : _ | natRed wfΓ]) :
      [Γ ||-<l> tTreeElim P hl hn (tLeaf n) ≅ tApp hl n : _ | pPQnow (leafRed wfΓ Rn)].
  Proof.
    eapply redSubstLeftTmEq, redtm_treeElimLeaf; [ | escape; tea ..].
    unshelve eapply irrLREq, appcongTerm, lrefl, Rn; cycle 5.
    - now rewrite <- (preleaf_spec Γ).
    - eapply lrefl, Rhl.
    - change _⟨_⟩[_] with (preleaf Γ Q).
      eapply (PolyRedNow (PolyRedpreleaf pPQ)), lrefl, irrLR, Rn.
  Qed.

End TreeElimRedEq.


Section TreeElimNodeRed.
  Context `(pPQ : PolyRed Γ l tTree tTree P Q).
  Let wfΓ := wfc_PolyRed pPQ.

  Let RPQl : [Γ ||-<l> elimLeafHypTy' Γ P ≅ elimLeafHypTy' Γ Q] :=
    elimLeafHypTyRed pPQ.
  Let RPQn : [Γ ||-<l> elimNodeHypTy' Γ P ≅ elimNodeHypTy' Γ Q] :=
    elimNodeHypTyRed pPQ.

  Context `(Rhlhl' : [Γ ||-<l> hl ≅ hl' : _ | RPQl])
    `(Rhnhn' : [Γ ||-<l> hn ≅ hn' : _ | RPQn ]).

  Let Rhl : [Γ ||-<l> hl : _ | RPQl].
  Proof. eapply lrefl, Rhlhl'. Qed.
  Let Rhn : [Γ ||-<l> hn : _ | RPQn].
  Proof. eapply lrefl, Rhnhn'. Qed.

  Let pPQnow `(Rdd' : [Γ ||-< l > d ≅ d' : _ | treeRed (l:=l) wfΓ]) :
    [Γ ||-< l > P[d..] ≅ Q[d'..]] :=
    PolyRedNow pPQ (irrLR _ _ _ _ Rdd').
  Let pP : PolyRed Γ l tTree tTree P P := lrefl pPQ.
  Let RP : [Γ,,tTree ||-< l > P ≅ Q ] := PolyRedRed pPQ.

  Lemma treeElimNodeRed `(Rnn' : [Γ ||-<l> n ≅ n' : _ | natRed wfΓ])
    `(Rdldl' : [Γ ||-< l > dl ≅ dl' : _ | treeRed wfΓ])
    `(Rdrdr' : [Γ ||-< l > dr ≅ dr' : _ | treeRed wfΓ]) :
      [Γ ||-<l> tTreeElim P hl hn (tNode n dl dr) ≅
        tApp (tApp (tApp (tApp (tApp hn' n') dl') dr') (tTreeElim Q hl' hn' dl')) (tTreeElim Q hl' hn' dr') :
        _ | PolyRedNow pPQ (irrLR _ _ _ _ (nodeRed (l:=l) wfΓ Rnn' Rdldl' Rdrdr'))].
  Proof.
    eapply redSubstLeftTmEq, redtm_treeElimNode; [ | escape; tea ..].
    unshelve eapply irrLR, treeElimNodeRed_aux; tea.
    all: unshelve eapply irrLR, treeElimRedEq; tea.
  Qed.

(*   Lemma treeElimNodeRed `(Rnn' : [Γ ||-<l> n ≅ n' : _ | natRed wfΓ])
    `(Rdldl' : [Γ ||-< l > dl ≅ dl' : _ | treeRed wfΓ])
    `(Rdrdr' : [Γ ||-< l > dr ≅ dr' : _ | treeRed wfΓ]) :
      [Γ ||-<l> tTreeElim P hl hn (tNode n dl dr) ≅
        tApp (tApp (tApp (tApp (tApp hn n) dl) dr) (tTreeElim P hl hn dl)) (tTreeElim P hl hn dr) :
        _ | PolyRedNow pP (irrLR _ _ _ _ (nodeRed (l:=l) wfΓ (lrefl Rnn') (lrefl Rdldl') (lrefl Rdrdr')))].
  Proof.
    eapply redSubstLeftTmEq, redtm_treeElimNode; [ | escape; tea ..].
    unshelve eapply irrLR, treeElimNodeRed_aux; tea.
    6-7: unshelve eapply irrLR, treeElimRedEq; tea.
    all: now eapply lrefl, irrLR.
  Qed.
 *)
End TreeElimNodeRed.

  Lemma subst_rel_O n : (tRel O)[to_subst n..] = n.
  Proof. reflexivity. Qed.
  Lemma subst_rel_S k σ Γ A : (tRel (S k))[up_subst σ] = (tRel k)[σ]⟨@wk1 Γ A⟩.
  Proof. now rewrite wk1_ren_on. Qed.

  Lemma shiftPolyRed `(RA : [Γ ||-<l> A ≅ A']) `(RB : [Γ ||-<l> B ≅ B']) :
    PolyRed Γ l A A' B⟨@wk1 Γ A⟩ B'⟨@wk1 Γ A'⟩.
  Proof.
    unshelve econstructor; tea.
    intros ??????.
    rewrite <- ! wk_up_wk1, ! shift_subst1.
    now eapply wkLR.
  Qed.



  Lemma idtermRed `(RA : [Γ ||-< l > A ≅ A']) : [Γ ||-< l > idterm A ≅ idterm A' : arr' Γ A A | ArrRedTy RA RA].
  Proof.
    eapply lamRedEq.
    econstructor.
    intros.
    eapply irrLREq, Rab.
    now rewrite <- wk_up_wk1, shift_subst1.
  Qed.

Section dEval'.
  Context `{wfΓ : [|-Γ]}
    `(Rdd' : [Γ ||-< l > d ≅ d' : _ | treeRed (l:=l) wfΓ] )
    `(Rff' : [Γ ||-< l > f ≅ f' : _ | ArrRedTy (natRed (l:=l) wfΓ) (boolRed (l:=l) wfΓ)]).

  Let dEvalNodeTyRed : [Γ ||-< l > elimNodeHypTy' Γ tNat].
  Proof.
    unshelve eapply elimNodeHypTyRed, (shiftPolyRed (treeRed _) (natRed _)); tea.
  Qed.

  Lemma dEvalNodeRed : [ _ ||-< l > dEvalNode' Γ f ≅ dEvalNode' Γ f' : elimNodeHypTy' Γ tNat | dEvalNodeTyRed].
  Proof.
    unfold dEvalNode'. unfold elimNodeHypTy'.
    change tNat⟨_⟩⟨_⟩⟨_⟩ with tNat.
    eapply lamRedEq.
    econstructor.
    intros ??? n n' Rnn'.
    set (R00 := posRed _ _ _ _ _).
    change (tProd ?X ?Y)⟨?ρ⟩[?σ] with (tProd X Y).
    rewrite ! to_subst_sound.
    repeat change (tLambda ?X ?Y)⟨?ρ⟩[?σ] with
      (tLambda X Y⟨wk_up X ρ⟩[up_subst σ]).
    change (tBoolElim _ ?v1 ?v0 (tApp ?f ?v4))⟨?ρ⟩[?σ]
      with (tBoolElim tNat v1 v0 (tApp f⟨ρ⟩[σ] v4[σ])).
    erewrite ! subst_rel_S, ! subst_rel_O.
    rewrite <- ! wk_up_wk1.
    erewrite <- ! (subst_up_wk1 (A:=tNat)),
     <- ! (subst_up_wk1 (A:=tTree)).
    rewrite <- ! to_subst_sound, ! shift_subst1.
    change tNat[_] with tNat; change tTree[_] with tTree.
    rewrite ! wk_app.
    eapply lamRedEq.
    econstructor.
    intros ??? dl dl' Rdl.
    set (R0 := posRed _ _ _ _ _); clearbody R0.
    change (tProd ?X ?Y)⟨?ρ⟩[?σ] with (tProd X Y) in R0 |-*.
    rewrite ! to_subst_sound.
    repeat change (tLambda ?X ?Y)⟨?ρ⟩[?σ] with
      (tLambda X Y⟨wk_up X ρ⟩[up_subst σ]).
    change (tBoolElim _ ?v1 ?v0 ?b)⟨?ρ⟩[?σ]
      with (tBoolElim tNat v1 v0 b⟨ρ⟩[σ]).
    rewrite <- ! wk_up_wk1.
    erewrite <- ! (subst_up_wk1 (A:=tNat)),
     <- ! (subst_up_wk1 (A:=tTree)).
    rewrite <- ! to_subst_sound, ! shift_subst1.
    change tNat[_] with tNat; change tTree[_] with tTree.
    eapply lamRedEq.
    econstructor.
    intros ??? dr dr' Rdr.
    set (R1 := posRed _ _ _ _ _); clearbody R1.
    change (elimNodeHypTyCod _ _)⟨_⟩[_]
      with (elimNodeHypTyCod Γ tNat) in R1 |-*.
    rewrite ! to_subst_sound.
    repeat change (tLambda ?X ?Y)⟨?ρ⟩[?σ] with
      (tLambda X Y⟨wk_up X ρ⟩[up_subst σ]).
    change (tBoolElim _ ?v1 ?v0 ?b)⟨?ρ⟩[?σ]
      with (tBoolElim tNat v1 v0 b⟨ρ⟩[σ]).
    rewrite <- ! wk_up_wk1.
    erewrite <- ! (subst_up_wk1 (A:=tNat)).
    rewrite <- ! to_subst_sound, ! shift_subst1.
    change tNat[_] with tNat; change tTree[_] with tTree.
    eapply lamRedEq.
    econstructor.
    intros ??? hl hl' Rhl.
    set (R2 := posRed _ _ _ _ Rhl); clearbody R2.
    change (arr' ?Γ _ _)⟨_⟩⟨_⟩[_] with (arr' Γ tNat tNat) in R2|-*.
    rewrite ! to_subst_sound.
    repeat change (tLambda ?X ?Y)⟨?ρ⟩[?σ] with
      (tLambda X Y⟨wk_up X ρ⟩[up_subst σ]).
    change (tBoolElim _ ?v1 ?v0 ?b)⟨?ρ⟩[?σ]
      with (tBoolElim tNat v1[σ] v0 b⟨ρ⟩[σ]).
    erewrite ! subst_rel_S, ! subst_rel_O.
    rewrite <- ! wk_up_wk1.
    erewrite <- ! (subst_up_wk1 (A:=tNat)).
    rewrite <- ! to_subst_sound, ! shift_subst1.
    change tNat[_] with tNat; change tTree[_] with tTree.
    eapply lamRedEq.
    econstructor.
    intros ??? hr hr' Rhr.
    set (R3 := posRed _ _ _ _ Rhr); clearbody R3.
    change tNat⟨_⟩⟨_⟩[_] with tNat in R3|-*.
    rewrite ! to_subst_sound.
    change (tBoolElim _ ?v1 ?v0 ?b)⟨?ρ⟩[?σ]
      with (tBoolElim tNat v1⟨ρ⟩[σ] v0[σ] b⟨ρ⟩[σ]).
    erewrite ! subst_rel_O.
    rewrite <- ! wk_up_wk1.
    rewrite <- ! to_subst_sound, ! shift_subst1.
    rewrite ! wk_comp_ren_on.
    unshelve eapply irrLR, (boolElimRedEq (P:=tNat) (Q:=tNat)); tea.
    + eapply (shiftPolyRed (boolRed wfΔ3) (natRed wfΔ3)).
    + unshelve eapply irrLR, (wkLRTm (A:=tBool) (B:=tBool)); tea.
      { now eapply boolRed. }
      eapply simple_appcongTerm; tea.
      change (arr' _ _ tBool) with (arr' Γ tNat tBool)⟨ρ⟩.
      (unshelve now eapply wkLRTm); tea.
    + now unshelve now eapply irrLR, (wkLRTm (A:=tNat) (B:=tNat)).
    + now eapply irrLR.
  Qed.

  Lemma dEvalRed : [Γ ||-< l > dEval' Γ d f ≅ dEval' Γ d' f' : _ | natRed (l:=l) wfΓ].
  Proof.
    unfold dEval'.
    unshelve eapply irrLR, (treeElimRedEq (P:=tNat) (Q:=tNat)); tea.
    + eapply (shiftPolyRed (treeRed wfΓ) (natRed wfΓ)).
    + eapply irrLR, Rdd'.
    + eapply irrLR, (idtermRed (natRed (l:=l) wfΓ)).
    + eapply irrLR, dEvalNodeRed.
  Qed.

  End dEval'.


End Tree.