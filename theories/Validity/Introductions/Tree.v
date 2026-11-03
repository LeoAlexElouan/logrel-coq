From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe SimpleArr Application Tree.
From LogRel.Validity Require Import Validity Irrelevance Properties Universe Pi SimpleArr Var Application Nat Bool.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Tree.
Context `{GenericTypingProperties}.

Set Printing Primitive Projection Parameters.

Lemma treeValid {Γ Γ' l} (VΓ : [||-v Γ ≅ Γ']) : [Γ ||-v<l> tTree | VΓ].
Proof.
  unshelve econstructor; intros; now eapply treeRed.
Defined.

Lemma treeValidU {Γ} (VΓ : [||-v Γ]):  [Γ ||-v<one> tTree : U | VΓ | UValid VΓ].
Proof.
  constructor; intros; eapply Wpack_return, treeTermRed.
Qed.

Lemma leafValid {Γ Γ' l n n'} (VΓ : [||-v Γ ≅ Γ'])
  (Vn : [Γ ||-v<l> n ≅ n' : tNat | VΓ | natValid VΓ]) :
  [Γ ||-v<l> tLeaf n ≅ tLeaf n' : tTree | VΓ | treeValid VΓ].
Proof.
  constructor; intros; cbn -[Wpack]; instValid Vσσ'.
  unshelve eapply leafRed; tea.
Qed.

Lemma leafValid' {Γ Γ' A A' l n n'} (VΓ : [||-v Γ ≅ Γ'])
  (VT : [Γ ||-v<l> A ≅ A' | VΓ])
  (eqA : A = tTree)
  (Vn : [Γ ||-v<l> n ≅ n' : tNat | VΓ | natValid VΓ]) :
  [Γ ||-v<l> tLeaf n ≅ tLeaf n' : A | VΓ | VT].
Proof.
  subst.
  constructor; intros; cbn -[Wpack]; instValid Vσσ'; eapply irrLR.
  unshelve eapply leafRed, irrLR; cycle 4; tea.
  Unshelve. tea.
Qed.

(* Lemma nodeValid' {Γ Γ' A A' l n n'} (VΓ : [||-v Γ ≅ Γ'])
  (VN : [Γ ||-v<l> A ≅ A' | VΓ])
  (eqA : A = tNat)
  (Veqn : [Γ ||-v<l> n ≅ n' : A | VΓ | VN]) :
  [Γ ||-v<l> tSucc n ≅ tSucc n' : A | VΓ | VN].
Proof.
  subst.
  constructor; intros; cbn -[Wpack]; instValid Vσσ'; eapply irrLR.
  unshelve eapply succRed, irrLR; cycle 4; tea.
  Unshelve. tea.
Qed. *)

Lemma nodeValid {Γ Γ' l n n' tl tl' tr tr'} (VΓ : [||-v Γ ≅ Γ'])
  (Vn : [Γ ||-v<l> n ≅ n' : tNat | VΓ | natValid VΓ])
  (Vtl : [Γ ||-v<l> tl ≅ tl' : tTree | VΓ | treeValid VΓ])
  (Vtr : [Γ ||-v<l> tr ≅ tr' : tTree | VΓ | treeValid VΓ]) :
  [Γ ||-v<l> tNode n tl tr ≅ tNode n' tl' tr' : tTree | VΓ | treeValid VΓ].
Proof.
  constructor; intros; cbn; instValid Vσσ'.
  unshelve eapply nodeRed; tea.
Qed.

Lemma nodeValid' {Γ Γ' l A A' n n' tl tl' tr tr'} (VΓ : [||-v Γ ≅ Γ'])
  (VT : [Γ ||-v<l> A ≅ A' | VΓ])
  (eqA : A = tTree)
  (Vn : [Γ ||-v<l> n ≅ n' : tNat | VΓ | natValid VΓ])
  (Vtl : [Γ ||-v<l> tl ≅ tl' : tTree | VΓ | treeValid VΓ])
  (Vtr : [Γ ||-v<l> tr ≅ tr' : tTree | VΓ | treeValid VΓ]) :
  [Γ ||-v<l> tNode n tl tr ≅ tNode n' tl' tr' : A | VΓ | VT].
Proof.
  subst.
  constructor; intros; cbn -[Wpack]; instValid Vσσ'; eapply irrLR.
  unshelve eapply nodeRed; tea.
Qed.


Section TreeElimValid.
  Context {Γ Γ' l}
    (VΓ : [||-v Γ ≅ Γ'])
    (VT := treeValid (l:=l) VΓ)
    (VΓT := validSnoc VΓ VT).

  Lemma elimLeafHypTyValid {P Q}
    (VP : [Γ ,, tTree ||-v<l> P ≅ Q| VΓT]) :
    [Γ ||-v<l> elimLeafHypTy' Γ P  ≅ elimLeafHypTy' Γ Q | VΓ].
  Proof.
    constructor; intros.
    erewrite <- ! subst_elimLeafHypTy'.
    now eapply elimLeafHypTyRed,
      (Lambda.validPolyRed VT).
  Qed.

  Lemma elimNodeHypTyValid {P Q}
    (VP : [Γ ,, tTree ||-v<l> P ≅ Q| VΓT]) :
    [Γ ||-v<l> elimNodeHypTy' Γ P  ≅ elimNodeHypTy' Γ Q | VΓ].
  Proof.
    constructor; intros.
    erewrite <- ! subst_elimNodeHypTy'.
    now eapply elimNodeHypTyRed,
      (Lambda.validPolyRed VT).
  Qed.

  Lemma treeElimCongValid {P P' hl hl' hn hn'}
    (VP : [Γ ,, tTree ||-v<l> P ≅ P' | VΓT ])
    (Vhl : [Γ ||-v<l> hl ≅ hl' : _ | VΓ | elimLeafHypTyValid VP ])
    (Vhn : [Γ ||-v<l> hn ≅ hn' : _ | VΓ | elimNodeHypTyValid VP])
    {t t'}
    (Vt : [Γ ||-v<l> t ≅ t' : tTree | VΓ | VT])
    (VPt := substS VP Vt)
    : [Γ ||-v<l> tTreeElim P hl hn t ≅ tTreeElim P' hl' hn' t' : _ | VΓ | VPt].
  Proof.
    constructor; intros; instValid Vσσ'.
    change (tTreeElim ?P ?hl ?hn ?t)[?σ] with (tTreeElim P[up_subst σ] hl[σ] hn[σ] t[σ]).
    eapply irrLREq. 1: now rewrite subst_ren_subst_up.
    unshelve eapply treeElimRedEq.
    + now eapply (Lambda.validPolyRed VT).
    + now eapply irrLR.
    + eapply irrLREq; tea; now erewrite subst_elimLeafHypTy'.
    + eapply irrLREq; tea; now erewrite subst_elimNodeHypTy'.
  Qed.
End TreeElimValid.

Lemma treeElimValid {Γ Γ' l P hl hl' hn hn' t t'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VT := treeValid (l:=l) VΓ)
    (VΓT := validSnoc VΓ VT)
    (VP : [Γ ,, tTree ||-v<l> P | VΓT])
    (Vhl : [Γ ||-v<l> hl ≅ hl' : _ | VΓ | elimLeafHypTyValid VΓ VP])
    (Vhn : [Γ ||-v<l> hn ≅ hn' : _ | VΓ | elimNodeHypTyValid VΓ VP])
    (Vt : [Γ ||-v<l> t ≅ t' : _ | VΓ | VT])
    (VPt := substS VP Vt):
    [Γ ||-v<l> tTreeElim P hl hn t : _ | VΓ | VPt].
Proof. now eapply lrefl, treeElimCongValid. Qed.

Section TreeElimRedValid.
  Context {Γ Γ' l}
    (VΓ : [||-v Γ ≅ Γ'])
    (VN := natValid (l:=l) VΓ)
    (VT := treeValid (l:=l) VΓ)
    (VΓT := validSnoc VΓ VT)
    {P hl hn}
    (VP : [Γ ,, tTree ||-v<l> P | VΓT ])
    (Vhl : [Γ ||-v<l> hl : _ | VΓ | elimLeafHypTyValid VΓ VP])
    (Vhn : [Γ ||-v<l> hn : _ | VΓ | elimNodeHypTyValid VΓ VP]).

  Lemma treeElimLeafValid {n}
    (Vn : [Γ ||-v<l> n : tNat | VΓ | VN])
    (VPLn := substS VP (leafValid _ Vn)) :
    [Γ ||-v<l> tTreeElim P hl hn (tLeaf n) ≅ tApp hl n : _ | VΓ | VPLn].
  Proof.
    eapply redSubstValid; cycle 1.
    * eapply appcongValid'; tea.
      - now eapply irrValidTmRfl.
      - now rewrite ! to_subst_sound with (σ:=n..), subst_ren_subst_up,
          wk_subst_comp_on, wk_up_subst, wk1_tail, tail_scons, up_subst_id, <- subst_id_on.
    * constructor; intros; rewrite subst_ren_subst_up.
      instValid Vσσ'; instValid (liftSubst' VT Vσσ'); escape.
      rewrite <- subst_app.
      change (tTreeElim ?P ?hl ?hn ?t)[?σ] with (tTreeElim P[up_subst σ] hl[σ] hn[σ] t[σ]).
      change (tLeaf ?n)[?σ] with (tLeaf n[σ]).
      eapply redtm_treeElimLeaf; tea; refold.
      + now erewrite subst_elimLeafHypTy'.
      + now erewrite subst_elimNodeHypTy'.
  Qed.

  Lemma substSΠ' { F F' G G' t u}
    {VF : [Γ ||-v< l > F ≅ F' |VΓ]}
    (VΠ : [Γ ||-v<l> tProd F G ≅ tProd F' G' | VΓ])
    (Vt : [Γ ||-v<l> t ≅ u : F | VΓ |VF]) :
    [_ ||-v<l> G[t..] ≅ G'[u..] | VΓ].
  Proof.
    unshelve eapply substSΠ, irrValidTm, Vt.
    3: eapply VΠ.
    3: eapply lrefl, irrValidTy, VF.
    all: now eapply lrefl.
  Qed.

  Lemma treeElimNodeValid {n tl tr}
    (Vn : [Γ ||-v<l> n : tNat | VΓ | VN])
    (Vtl : [Γ ||-v<l> tl : tTree | VΓ | VT])
    (Vtr : [Γ ||-v<l> tr : tTree | VΓ | VT])
    (VPnode := substS VP (nodeValid _ Vn Vtl Vtr)) :
    [Γ ||-v<l> tTreeElim P hl hn (tNode n tl tr) ≅
      tApp (tApp (tApp (tApp (tApp hn n) tl) tr) (tTreeElim P hl hn tl)) (tTreeElim P hl hn tr) :
       _ | VΓ | VPnode].
  Proof.
    constructor; intros.
    rewrite <-! subst_app, <- ! subst_treeElim, <- subst_node.
    eapply irrLREq. 1: now rewrite subst_ren_subst_up.
    instValid Vσσ'.
    unshelve eapply treeElimNodeRed; tea.
    + now eapply (Lambda.validPolyRed VT).
    + now eapply irrLR.
    + now eapply irrLR.
    + now eapply irrLR.
    + eapply irrLREq; tea.
      now erewrite subst_elimLeafHypTy'.
    + eapply irrLREq; tea.
      now erewrite subst_elimNodeHypTy'.
  Qed.


End TreeElimRedValid.

Section dEval'.
  Context {Γ Γ' d d' n n' l} (VΓ : [||-v Γ ≅ Γ'])
    (Vd : [Γ ||-v< l > d ≅ d' : _ | _ | treeValid VΓ])
    (VNtoB := simpleArr'Valid VΓ (natValid _) (boolValid _))
    (Vn : [Γ ||-v< l > n ≅ n' : _ | _ | VNtoB]).

  Lemma dEvalNode'Valid : [Γ ||-v< l > dEvalNode' Γ n ≅ dEvalNode' Γ n' : elimNodeHypTy' Γ tNat | VΓ
    | elimNodeHypTyValid VΓ (natValid (validSnoc VΓ (treeValid VΓ)))].
  Proof.
    constructor; intros.
    instValid Vσσ'.
    erewrite <- ! subst_dEvalNode'.
    unshelve (eapply irrLREq, dEvalNodeRed, irrLR; tea); tea.
    now erewrite <- subst_elimNodeHypTy'.
  Qed.

  Lemma dEval'Valid : [Γ ||-v< l > dEval' Γ d n ≅ dEval' Γ d' n' : _ | _ | natValid VΓ].
  Proof.
    constructor; intros.
    instValid Vσσ'.
    erewrite <- ! subst_dEval'.
    eapply irrLR, dEvalRed, irrLR; tea.
  Qed.

End dEval'.

  Lemma dEval'NodeValid {Γ Γ' l n f dt df} (VΓ : [||-v Γ ≅ Γ']) :
    [Γ ||-v< l > f :_ | VΓ | simpleArr'Valid VΓ (natValid _) (boolValid _)] ->
    [Γ ||-v< l > n :_ | VΓ | natValid _] ->
    [Γ ||-v< l > dt :_ | VΓ | treeValid _] ->
    [Γ ||-v< l > df :_ | VΓ | treeValid _] ->
    [Γ ||-v< l > dEval' Γ (tNode n dt df) f ≅ tBoolElim tNat (dEval' Γ dt f) (dEval' Γ df f) (tApp f n) : _ | VΓ | natValid _].
  Proof.
    intros Vf Vn Vdt Vdf; constructor; intros.
    instValid Vσσ'.
    erewrite <- subst_boolElim, <- ! subst_dEval', <- subst_app, <- subst_node.
    unshelve eapply irrLR, Ell.dEvalNodeRed; tea.
    now eapply irrLR.
  Qed.

End Tree.
