From AbsMach Require Import Syntax. 
From Stdlib Require Import Program.Wf.   
From Stdlib Require Import Recdef.        



Section Unfolding. 

Fixpoint HTunfold substin n body :=
match body with
| HVar i => HVar i
| HApp t u => HApp (HTunfold substin n t) (HTunfold substin n u)
| HAbs n' t => HAbs n' (HTunfold substin n t)
| HAddr n' => 
  if Nat.eqb n n' then substin else HAddr n'
end. 


Lemma HTunfold_not_in :
  forall t substin Hp v_size n, 
    valid_config (t, Hp, v_size) ->
    lookup_heap Hp n = Some substin ->
    not (elem_of n (addrs (HTunfold substin n t))).
Proof. 
  pose proof True as H.
  induction t; intros.
  - simpl in *. set_solver.
  - simpl in *. unfold not. intros.
    eapply elem_of_union in H2. destruct H2.
    + eapply IHt1; try eassumption; try tauto.  
      destruct H0 as (dag, (full, vld)).
      split; try split; try tauto.
      eapply subterm_term_valid_heap; [|eapply vld].
      econstructor. econstructor.
    + eapply IHt2; try eassumption; try tauto.  
      destruct H0 as (dag, (full, vld)).
      split; try split; try tauto.
      eapply subterm_term_valid_heap; [|eapply vld].
      econstructor; econstructor. 
  - simpl in *. unfold not. intros. eapply IHt; try eassumption.
  - simpl in *. unfold not. intros.
    destruct (Nat.eqb n0 n) eqn:neq. 
    + eapply Nat.eqb_eq in neq. subst.
      destruct H0 as (dag, (full, vld)).
      unfold heap_dag in dag.
      specialize (dag n substin H1 n H2).
      lia.   
    + simpl in H2. eapply Nat.eqb_neq in neq. set_solver.
Qed.

Lemma HTunfold_upper_bound : 
  forall t substin Hp v_size n, 
    valid_config (t, Hp, v_size) ->
    lookup_heap Hp n = Some substin ->
    (forall n', 
      n < n' -> not (elem_of n' (addrs t))) ->
    forall n', 
      n <= n' -> not (elem_of n' (addrs (HTunfold substin n t))).
Proof. 
  pose proof True as H.
  induction t; intros; destruct H0 as (dag, (full, vld)).
  - simpl in *; set_solver.
  - simpl in *; unfold not. intros. eapply elem_of_union in H0. destruct H0.
    + eapply IHt1; try eapply H1; try tauto; try eapply H0; try lia.
      {
       split; try split; try tauto.
       eapply subterm_term_valid_heap; [|eapply vld]. repeat econstructor. 
      }
      intros. unfold not. intros. specialize (H2 n'0 H4).
      eapply H2. set_solver.
    + eapply IHt2; try eapply H1; try tauto; try eapply H0; try lia.
      {
       split; try split; try tauto.
       eapply subterm_term_valid_heap; [|eapply vld]. 
       eapply HAppSTR. econstructor. 
      }
      intros. unfold not. intros. specialize (H2 n'0 H4).
      eapply H2. set_solver.
  - simpl in *; eapply IHt; try eapply H1; try tauto; try eapply H0; try lia.
  - unfold not. intros; simpl in *. destruct (Nat.eqb n0 n) eqn:neq.
    + eapply Nat.eqb_eq in neq; subst. 
      specialize (dag n substin H1 n' H0).
      lia.
    + eapply Nat.eqb_neq in neq. 
      specialize (H2 n').
      unfold not in H2. eapply H2.
      * simpl in H0. eapply elem_of_union in H0. destruct H0; [|set_solver].
        rewrite elem_of_singleton in H0. subst. lia.
      * simpl in H0. set_solver.
Qed. 

Lemma HTunfold_preserves_valid_config : 
  forall t substin Hp v_size n,
    valid_config (t, Hp, v_size) ->
    lookup_heap Hp n = Some substin ->
    valid_config ((HTunfold substin n t), Hp, v_size). 
Proof.
  pose proof True as H.
  induction t; intros; destruct H0 as (dag, (full, vld)).
  - simpl in *. split; try split; try tauto.
  - split; try split; try tauto. simpl.       
    eapply app_valid_heap. 
    + eapply IHt1; try eassumption.
      split; try split; try eassumption.
      eapply subterm_term_valid_heap; [|eapply vld].
      repeat econstructor.
    + eapply IHt2; try eassumption.
      split; try split; try eassumption.
      eapply subterm_term_valid_heap; [|eapply vld].
      eapply HAppSTR; econstructor. 
  - simpl in *. split; try split; try tauto.
    unfold term_valid_heap. intros.
    specialize (IHt substin Hp n0 n0 ltac:(tauto) H1).
    destruct IHt as (?, (?, vld1)).
    eapply vld1. eassumption.
  - simpl in *. split; try split; try tauto.
    destruct (n0 =? n) eqn:neq.
    + rewrite Nat.eqb_eq in neq. subst.
      unfold term_valid_heap; intros.
      specialize (full n substin H1 n0 H0).
      destruct full. unfold dom_heap; destruct Hp; simpl in *.
      eapply elem_of_dom. 
      unfold lookup_heap in H2. simpl in H2. 
      destruct (H3 !! n0); simpl in *; try congruence; eexists; reflexivity.  
    + assumption.
  Unshelve. 
  all: apply 0. 
Qed. 

Fixpoint HT_unfold_abstract n Hp t :=
  match n with
  | 0 => 
    match lookup_heap Hp 0 with
    | Some t' => HTunfold t' 0 t
    | None => t
    end
  | S n' => 
    match lookup_heap Hp (S n') with
    | Some t' => HT_unfold_abstract n' Hp (HTunfold t' (S n') t)
    | None => HT_unfold_abstract n' Hp t
    end
  end. 

Fixpoint HT_unfold_abstract_heapmod n Hp t : (HTerm * Heap) :=
  match n with
  | 0 => 
    match lookup_heap Hp 0 with
    | Some t' => (HTunfold t' 0 t, fmap_heap Hp (fun '(t0, n') => (HTunfold t' 0 t0, n')))
    | None => (t, Hp)
    end
  | S n' => 
    match lookup_heap Hp (S n') with
    | Some t' => HT_unfold_abstract_heapmod n' (fmap_heap Hp (fun '(t0, n0) => (HTunfold t' (S n') t0, n0))) (HTunfold t' (S n') t)
    | None => HT_unfold_abstract_heapmod n' Hp t
    end
  end. 

Definition HT_unfold_concrete Hp t :=
  HT_unfold_abstract (nxt Hp) Hp t. 

Lemma HT_unfold_abstract_at_n :
  forall n Hp t v_size, 
    valid_config (t, Hp, v_size) ->
    (forall n', 
      n < n' -> not (elem_of n' (addrs t))) ->
    forall n', 
      n <= n' ->
    not (elem_of n' (addrs (HT_unfold_abstract n Hp t))).
Proof.
  pose proof True as H.
  induction n; intros; destruct H0 as (dag, (full, vld)).
  - unfold not. intros. simpl in H0.
    destruct (lookup_heap Hp 0) eqn:lkupeq; simpl in H0.
    + eapply HTunfold_upper_bound; try eassumption; try split; try split; try eassumption. 
    + eapply H1; [|eassumption].
      eapply Nat.lt_eq_cases in H2.
      destruct H2; try lia. subst. exfalso. 
      specialize (vld 0 H0).     
      destruct Hp; unfold dom_heap in vld; simpl in vld.
      eapply elem_of_dom in vld.
      destruct vld; unfold lookup_heap in lkupeq; simpl in lkupeq.
      destruct (H2 !! 0); simpl in *; congruence. 
  - unfold not. intros.
    simpl in H0.
    destruct (lookup_heap Hp (S n)) eqn:lkuphp.
    + specialize (IHn Hp (HTunfold h (S n) t) v_size).
      eapply IHn; [ | | | eapply H0]; try lia.
      2:{
        intros. eapply HTunfold_upper_bound; try eassumption.
        split; try split; tauto.    
      }
      eapply HTunfold_preserves_valid_config; try eassumption.
      split; try split; eassumption.   
    + eapply IHn; try eassumption; try lia.
      * split; try split; eassumption.
      * intros. unfold not. intros. 
        assert (S n <= n'0) as ineq by lia.  
        eapply Nat.lt_eq_cases in ineq.
        eapply H1; try eassumption.  
        destruct ineq; try lia. subst. exfalso. 
        specialize (vld (S n) H4).     
        destruct Hp; unfold dom_heap in vld; simpl in vld.
        eapply elem_of_dom in vld.
        destruct vld; unfold lookup_heap in lkuphp; simpl in lkuphp.
        destruct (H5 !! S n); simpl in *; try congruence. 
    Unshelve. 
    all:apply 0.
Qed. 

Lemma HT_unfold_abstract_all : 
  forall n Hp t v_size, 
    valid_config (t, Hp, v_size) ->
    (forall n', 
      n < n' -> not (elem_of n' (addrs t))) ->
    forall n', 
    not (elem_of n' (addrs (HT_unfold_abstract n Hp t))).
Proof. 
  pose proof True as H.
  induction n; intros.
  - pose proof HT_unfold_abstract_at_n 0 Hp t v_size H0 H1 n' ltac:(lia).
    assumption.
  - unfold not. intros.
    simpl in H0.
    simpl in H2. 
    destruct (lookup_heap Hp (S n)) eqn:lkuphp.
    + specialize (IHn Hp (HTunfold h (S n) t) v_size).
      simpl in H2. 
      (* eapply IHn.  *)
      eapply IHn; [ | | eapply H2]; try lia.
      2:{
        intros. eapply HTunfold_upper_bound; try eassumption.
      }
      eapply HTunfold_preserves_valid_config; try eassumption.
    + eapply IHn; try eassumption; try lia.
      intros. unfold not. intros. 
      assert (S n <= n'0) as ineq by lia.  
      eapply Nat.lt_eq_cases in ineq.
      eapply H1; try eassumption.  
      destruct ineq; try lia. subst. exfalso. 
      destruct H0 as (dag, (full, vld)).
      specialize (vld (S n) H4).     
      destruct Hp; unfold dom_heap in vld; simpl in vld.
      eapply elem_of_dom in vld.
      destruct vld; unfold lookup_heap in lkuphp; simpl in lkuphp.
      destruct (H0 !! S n); simpl in *; try congruence. 
    Unshelve. 
    all:apply 0.
Qed.

Lemma HT_unfold_concrete_clean : 
  forall Hp t v_size, 
    valid_config (t, Hp, v_size) ->
    forall n', 
    not (elem_of n' (addrs (HT_unfold_concrete Hp t))).
Proof. 
  pose proof True as H.
  unfold HT_unfold_concrete. 
  intros; eapply HT_unfold_abstract_all; try eassumption.
  intros. 
  destruct H0 as (dag, (full, vld)).
  unfold not; intros. 
  specialize (vld n'0 H0).
  unfold dom_heap in vld. destruct Hp; simpl in *.
  pose proof unsquash (wf_dec _ _) wf.
  specialize (H3 n'0 ltac:(lia)).
  eapply elem_of_dom in vld.
  destruct vld. congruence.
Qed. 

Lemma HTunfold_no_instance : 
forall t n t', 
  n ∉ addrs t' ->
  HTunfold t n t' = t'.
Proof. 
  pose proof True as H.
  induction t'.
  - intros. simpl in *.  reflexivity.
  - intros. simpl in *. 
    rewrite not_elem_of_union in H0.
    destruct H0.
    rewrite IHt'1; try assumption. 
    rewrite IHt'2; try assumption. 
    reflexivity.
  - intros. simpl in *. rewrite IHt'; try assumption; reflexivity. 
  - intros; simpl in *.  
    destruct (n =? n0) eqn:neq. 
    + rewrite not_elem_of_union in H0.
      destruct H0. 
      rewrite not_elem_of_singleton in H0. 
      rewrite Nat.eqb_eq in neq. congruence. 
    + reflexivity. 
Qed.  

Lemma HT_unfold_abstract_addr : 
  forall n' Hp n t v_size, 
    lookup_heap Hp n = Some t ->
    valid_config ((HAddr n), Hp, v_size) ->
    n <= n' ->
    HT_unfold_abstract n' Hp (HAddr n) = HT_unfold_abstract n' Hp t.
Proof. 
  pose proof True as H.
  induction n'; intros. 
  - eapply Nat.lt_eq_cases in H2. destruct H2; try lia.
    subst.
    simpl in *. rewrite H0.
    rewrite HTunfold_no_instance; try reflexivity.
    destruct H1 as (dag, (full, vld)).
    unfold not. intros.
    specialize (dag 0 t H0 0 H1).
    lia.   
  - unfold HT_unfold_abstract; fold HT_unfold_abstract. 
    eapply Nat.lt_eq_cases in H2. destruct H2. 
    + destruct (lookup_heap Hp (S n')); [|eapply IHn'; try eassumption; try lia].
      rewrite HTunfold_no_instance; [rewrite HTunfold_no_instance; [eapply IHn'; try assumption; try lia|]|]; destruct H1 as (dag, (full, vld)).
      * unfold not. intros. 
        specialize (dag n t H0 (S n') H1).
        lia.
      * unfold not. intros. simpl in H1. rewrite elem_of_union in H1.
        destruct H1; [|set_solver].
        apply elem_of_singleton in H1. lia.
    + rewrite H2 in *. rewrite H0.
      simpl. destruct (n' =? n') eqn:neq; [|rewrite Nat.eqb_neq in neq; try congruence].
      rewrite HTunfold_no_instance; try reflexivity.
      unfold not. intros.    
      destruct H1 as (dag, (full, vld)).
      specialize (dag (S n') t H0 (S n') H3).
      lia.
    Unshelve. 
    apply 0.
Qed.         

Lemma HT_unfold_concrete_addr : 
  forall Hp n t v_size, 
    lookup_heap Hp n = Some t ->
    valid_config ((HAddr n), Hp, v_size) ->
    HT_unfold_concrete Hp (HAddr n) = HT_unfold_concrete Hp t.
Proof.
  pose proof True as H.
  intros. unfold HT_unfold_concrete.
  eapply HT_unfold_abstract_addr; try eassumption.
  destruct H1 as (dag, (full, vld)).
  destruct Hp. simpl in *.
  pose proof unsquash (wf_dec _ _) wf n.
  pose proof Nat.le_dec nxt n.
  destruct H3; [|lia]. 
  specialize (H2 l).
  unfold lookup_heap in H0. simpl in H0. rewrite H2 in H0. simpl in H0. discriminate.
Qed.      

Lemma HT_unfold_abstract_app : 
  forall n Hp t1 t2, 
    HT_unfold_abstract n Hp (HApp t1 t2) = HApp (HT_unfold_abstract n Hp t1) (HT_unfold_abstract n Hp t2).
Proof. 
  induction n; intros.
  - simpl in *. destruct (lookup_heap Hp 0); reflexivity.
  - simpl. destruct (lookup_heap Hp (S n)); eapply IHn.
Qed.

Lemma HT_unfold_abstract_abs : 
  forall n Hp n' t, 
    HT_unfold_abstract n Hp (HAbs n' t) = HAbs n' (HT_unfold_abstract n Hp t).
Proof. 
  induction n; intros.
  - simpl in *. destruct (lookup_heap Hp 0); reflexivity.
  - simpl. destruct (lookup_heap Hp (S n)); eapply IHn.
Qed.

Lemma HT_unfold_concrete_app : 
  forall Hp t1 t2, 
    HT_unfold_concrete Hp (HApp t1 t2) = HApp (HT_unfold_concrete Hp t1) (HT_unfold_concrete Hp t2).
Proof.
  intros. unfold HT_unfold_concrete. eapply HT_unfold_abstract_app.
Qed.  

Lemma HT_unfold_abstract_domain : 
  forall n Hp Hp', 
    (forall n', n' <= n -> lookup_heap Hp n' = lookup_heap Hp' n') ->
  forall t, 
    HT_unfold_abstract n Hp t = HT_unfold_abstract n Hp' t.
Proof.  
  induction n; intros Hp Hp' H t.
  - simpl in *. specialize (H 0 ltac:(lia)).
    rewrite H. 
    destruct (lookup_heap Hp' 0); reflexivity.
  - simpl. pose proof (H (S n) ltac:(lia)) as H'.
    rewrite H'. destruct (lookup_heap Hp' (S n)); eapply IHn; intros; eapply H; try lia.
Qed.   

Lemma different_addr_unfold_untouched : 
  forall t n n', 
    elem_of n (addrs t) ->
    not (n = n') ->
    forall t', 
      elem_of n (addrs (HTunfold t' n' t)).
Proof.
  induction t; intros n0 n1 H0 H1 t'.
  - simpl in *; set_solver. 
  - simpl in *. rewrite elem_of_union in H0.
    eapply elem_of_union. 
    destruct H0; [left; eapply IHt1; try congruence; assumption|right; eapply IHt2; try congruence; assumption].  
  - simpl in *.  eapply IHt; try congruence; try eassumption. 
  - simpl in *. assert (n0 = n) by set_solver; subst.
    destruct (n1 =? n) eqn:eq; simpl; [|set_solver].
    rewrite Nat.eqb_eq in eq; congruence. 
Qed.  


Lemma greater_addr_HT_unfold_abstract_untouched : 
  forall n' t n, 
    elem_of n (addrs t) ->
    n' < n ->
  forall Hp, 
    elem_of n (addrs (HT_unfold_abstract n' Hp t)). 
Proof.
  pose proof True as H.
  induction n'; intros. 
  - simpl in *. destruct (lookup_heap Hp 0) eqn:lkup; try assumption. 
    eapply (different_addr_unfold_untouched t n 0 H0 ltac:(lia) h).
  - simpl in *. destruct (lookup_heap Hp (S n')) eqn:lkup.
    + eapply IHn'; try lia. 
      eapply different_addr_unfold_untouched; try eassumption. lia.
    + eapply IHn'; try lia; assumption. 
Qed.       

Lemma HT_unfold_abstract_domain_gen : 
  forall t n Hp t', 
    hterm_to_term (HT_unfold_abstract n Hp t) = Some t' ->
  forall n' t0,
    n < n' -> 
    HTunfold t0 (n') t = t.
Proof.  
  induction t; intros n0 Hp t' H0 n1 t0 ineq.
  - simpl. reflexivity.
  - simpl.
    rewrite HT_unfold_abstract_app in H0.
    simpl in H0. destruct (hterm_to_term (HT_unfold_abstract n0 Hp t1)) eqn:t1eq; try discriminate.
    destruct (hterm_to_term (HT_unfold_abstract n0 Hp t2)) eqn:t2eq; try discriminate.
    inversion H0; subst. 
    rewrite (IHt1 n0 Hp t t1eq); try eassumption.
    rewrite (IHt2 n0 Hp t3 t2eq); try eassumption.
    reflexivity.
  - simpl.
    rewrite HT_unfold_abstract_abs in H0.
    simpl in H0. destruct (hterm_to_term (HT_unfold_abstract n0 Hp t)) eqn:teq; try discriminate.
    rewrite (IHt _ _ _ teq); try lia. reflexivity.
  - destruct (Nat.lt_dec n n1).
    {
      simpl. destruct (n1 =? n) eqn:neq; try reflexivity.
      rewrite Nat.eqb_eq in neq. lia.    
    }
    assert (n1 <= n) as neq by lia. clear n2.
    assert ((HT_unfold_abstract n0 Hp (HAddr n)) = HAddr n) as aux.
    {
      clear t0.
      revert H0 neq ineq.
      generalize dependent n1. generalize dependent t'. generalize dependent Hp.
      generalize dependent n. induction n0; intros n Hp t' n1 H ineq1 ineq2.
      - simpl. destruct (lookup_heap Hp 0); simpl; try reflexivity.
        destruct n eqn:neq; try lia. reflexivity.
      - unfold HT_unfold_abstract in *. fold HT_unfold_abstract in *.
        destruct (lookup_heap Hp (S n0)) eqn:lkup.
        + unfold HTunfold in *. destruct (S n0 =? n) eqn:neq.
          * rewrite Nat.eqb_eq in neq. lia.
          * eapply IHn0; try eassumption. try lia.
        + eapply IHn0; try eassumption. lia.  
    }  
    rewrite aux in *. simpl in H0; discriminate.  
Qed.   

Lemma unfold_to_term : 
  forall t Hp v_size, 
    valid_config (t, Hp, v_size) ->
    exists t', 
      hterm_to_term (HT_unfold_concrete Hp t) = Some t'. 
Proof. 
  intros t Hp v_size H.
  eapply to_term_clean_term.
  eapply HT_unfold_concrete_clean. eassumption.     
Qed. 

Lemma HTunfold_subst_comm : 
  forall t1 h n t2 n', 
    is_closed h ->
    HTunfold h n (subst t2 n' t1) = subst (HTunfold h n t2) n' (HTunfold h n t1).
Proof.
  induction t1; intros h n1 t2 n2 H.
  - simpl. destruct (n =? n2); reflexivity.
  - simpl; try rewrite <- IHt1_1; try rewrite <- IHt1_2; try
    reflexivity; try assumption. 
  - simpl. rewrite <- IHt1; try destruct (n =? n2); try reflexivity; try assumption. 
  - simpl. destruct (n1 =? n); simpl; try reflexivity.
    rewrite subst_is_closed_noop; try reflexivity; try assumption.
Qed.  

Lemma HT_unfold_abstract_subst_comm : 
  forall n Hp t1 n' t2, 
    heap_closed Hp ->
    HT_unfold_abstract n Hp (subst t1 n' t2) = subst (HT_unfold_abstract n Hp t1) n' (HT_unfold_abstract n Hp t2).
Proof.
  induction n; intros Hp t1 n' t2 hclos.
  - simpl. 
    destruct (lookup_heap Hp 0) eqn:lkup; try reflexivity.
    eapply HTunfold_subst_comm.
    eapply hclos. apply lkup.
  - simpl. destruct (lookup_heap Hp (S n)) eqn:lkup.
    + rewrite HTunfold_subst_comm; [|eapply hclos; eassumption].
      eapply IHn; assumption.
    + eapply IHn. assumption.
Qed. 

Lemma HT_unfold_concrete_subst_comm : 
    forall Hp t1 n' t2, 
    heap_closed Hp ->
    HT_unfold_concrete Hp (subst t1 n' t2) = subst (HT_unfold_concrete Hp t1) n' (HT_unfold_concrete Hp t2).
Proof.
  intros. unfold HT_unfold_concrete in *. eapply HT_unfold_abstract_subst_comm. assumption.
Qed.    

Lemma hterm_to_term_entails_unfold_noop :
  forall t t',
    hterm_to_term t = Some t' ->
    forall n t1, 
      HTunfold t1 n t = t.
Proof.   
  induction t; intros t' H n' t0.
  - simpl. reflexivity.
  - simpl. simpl in H.    
    destruct (hterm_to_term t1) eqn:t1eq; try discriminate.
    destruct (hterm_to_term t2) eqn:t2eq; try discriminate.
    inversion H; subst.
    rewrite (IHt1 t eq_refl n' t0).
    rewrite (IHt2 t3 eq_refl n' t0).
    reflexivity.
  - simpl in *. 
    destruct (hterm_to_term t) eqn:teq; try discriminate.
    inversion H; subst.
    rewrite (IHt t1 eq_refl n' t0).
    reflexivity.
  - simpl in *. discriminate.
Qed.   

Lemma hterm_to_term_unfold_noop :
  forall t t', 
    hterm_to_term t = Some t' ->
    forall n t0, 
      HTunfold t0 n t = t. 
Proof. 
  induction t; intros t' H n' t0.
  - simpl; reflexivity.
  - simpl in *.   
    destruct (hterm_to_term t1) eqn:t1eq; try discriminate.
    destruct (hterm_to_term t2) eqn:t2eq; try discriminate.
    inversion H; subst. 
    erewrite IHt1; try eassumption; try reflexivity. 
    erewrite IHt2; try eassumption; try reflexivity.
  - simpl in *.
    destruct (hterm_to_term t) eqn:teq; try discriminate.
    inversion H; subst. 
    erewrite IHt; try eassumption; try reflexivity.
  - simpl in *; discriminate. 
Qed. 
   

Lemma hterm_to_term_some_HT_unfold_noop : 
  forall n t t', 
    hterm_to_term t = Some t' ->
      forall Hp , 
        HT_unfold_abstract n Hp t = t. 
Proof.
  induction n; intros t t' H Hp. 
  - simpl in *. destruct (lookup_heap Hp 0); try reflexivity. 
    eapply hterm_to_term_entails_unfold_noop. eassumption. 
  - simpl in *. destruct (lookup_heap Hp (S n)) eqn:lkup; try reflexivity. 
    + erewrite hterm_to_term_unfold_noop; try eassumption. 
      eapply IHn; try eassumption.  
    + eapply IHn; try eassumption.  
Qed. 

Lemma HTunfold_instance : 
  forall t n Hp t', 
    heap_dag Hp ->
    elem_of n (addrs t) ->
    lookup_heap Hp n = Some t' ->
    HTunfold t' n t <> t.
Proof. 
  induction t. 
  - intros n0 Hp t' H H0 lkup. 
    simpl in H0. set_solver. 
  - intros n Hp t' H H0 lkup. 
    simpl in H0. simpl. unfold not. intros. 
    inversion H1. 
    eapply elem_of_union in H0. destruct H0. 
    + eapply IHt1; try eassumption. 
    + eapply IHt2; try eassumption. 
  - intros n0 Hp t' H H0 lkup.
    simpl in H0. simpl. unfold not. intros. inversion H1. 
    eapply IHt; try eassumption. 
  - intros n0 Hp t' H H0 lkup.
    simpl in *. 
    rewrite elem_of_union in H0; destruct H0; try set_solver. 
    rewrite elem_of_singleton in H0. subst.
    destruct (n =? n) eqn:neq; [|rewrite Nat.eqb_neq in neq; try lia].
    clear neq.
    unfold not; intros H0; destruct t'; try discriminate. 
    specialize (H n _ lkup n0 ltac:(simpl; set_solver)).
    inversion H0; lia. 
Qed.  

Lemma HTunfold_instance_subterm : 
  forall t n Hp t', 
    (* heap_dag Hp -> *)
    elem_of n (addrs t) ->
    lookup_heap Hp n = Some t' ->
    Subterm t' (HTunfold t' n t).
Proof.
  induction t; intros n0 Hp t' innie lkup.
  - simpl in *. set_solver.
  - simpl in *. rewrite elem_of_union in innie. destruct innie.
    + specialize (IHt1 _ _ _ H lkup).
      eapply HAppSTL; eassumption. 
    + specialize (IHt2 _ _ _ H lkup).
      eapply HAppSTR; eassumption.
  - simpl in *. specialize (IHt _ _ _ innie lkup).
    eapply HAbsST. assumption.
  - simpl in *.
    destruct (n0 =? n) eqn:neqneq; [econstructor|].
    eapply Nat.eqb_neq in neqneq.
    set_solver.
Qed.      

Lemma HTunfold_addrs_explicit :
  forall t n h, 
    n ∉ addrs h ->
    n ∈ addrs t ->
    addrs (HTunfold h n t) = (addrs t ∪ addrs h) ∖ {[n]}.
Proof.
  induction t; intros n0 h H7 H.
  - simpl in *. set_solver.
  - simpl in *.
    rewrite elem_of_union in H.
    destruct (decide (n0 ∈ addrs t1)) as [Ht1|Hnt1]; destruct (decide (n0 ∈ addrs t2)) as [Ht2|Hnt2]; try tauto.
    + rewrite IHt1; try eassumption.
      rewrite IHt2; try eassumption. 
      set_solver.
    + rewrite IHt1; try eassumption.
      pose proof HTunfold_no_instance h _ _ Hnt2 as H0.
      rewrite H0. set_solver.
    + rewrite IHt2; try eassumption.
      pose proof HTunfold_no_instance h _ _ Hnt1 as H0.
      rewrite H0. set_solver.
  - simpl in *. rewrite IHt; try eassumption.
    reflexivity.
  - simpl in *.
    rewrite elem_of_union in H. destruct H; [| set_solver].
    rewrite elem_of_singleton in H.
    subst. destruct (n =? n) eqn:neq; simpl; [eapply set_eq; intros x; split; intros H; try set_solver|rewrite Nat.eqb_neq in neq; congruence].
Qed. 

Lemma HT_unfold_abstract_var : 
  forall n n' Hp, 
    HT_unfold_abstract n Hp (HVar n') = HVar n'.
Proof.
  induction n; intros n' Hp.
  - simpl. destruct (lookup_heap Hp 0); reflexivity.
  - simpl in *. destruct (lookup_heap Hp (S n)); eapply IHn; try eassumption.
Qed.  

Lemma fmap_heap_unfold_dag_stable : 
  forall n Hp h , 
    heap_dag Hp ->
    forall n', 
      n' <= n ->
      lookup_heap (fmap_heap Hp (fun '(t0,n0) => (HTunfold h (S n) t0, n0))) n' = lookup_heap Hp n'.
Proof.
  intros n Hp h dag n' ineq.
  unfold lookup_heap. unfold fmap_heap.
  simpl. rewrite lookup_fmap.
  destruct (H Hp !! n') eqn:lkup; [|simpl; reflexivity].
  destruct p.
  simpl.
  enough ((HTunfold h (S n) h0) = h0); [congruence|].
  eapply HTunfold_no_instance.
  unfold not. intros H. 
  pose proof dag n' h0 ltac:(unfold lookup_heap; rewrite lkup; simpl; reflexivity) (S n) H as H0. lia.
Qed.  

Lemma fmap_heap_unfold_preserves_dag : 
  forall n Hp h, 
    heap_dag Hp ->
    lookup_heap Hp n = Some h ->
    heap_dag (fmap_heap Hp (λ '(t0, n0), (HTunfold h n t0, n0))).
Proof.
  intros n Hp h dag lkup.
  unfold heap_dag. intros n0 t lkup' n1 inn'.
  unfold lookup_heap in *. unfold fmap_heap in lkup'. simpl in lkup'.
  rewrite lookup_fmap in lkup'.
  destruct (H Hp !! n0) eqn:hkup; simpl in lkup'; [| congruence]. 
  destruct p as (t2, n2).
  simpl in lkup'.
  inversion lkup'; subst. clear lkup'.
  destruct (decide (n ∈ (addrs t2))) as [inn | outn].
  - pose proof dag n h lkup n as H.
    destruct (decide (n ∈ addrs h)) as [nin | nout]; [specialize (H nin); lia|clear H]. 
    pose proof HTunfold_addrs_explicit t2 n h nout inn as H. rewrite H in inn'.
    eapply elem_of_difference in inn'.
    destruct inn' as (inn', nelem).
    rewrite elem_of_union in inn'. destruct inn' as [inn'|inn'].
    + eapply (dag n0 _ ltac:(unfold lookup_heap; rewrite hkup; simpl; reflexivity) n1 inn').
    + pose proof (dag n _ ltac:(unfold lookup_heap; eapply lkup) n1 inn') as ineq1.
      pose proof (dag n0 _ ltac:(unfold lookup_heap; rewrite hkup; simpl; reflexivity) n inn).
      lia.
  - rewrite HTunfold_no_instance in inn'; [|eassumption].
    eapply dag; [|eapply inn'].
    unfold lookup_heap; rewrite hkup; simpl. reflexivity.
Qed.        

Lemma HT_unfold_abstract_heapmod_sound_dag : 
  forall n Hp t, 
    heap_dag Hp ->
    (HT_unfold_abstract_heapmod n Hp t).1 = HT_unfold_abstract n Hp t.
Proof.
  induction n; intros Hp t dag.
  - simpl in *. destruct (lookup_heap Hp 0) eqn:lkup; simpl; reflexivity.
  - simpl in *. destruct (lookup_heap Hp (S n)) eqn:lkup; [|eapply IHn; eassumption].
    simpl.   
    pose proof fmap_heap_unfold_dag_stable n Hp h dag as sub_help. 
    pose proof HT_unfold_abstract_domain n _ _  sub_help (HTunfold h (S n) t) as sub.
    rewrite <- sub.
    eapply IHn.   
    eapply fmap_heap_unfold_preserves_dag; eassumption.
Qed. 

End Unfolding. 

Section RevUnfold.

Definition HTunfold_config h n t Hp : (HTerm * Heap) :=
  (HTunfold h n t, fmap_heap Hp (fun '(u, n') => (HTunfold h n u, n'))). 

Lemma HTunfold_config_pres_nxt :  
  forall h n t Hp, 
    nxt Hp = nxt (HTunfold_config h n t Hp).2.
Proof.
  intros h n t Hp.
  unfold HTunfold_config.
  unfold fmap_heap. simpl. reflexivity.
Qed.        

Function RevUnfoldAbstract (p : nat * (HTerm * Heap)) {measure (fun p => nxt (p.2.2) - p.1) p } : (HTerm * Heap) :=
let (n, p') := p in 
let (t, Hp) := p' in
match ((nxt Hp) - n) with
| 0 => (t, Hp)
| S n' => 
  match (lookup_heap Hp n) with
  | Some h => RevUnfoldAbstract ((S n), ((HTunfold_config h n t Hp).1, (HTunfold_config h n t Hp).2))
  | None => RevUnfoldAbstract ((S n), (t, Hp))
  end
end.
Proof. 
  - intros p n p' t Hp eq1 eq2 n' meas h lkup.
    simpl. lia.
  - intros p n p' t Hp eq1 eq2 n' meas lkup.
    simpl. lia.
Qed.

Lemma RevUnfoldAbstractApp : 
  forall m n Hp, 
    nxt Hp - n = m ->
    forall t0 t1 t0' t1' Hp0 Hp1, 
      RevUnfoldAbstract (n, (t0, Hp)) = (t0', Hp0) ->
      RevUnfoldAbstract (n, (t1, Hp)) = (t1', Hp1) ->
      RevUnfoldAbstract (n, (HApp t0 t1, Hp)) = (HApp t0' t1', Hp0) /\ Hp0 = Hp1.
Proof.
  intros m. induction m as [| m IH].
  - intros n Hp e t0 t1 t0' t1' Hp0 Hp1 H H0.
    split.
    + rewrite RevUnfoldAbstract_equation in *. rewrite e in *.
      inversion H; inversion H0; subst; reflexivity.
    + rewrite RevUnfoldAbstract_equation in *. rewrite e in *.
      inversion H; inversion H0; subst; reflexivity.
  - intros n Hp e t0 t1 t0' t1' Hp0 Hp1 H H0.
    split.
    + rewrite RevUnfoldAbstract_equation in *.
      rewrite e in H, H0.
      rewrite e.
      destruct (lookup_heap Hp n) eqn:lkup.
      * specialize (IH (S n) (HTunfold_config h n t0 Hp).2).
        rewrite <- (HTunfold_config_pres_nxt h n t0 Hp) in IH.
        specialize (IH ltac:(lia) _ _ _ _ _ _ H H0).
        tauto.
      * specialize (IH (S n) Hp ltac:(lia) _ _ _ _ _ _ H H0).
        tauto.
    + rewrite RevUnfoldAbstract_equation in *.
      rewrite e in H, H0.
      (* rewrite e. *)
      destruct (lookup_heap Hp n) eqn:lkup.
      * specialize (IH (S n) (HTunfold_config h n t0 Hp).2).
        rewrite <- (HTunfold_config_pres_nxt h n t0 Hp) in IH.
        specialize (IH ltac:(lia) _ _ _ _ _ _ H H0).
        tauto.
      * specialize (IH (S n) Hp ltac:(lia) _ _ _ _ _ _ H H0).
        tauto.
Qed. 


End RevUnfold. 