From AbsMach Require Import AbstractMachine. 

Fixpoint cbn_contextless_step t Hp v_size :=
  match t with
  | HApp (HAbs n t1) t2 => 
      if parameterized_size_hterm t2 Hp v_size <=? Nat.log2_up (card_dom_heap Hp) 
    then 
      Some (subst t2 n t1, Hp, v_size)
    else 
      Some (subst (HAddr (nxt Hp)) n t1, insert_heap Hp t2 (Nat.log2_up (card_dom_heap Hp)), v_size)
  | HApp t1 t2 => 
    match (cbn_contextless_step t1 Hp v_size) with
    | Some (t1', Hp', v_size) => Some (HApp t1' t2, Hp', v_size)
    | None => None
    end
  | HAddr n => 
    match lookup_heap Hp n with
    | Some t' => Some (t', Hp, v_size)
    | None => None
    end
  | _ => None
  end. 

  Fixpoint multistep_cbn_configuration_contextless n C : option configuration :=
  match n with
  | 0 => Some C
  | S n' => 
    match C with
    | (t, Hp, v_size) => 
      match cbn_contextless_step t Hp v_size with
      | Some C' => multistep_cbn_configuration_contextless n' C'
      | None => None
      end
    end
  end. 

  Inductive cbn_reduce_rel (v_size : nat) : HTerm -> Heap -> HTerm -> Heap -> Prop :=
| CBN_step_left : 
  forall t1 Hp t1' Hp' t2 , 
  cbn_reduce_rel v_size t1 Hp t1' Hp' ->
  cbn_reduce_rel v_size (HApp t1 t2) Hp (HApp t1' t2) Hp'
| CBN_step_fb : 
  forall n' t1' t2 Hp', 
    (* cbn_reduce_rel v_size t1 Hp (HAbs n' t1') Hp' -> *)
    parameterized_size_hterm t2 Hp' v_size <= Nat.log2_up (card_dom_heap Hp') ->
    cbn_reduce_rel v_size (HApp (HAbs n' t1') t2) Hp' (subst t2 n' t1') Hp'
| CBN_step_hb : 
  forall n' t1' t2 Hp', 
    (* cbn_reduce_rel v_size t1 Hp (HAbs n' t1') Hp' -> *)
    ~ (parameterized_size_hterm t2 Hp' v_size <= Nat.log2_up (card_dom_heap Hp')) ->
    cbn_reduce_rel v_size (HApp (HAbs n' t1') t2) Hp' (subst (HAddr (nxt Hp')) n' t1') (insert_heap Hp' t2 (Nat.log2_up (card_dom_heap Hp')))
| CBN_step_ls : 
  forall n' Hp' t',
  (* cbn_reduce_rel v_size t Hp (HAddr n') Hp' -> *)
  lookup_heap Hp' n' = Some t' ->
  cbn_reduce_rel v_size (HAddr n') Hp' t' Hp'.

Lemma cbn_reduce_rel_det : 
  forall v_size t Hp t' Hp', 
    cbn_reduce_rel v_size t Hp t' Hp' ->
    forall t0 Hp0, 
      cbn_reduce_rel v_size t Hp t0 Hp0 ->
      t0 = t' /\ Hp0 = Hp'.
Proof. 
  intros v_size t Hp t' Hp' H; induction H; intros t0 Hp0 H0. 
  - inversion H0; subst.
    + destruct (IHcbn_reduce_rel t1'0 Hp0 H6) as (teq, heq).
      subst. split; reflexivity.
    + inversion H.
    + inversion H.
  - inversion H0; subst; try lia.
    + inversion H6.
    + split; reflexivity.
  - inversion H0; subst; try lia.
    + inversion H6.
    + split; try reflexivity.
  - inversion H0; subst.
    split; try congruence. 
Qed.             


Inductive cbn_reduce_rel_ls (v_size : nat) : HTerm -> Heap -> HTerm -> Heap -> Prop :=
| CBN_step_left_ls : 
  forall t1 Hp t1' Hp' t2 , 
  cbn_reduce_rel_ls v_size t1 Hp t1' Hp' ->
  cbn_reduce_rel_ls v_size (HApp t1 t2) Hp (HApp t1' t2) Hp'
| CBN_step_ls_ls : 
  forall n' Hp' t',
  (* cbn_reduce_rel v_size t Hp (HAddr n') Hp' -> *)
  lookup_heap Hp' n' = Some t' ->
  cbn_reduce_rel_ls v_size (HAddr n') Hp' t' Hp'.

Lemma cbn_reduce_rel_ls_correct : 
  forall v_size t Hp t' Hp', 
    cbn_reduce_rel_ls v_size t Hp t' Hp' ->
    cbn_reduce_rel v_size t Hp t' Hp'.
Proof.
  intros v_size t Hp t' Hp' H; induction H.
  - eapply CBN_step_left. eassumption.
  - econstructor. eassumption.
Qed.        

Inductive cbn_reduce_rel_fb (v_size : nat) : HTerm -> Heap -> HTerm -> Heap -> Prop :=
| CBN_step_left_fb : 
  forall t1 Hp t1' Hp' t2 , 
  cbn_reduce_rel_fb v_size t1 Hp t1' Hp' ->
  cbn_reduce_rel_fb v_size (HApp t1 t2) Hp (HApp t1' t2) Hp'
| CBN_step_fb_fb : 
  forall n' t1' t2 Hp', 
    (* cbn_reduce_rel v_size t1 Hp (HAbs n' t1') Hp' -> *)
    parameterized_size_hterm t2 Hp' v_size <= Nat.log2_up (card_dom_heap Hp') ->
    cbn_reduce_rel_fb v_size (HApp (HAbs n' t1') t2) Hp' (subst t2 n' t1') Hp'.

Lemma cbn_reduce_rel_fb_correct : 
  forall v_size t Hp t' Hp', 
    cbn_reduce_rel_fb v_size t Hp t' Hp' ->
    cbn_reduce_rel v_size t Hp t' Hp'.
Proof.
  intros v_size t Hp t' Hp' H; induction H.
  - eapply CBN_step_left. eassumption.
  - econstructor. eassumption.
Qed.     

Inductive cbn_reduce_rel_sb (v_size : nat) : HTerm -> Heap -> HTerm -> Heap -> Prop :=
| CBN_step_left_sb : 
  forall t1 Hp t1' Hp' t2 , 
  cbn_reduce_rel_sb v_size t1 Hp t1' Hp' ->
  cbn_reduce_rel_sb v_size (HApp t1 t2) Hp (HApp t1' t2) Hp'
| CBN_step_sb_sb : 
  forall n' t1' t2 Hp', 
    (* cbn_reduce_rel v_size t1 Hp (HAbs n' t1') Hp' -> *)
    ~parameterized_size_hterm t2 Hp' v_size <= Nat.log2_up (card_dom_heap Hp') ->
    cbn_reduce_rel_sb v_size (HApp (HAbs n' t1') t2) Hp' (subst (HAddr (nxt Hp')) n' t1') (insert_heap Hp' t2 (Nat.log2_up (card_dom_heap Hp'))).

Lemma cbn_reduce_rel_sb_correct : 
  forall v_size t Hp t' Hp', 
    cbn_reduce_rel_sb v_size t Hp t' Hp' ->
    cbn_reduce_rel v_size t Hp t' Hp'.
Proof.
  intros v_size t Hp t' Hp' H; induction H.
  - eapply CBN_step_left. eassumption.
  - econstructor. eassumption.
Qed.     

Variant cbn_reduce_rel_gc (v_size : nat) : HTerm -> Heap -> HTerm -> Heap -> Prop := 
  | cbn_step_gc : 
    forall t Hp n,
      (exists t',
      lookup_heap Hp n = Some t') ->
      (forall n', 
        (not (elem_of n' (relevant_addresses_abstract (nxt Hp) (addrs t) Hp ))) -> 
        (exists t0, 
        lookup_heap Hp n' = Some t0) ->
        n' <= n) ->
      not (elem_of n (relevant_addresses_abstract (nxt Hp) (addrs t) Hp )) ->
      cbn_reduce_rel_gc v_size t Hp t (del_heap Hp n). 

Lemma cbn_reduce_rel_sb_insert : 
  forall v_size t1 Hp t1' Hp', 
    cbn_reduce_rel_sb v_size t1 Hp t1' Hp' ->
    exists t n, 
      Hp' = insert_heap Hp t n.
Proof.
  intros v_size t1 Hp t1' Hp' H; induction H. 
  - eassumption.
  - exists t2. exists (Nat.log2_up (card_dom_heap Hp')). reflexivity.
Qed.   

Lemma cbn_contextless_step_heap_expand :
  forall t t' Hp Hp' v_size, 
    cbn_contextless_step t Hp v_size = Some (t', Hp', v_size) ->
    (forall n t, 
      lookup_heap Hp n = Some t ->
      lookup_heap Hp' n = Some t).
Proof.
  induction t; intros t' Hp Hp' v_size H0 n0. pose proof True as H. 
  - intros t H1. simpl in H0; try discriminate.
  - intros t H1. simpl in H0. destruct t1.
    + simpl in H0. discriminate.
    + destruct (cbn_contextless_step (HApp t1_1 t1_2) Hp v_size) eqn:cstepapp; try discriminate.
      destruct p. destruct p.
      inversion H0; subst. 
      eapply IHt1; try eassumption.
    + destruct (parameterized_size_hterm t2 Hp v_size <=? Nat.log2_up(card_dom_heap Hp));inversion H0; subst; [eassumption|].
      inversion H0; subst. 
      eapply insert_heap_mono. assumption.
    + simpl in H0.   
      destruct (lookup_heap Hp n); try discriminate.
      inversion H0; subst.
      assumption.
  - intros t0 H1. simpl in H0. discriminate.
  - intros t H1. simpl in H0. destruct (lookup_heap Hp n); try discriminate.
    inversion H0; subst. assumption.
Qed.   

Lemma cbn_contextless_step_same_v_size : 
  forall t t' Hp Hp' vsize vsize', 
    cbn_contextless_step t Hp vsize = Some (t', Hp', vsize') ->
    vsize = vsize'.
Proof.
  induction t; intros t' Hp Hp' vsize vsize' H0. pose proof True as H.
  - simpl in H0. discriminate.
  - simpl in *. destruct t1. 
    + simpl in H0. discriminate.
    + destruct (cbn_contextless_step (HApp t1_1 t1_2) Hp vsize) eqn:thing; try discriminate.
      destruct p. destruct p. inversion H0; subst.
      eapply IHt1. eapply thing.
    + destruct (parameterized_size_hterm t2 Hp vsize <=? Nat.log2_up (card_dom_heap Hp)); inversion H0; subst; congruence. 
    + simpl in H0. destruct (lookup_heap Hp n); try discriminate; congruence.
  - simpl in H0; discriminate. 
  - simpl in H0. destruct (lookup_heap Hp n); congruence. 
Qed. 

Lemma cbn_reduce_rel_step_sound : 
  forall t v_size Hp t' Hp', 
    cbn_contextless_step t Hp v_size = Some (t', Hp', v_size) ->
    cbn_reduce_rel v_size t Hp  t' Hp'. 
Proof.
  induction t; intros v_size Hp t' Hp' H0; pose proof True as H.
  - simpl in H0; congruence.
  - simpl in H0. destruct t1. 
    + simpl in H0; discriminate.
    + destruct (cbn_contextless_step (HApp t1_1 t1_2) Hp v_size) eqn:stepeq; try discriminate.
      destruct p. destruct p.
      inversion H0; subst. clear H0.  
      specialize (IHt1 _ _ _ _ stepeq).
      eapply CBN_step_left; assumption.
    + destruct (parameterized_size_hterm t2 Hp v_size <=? Nat.log2_up (card_dom_heap Hp)) eqn:szeq.
      * inversion H0; subst.
        eapply CBN_step_fb.
        eapply Nat.leb_le.
        assumption. 
      * inversion H0; subst. 
        eapply CBN_step_hb.
        unfold not. intros.
        eapply Nat.leb_le in H1. congruence.
    + simpl in H0.  
      destruct (lookup_heap Hp n) eqn:lkupn; try discriminate.
      inversion H0; subst.
      specialize (IHt1 v_size Hp' h Hp').
      simpl in IHt1.
      rewrite lkupn in IHt1.
      specialize (IHt1 eq_refl).
      eapply CBN_step_left. eassumption. 
  - simpl in H0. discriminate.
  - simpl in H0.
    destruct (lookup_heap Hp n) eqn:lkup; try discriminate.
    inversion H0; subst.
    eapply CBN_step_ls.
    apply lkup.
Qed.  

Lemma trace_valid_config_step : 
forall t t' Hp Hp' v_size, 
  valid_config (t, Hp, v_size) ->
  cbn_contextless_step t Hp v_size = Some (t', Hp', v_size) ->
  valid_config (t', Hp', v_size). 
Proof.
  induction t; intros t' Hp Hp' v_size H0 H1; pose proof True as H.
  - intros. simpl in *. try discriminate.
  - intros. simpl in H1. 
    destruct t1; try discriminate.
    + destruct (cbn_contextless_step (HApp t1_1 t1_2) Hp v_size) eqn:cstep; try discriminate.
      destruct p. destruct p.
      inversion H1; subst.    
      destruct H0 as (dag, (full, vld)).
      pose proof (subterm_term_valid_heap (HApp (HApp t1_1 t1_2) t2) (HApp t1_1 t1_2) Hp ltac:(eapply HAppSTL; eapply HReflST) vld) as vldt1.
      specialize (IHt1 _ _ _ _ ltac:(split; try split; try (apply dag); try (apply full); try (apply vldt1)) cstep).
      destruct IHt1 as (dag1, (full1, vld1)).
      split; try split; try assumption. 
      pose proof cbn_contextless_step_heap_expand _ _ _ _ _ cstep.
      unfold term_valid_heap. intros. simpl in H2. 
      specialize (H0 n).
      rewrite elem_of_union in H2.
      destruct H2.
      * eapply (vld1 n H2).
      * specialize (vld n ltac:(simpl; set_solver)).
        destruct Hp. destruct Hp'.
        unfold dom_heap in *. simpl in *; clear cstep.
        eapply elem_of_dom.     
        pose proof elem_of_dom H3 n.
        destruct H5.
        clear H6.
        specialize (H5 vld).
        destruct H5. 
        (* exists x.  *)
        unfold lookup_heap in H0. simpl in H0.
        specialize (H0 (x.1) ltac:(rewrite H5; reflexivity)).
        destruct (H4 !! n) eqn:teqq; simpl in *; try congruence. 
        exists p; reflexivity. 
    + destruct (parameterized_size_hterm t2 Hp v_size <=? Nat.log2_up (card_dom_heap Hp)). 
      * inversion H1; subst.
        destruct H0 as (dag, (full, vld)).
        split; try split; try assumption.
        unfold term_valid_heap in *. intros.
        eapply vld. eapply subst_addr_subset. assumption.
      * inversion H1; subst. split; try split.
        {
          destruct H0 as (dag, (full, vld)).
          unfold heap_dag; intros.
          pose proof subterm_term_valid_heap (HApp (HAbs n t1) t2) t2 Hp ltac:(eapply HAppSTR; eapply HReflST) vld.
          destruct Hp. unfold insert_heap in H0. unfold lookup_heap in H0. simpl in H0.
          destruct (PeanoNat.Nat.eq_dec n0 nxt).
          - subst. rewrite lookup_insert_eq in H0.
            inversion H0; subst.
            specialize (H3 n' H2).
            unfold dom_heap in H3. simpl in H3.
            pose proof unsquash (wf_dec _ _) wf n'.
            destruct (Nat.le_dec nxt n').
            + specialize (H5 l).
              eapply elem_of_dom in H3.
              destruct H3. congruence.
            + lia.
          - rewrite lookup_insert_ne in H0; try congruence.
            eapply dag; eassumption.   
        }
        {
          destruct H0 as (dag, (full, vld)).
          unfold heap_missless; intros.
          unfold lookup_heap in *; unfold insert_heap in *.
          destruct Hp; simpl in *.
          destruct (PeanoNat.Nat.eq_dec n0 nxt).
          - subst. rewrite lookup_insert_eq in H0.
            inversion H0; subst. 
            specialize (vld n' ltac:(simpl; set_solver)).
            unfold dom_heap in vld. simpl in vld.
            eapply elem_of_dom in vld. 
            destruct vld.
            destruct (PeanoNat.Nat.eq_dec nxt n').
            + exists t. subst. rewrite lookup_insert_eq. reflexivity.
            + exists x.1. rewrite lookup_insert_ne; try congruence.
              rewrite H4. reflexivity.  
          - rewrite lookup_insert_ne in H0; try congruence.
            pose proof full n0 t.
            unfold lookup_heap in H4. simpl in H4.
            specialize (H4 H0 n' H2).
            destruct H4.
            destruct (PeanoNat.Nat.eq_dec nxt n').
            + subst. exists t2. rewrite lookup_insert_eq. reflexivity.
            + exists x. rewrite lookup_insert_ne; try congruence.    
        }
        unfold term_valid_heap in *. intros.
        pose proof subst_addr_subset _ _ _ _ H2.
        simpl in H3.
        unfold dom_heap. unfold insert_heap. simpl.
        destruct Hp; simpl in *. clear H1.
        rewrite elem_of_union in H3. 
        (* destruct H3. *)
        rewrite elem_of_dom. unfold is_Some. rewrite lookup_insert.
        destruct (decide (nxt = n0)).
        -- eexists; reflexivity.
        -- destruct H3;
          [| rewrite elem_of_union in H1; destruct H1; [rewrite elem_of_singleton in H1; congruence|rewrite elem_of_empty in H1; contradiction]].
          destruct (H0) as (?, (?, vldt2)). 
          specialize (vldt2 n0 ltac:(eapply elem_of_union; left; eapply H1)).
          unfold dom_heap in vldt2. simpl in vldt2. rewrite elem_of_dom in vldt2.
          eapply vldt2.
    + simpl in H1. destruct (lookup_heap Hp n) eqn:lkupn; try discriminate.
      inversion H1; subst.
      destruct H0 as (dag, (full, vld)).
      split; try split; try eassumption. 
      unfold term_valid_heap; intros. simpl in H0. 
      destruct Hp'. unfold dom_heap. simpl. 
      unfold lookup_heap in lkupn.
      simpl in lkupn.  
      specialize (full n h ltac:(unfold lookup_heap; simpl; apply lkupn) n0).
      rewrite elem_of_union in H0.
      destruct H0.
      * specialize (full H0).
        unfold lookup_heap in full. simpl in full.
        eapply elem_of_dom.
        destruct full. destruct (H2 !! n0) eqn:teqqq; simpl in H3; try congruence.
        exists p; reflexivity.   
      * specialize (vld n0 ltac:(simpl; set_solver)).
        unfold dom_heap in vld. simpl in vld .
        assumption.
  - intros. simpl in *. try discriminate.
  - intros. simpl in *.
    destruct H0 as (dag, (full, vld)).
    destruct (lookup_heap Hp n) eqn:lkupn; inversion H1; subst; split; try split; try assumption; try discriminate.
    unfold term_valid_heap; intros.
    pose proof (full n t' lkupn n0 H0).
    eapply elem_of_dom. 
    destruct H2. unfold lookup_heap in H2.
    destruct (Syntax.H Hp' !! n0); simpl in H2; try congruence.
    eexists; reflexivity.   
Qed. 

Lemma trace_valid_config : 
  forall n t t' Hp Hp' v_size, 
    valid_config (t, Hp, v_size) ->
    multistep_cbn_configuration_contextless n (t, Hp, v_size) = Some (t', Hp', v_size) ->
    valid_config (t', Hp', v_size). 
Proof. 
  induction n; intros t t' Hp Hp' v_size H0 H1; pose proof True as H.  
  - simpl in H1. inversion H1; subst. assumption.
  - simpl in H1. 
    destruct (cbn_contextless_step t Hp v_size) eqn:stepeq; try discriminate.
    destruct p. destruct p.
    pose proof (cbn_contextless_step_same_v_size _ _ _ _ _ _ stepeq).
    subst.  
    pose proof trace_valid_config_step _ _ _ _ _ H0 stepeq.
    eapply IHn; [apply H2|apply H1].
Qed.    

Lemma cbn_reduce_rel_ls_no_heapmod : 
  forall vs t Hp t' Hp', 
    cbn_reduce_rel_ls vs t Hp t' Hp' ->
    Hp = Hp'.
Proof.
  intros vs t Hp t' Hp' H0. induction H0; congruence.
Qed. 

Lemma cbn_step_ls_sound : 
  forall v_size t Hp t' Hp', 
  valid_config (t, Hp, v_size) ->
  cbn_reduce_rel_ls v_size t Hp t' Hp' ->
  HT_unfold_concrete Hp t = HT_unfold_concrete Hp' t'. 
Proof.
  intros v_size t Hp t' Hp' H0 H1. pose proof True as H. induction H1. 
  - do 2 rewrite HT_unfold_concrete_app. 
    rewrite (cbn_reduce_rel_ls_no_heapmod _ _ _ _ _ H1) in *.
    rewrite IHcbn_reduce_rel_ls; try reflexivity.
    destruct H0 as (dag, (full, vld)).
    split; try split; try tauto.
    unfold term_valid_heap. intros.
    eapply (vld n ltac:(simpl; eapply elem_of_union; left; eapply H0)).     
  - eapply HT_unfold_concrete_addr; try eassumption.
Qed. 

Lemma fb_same_heap : 
  forall v_size t Hp t' Hp', 
    cbn_reduce_rel_fb v_size t Hp t' Hp' ->
    Hp = Hp'.
Proof.
  intros v_size t Hp t' Hp' H. induction H.
  - subst. reflexivity.
  - reflexivity.
Qed.       

Lemma cbn_step_fb_sound : 
  forall v_size t Hp t' Hp',
  valid_config (t, Hp, v_size) ->
  is_closed t ->
  heap_closed Hp ->
  cbn_reduce_rel_fb v_size t Hp t' Hp' ->
  forall lt lt', 
  hterm_to_term (HT_unfold_concrete Hp t) = Some lt ->
  hterm_to_term (HT_unfold_concrete Hp' t') = Some lt' ->
  t_step lt = Some lt'.
Proof.
  intros v_size t Hp t' Hp' vconfig tclos hpclos H. induction H; intros lt lt' H0 H1.
  - rewrite HT_unfold_concrete_app in H0. simpl in H0.
    rewrite HT_unfold_concrete_app in H1. simpl in H1.
    destruct (hterm_to_term (HT_unfold_concrete Hp' t2)) eqn:htt2';
    destruct (hterm_to_term (HT_unfold_concrete Hp' t1')) eqn:htt1';
    destruct (hterm_to_term (HT_unfold_concrete Hp t1)) eqn:htt1; 
    destruct (hterm_to_term (HT_unfold_concrete Hp t2)) eqn:htt2; 
    try discriminate. inversion H1; subst. inversion H0; subst.  
    pose proof fb_same_heap _ _ _ _ _ H.
    subst .
    rewrite htt2 in htt2'.
    inversion htt2'; subst.
    pose proof valid_config_app _ _ _ _ vconfig as H2.
    destruct H2 as (H2, H3).
    unfold is_closed in tclos.
    simpl in tclos.
    destruct tclos as (tclos1, tclos2).   
    specialize (IHcbn_reduce_rel_fb H2 ltac:(unfold is_closed; assumption) ltac:(assumption) t3 t0 eq_refl eq_refl).
    destruct t3; simpl in *; try congruence.
    rewrite IHcbn_reduce_rel_fb. reflexivity.        
  - rewrite HT_unfold_concrete_app in H0. simpl in H0.
    destruct (hterm_to_term (HT_unfold_concrete Hp' t2)) eqn:htt2';
    destruct (hterm_to_term (HT_unfold_concrete Hp' (HAbs n' t1'))) eqn:htt1';
    try discriminate.
    inversion H0; subst. simpl.
    unfold HT_unfold_concrete in htt1'. 
    rewrite HT_unfold_abstract_abs in htt1'.
    simpl in htt1'.  
    destruct (hterm_to_term (HT_unfold_abstract (nxt Hp') Hp' t1')) eqn:t1destruct; try discriminate.
    inversion htt1'; subst. rewrite <- H1.
    rewrite HT_unfold_concrete_subst_comm; try assumption.
    unfold HT_unfold_concrete at 2. 
    rewrite (hterm_to_term_subst_comm _ _ _ _ n' htt2' t1destruct).
    reflexivity.  
Qed. 

Lemma cbn_step_sb_sound : 
  forall v_size t Hp t' Hp',
  valid_config (t, Hp, v_size) ->
  is_closed t ->
  heap_closed Hp ->
  cbn_reduce_rel_sb v_size t Hp t' Hp' ->
  forall lt lt', 
  hterm_to_term (HT_unfold_concrete Hp t) = Some lt ->
  hterm_to_term (HT_unfold_concrete Hp' t') = Some lt' ->
  t_step lt = Some lt'.
Proof.
  intros v_size t Hp t' Hp' vconfig tclos hpclos H. induction H; intros lt lt' H0 H1. 
  - rewrite HT_unfold_concrete_app in H0. simpl in H0.
    rewrite HT_unfold_concrete_app in H1. simpl in H1.
    destruct (hterm_to_term (HT_unfold_concrete Hp' t2)) eqn:htt2';
    destruct (hterm_to_term (HT_unfold_concrete Hp' t1')) eqn:htt1';
    destruct (hterm_to_term (HT_unfold_concrete Hp t1)) eqn:htt1; 
    destruct (hterm_to_term (HT_unfold_concrete Hp t2)) eqn:htt2; 
    try discriminate. inversion H1; subst. inversion H0; subst.
    assert ((HT_unfold_concrete Hp t2) = (HT_unfold_concrete Hp' t2)) as uneq.
    {
      pose proof cbn_reduce_rel_sb_insert _ _ _ _ _ H.
      destruct H2 as (t5, (n0, H3)).
      subst.
      unfold HT_unfold_concrete. unfold insert_heap. simpl. unfold lookup_heap.
      simpl. rewrite lookup_insert_ne; try lia.
      pose proof unsquash (wf_dec _ _) (wf Hp) (S (nxt Hp)) ltac:(lia).
      rewrite H2. simpl.
      destruct Hp; simpl.
      destruct nxt.
      - simpl in *. unfold lookup_heap; simpl. rewrite lookup_insert_eq; try lia.
        pose proof unsquash (wf_dec _ _) (wf) 0 ltac:(lia).
        rewrite H4. simpl.
        unfold HT_unfold_concrete in htt2.
        simpl in htt2.
        unfold lookup_heap in htt2. simpl in htt2.
        rewrite H4 in htt2. simpl in htt2.
        symmetry. eapply hterm_to_term_entails_unfold_noop. eassumption.
      - simpl. unfold lookup_heap; simpl. simpl in H2.        
        pose proof unsquash (wf_dec _ _) (wf) (S nxt) ltac:(lia) as H4.
        rewrite H4.
        rewrite lookup_insert_eq; try lia. simpl.
        unfold HT_unfold_concrete in htt2.
        simpl in htt2. unfold lookup_heap in htt2. simpl in htt2. rewrite H4 in htt2.
        simpl in htt2.      
        rewrite (HT_unfold_abstract_domain_gen t2 nxt _ _ htt2 (S nxt) t5 ltac:(lia)).
        eapply HT_unfold_abstract_domain; simpl; intros.
        unfold lookup_heap. simpl.
        rewrite lookup_insert_ne; try lia. reflexivity.       
    }
    rewrite <- uneq in *. 
    rewrite htt2' in htt2. inversion htt2; subst.
    pose proof valid_config_app _ _ _ _ vconfig as H3.
    destruct H3 as (H3, H4).
    unfold is_closed in tclos.
    simpl in tclos.
    destruct tclos as (tclos1, tclos2).
    specialize (IHcbn_reduce_rel_sb H3 ltac:(unfold is_closed; eapply tclos1) hpclos t3 t0 eq_refl eq_refl).
    destruct t3; simpl in *; try congruence.
    rewrite IHcbn_reduce_rel_sb. reflexivity.  
  - rewrite HT_unfold_concrete_app in H0. simpl in H0.
    destruct (hterm_to_term (HT_unfold_concrete Hp' t2)) eqn:htt2';
    destruct (hterm_to_term (HT_unfold_concrete Hp' (HAbs n' t1'))) eqn:htt1';
    try discriminate.
    inversion H0; subst. simpl.
    unfold HT_unfold_concrete in htt1'. 
    rewrite HT_unfold_abstract_abs in htt1'.
    simpl in htt1'.  
    destruct (hterm_to_term (HT_unfold_abstract (nxt Hp') Hp' t1')) eqn:t1destruct; try discriminate.
    inversion htt1'; subst. rewrite <- H1.
    rewrite HT_unfold_concrete_subst_comm; try assumption.
    2:{ unfold heap_closed.
      intros n t0 H2. unfold insert_heap, lookup_heap in H2. simpl in H2. destruct (PeanoNat.Nat.eq_dec (nxt Hp') n); subst.
      - rewrite lookup_insert_eq in H2. simpl in H2. inversion H2; subst.
        unfold is_closed in tclos. simpl in tclos. destruct tclos as (tclos1, tclos2).
        eapply tclos2.
      - rewrite lookup_insert_ne in H2; try congruence.
        eapply (hpclos n t0 H2). }
    unfold HT_unfold_concrete at 1.
    simpl.
    unfold lookup_heap. simpl.
    rewrite lookup_insert_ne; try lia.     
    destruct Hp'. simpl.
    pose proof unsquash (wf_dec _ _) wf (S nxt) ltac:(lia) as H3.
    rewrite H3. simpl.
    unfold HT_unfold_concrete.
    simpl.     
    unfold lookup_heap. simpl.
    rewrite lookup_insert_ne; try lia.
    rewrite H3. simpl.      
    set (abr := (Nat.log2_up (card_dom_heap {| H := H2; nxt := nxt; wf := wf |})) ).
    destruct nxt.
    + simpl. unfold insert_heap. unfold lookup_heap. simpl. 
      rewrite lookup_insert_eq. simpl.
      simpl in t1destruct. unfold lookup_heap in t1destruct.
      simpl in t1destruct.   
      pose proof unsquash (wf_dec _ _) wf 0 ltac:(lia) as H4.
      rewrite H4 in t1destruct.
      simpl in t1destruct.
      rewrite (hterm_to_term_entails_unfold_noop t1' t1 t1destruct).
      unfold HT_unfold_concrete in htt2'.
      simpl in htt2'. unfold lookup_heap in htt2'.
      simpl in htt2'. rewrite H4 in htt2'.
      simpl in htt2'.
      symmetry. 
      eapply hterm_to_term_subst_comm; try eassumption.
    + simpl in t1destruct. unfold insert_heap. simpl. unfold lookup_heap.
      simpl. 
      rewrite lookup_insert_eq. simpl.
      unfold lookup_heap in t1destruct; simpl in t1destruct.
      pose proof unsquash (wf_dec _ _) wf (S nxt) ltac:(lia) as H4.
      rewrite H4 in t1destruct. simpl in t1destruct.  
      destruct (nxt =? nxt) eqn:nxteq; [|rewrite Nat.eqb_neq in nxteq; try congruence].
      assert ((HT_unfold_concrete {| H := H2; nxt := S nxt; wf := wf |} t2) = (HT_unfold_abstract nxt 
        {|
        H := <[S nxt:=(t2, abr)]> H2;
        nxt := S (S nxt);
        wf := insert_inc_next {| H := H2; nxt := S nxt; wf := wf |} t2 abr
        |} t2)) as H5.
      {
        unfold HT_unfold_concrete. simpl. 
        unfold lookup_heap. simpl. rewrite H4. simpl.       
        eapply HT_unfold_abstract_domain.
        intros.
        destruct (PeanoNat.Nat.eq_dec n'0 (S nxt)); try lia.
        unfold lookup_heap. simpl. rewrite lookup_insert_ne; try congruence.    
      }
      rewrite <- H5.
      assert ((HT_unfold_abstract nxt
        {|
        H := <[S nxt:=(t2, abr)]> H2;
        nxt := S (S nxt);
        wf := insert_inc_next {| H := H2; nxt := S nxt; wf := wf |} t2 abr
        |} (HTunfold t2 (S nxt) t1')) = (HT_unfold_abstract nxt {| H := H2; nxt := S nxt; wf := wf |} t1')) as H6.
      {
        assert ((HTunfold t2 (S nxt) t1') = t1') as auxeq.
        {
          eapply HT_unfold_abstract_domain_gen; try eassumption. lia.   
        } 
          rewrite auxeq.
          eapply HT_unfold_abstract_domain;
          intros.
          unfold lookup_heap. simpl. rewrite lookup_insert_ne; try lia. reflexivity.    
      }
      rewrite H6 in *.
      unfold HT_unfold_concrete.
      symmetry. eapply hterm_to_term_subst_comm; try eassumption.  
Qed. 

Lemma cbn_step_gc_sound_aux : 
  forall v_size t Hp t' Hp', 
    heap_dag Hp ->
    cbn_reduce_rel_gc v_size t Hp t' Hp' ->
    HT_unfold_concrete Hp t = HT_unfold_concrete Hp' t'.
Proof. 
  intros v_size t Hp t' Hp' dag H.
  inversion H; subst. eapply relevant_addrs_unfolding; try eassumption.  
Qed.    

Lemma maximality_helper : 
  forall Q, 
    (exists n, forall n', n <= n' -> (~Q n')) ->
    (forall n, {Q n} + {~Q n}) -> 
    (exists n, (Q n) /\ forall n', (Q n' -> n' <= n)) \/ forall n, ~Q n.
Proof.
  intros Q H H0.
  revert H0.
  destruct H as (n', H).
  revert H.
  induction n'.
  - intros H H0.
    right. intros n. eapply H. try lia.
  - intros H H0.
    destruct (H0 n') as [sat | unsat].
    + left. exists n'; split; [assumption|].
      intros n'0 H1.
      destruct (Nat.le_dec n'0 n'); try lia.
      specialize (H n'0 ltac:(lia)).
      exfalso; eapply H; assumption.
    + destruct IHn'; try eassumption. 
      * intros n'0 H1. 
        destruct (Nat.eq_dec n' n'0) as [e|i]; subst; try assumption.
        eapply H; try lia.
      * destruct H1 as (n, (H1, H2)).
        left. exists n. split; eassumption.
      * right; intros n.
        eapply H1.
Qed.

Lemma upper_bound_compact :
  forall t Hp,
  (exists n, forall n', n <= n' -> (~~compact_at t Hp n')).
Proof. 
  intros t Hp. exists (nxt Hp). intros n' bnd.
  unfold not. intros cmpct.
  unfold compact_at in cmpct.
  eapply cmpct.
  intros (t0, H).
  pose proof unsquash (wf_dec (Syntax.H Hp) _) (Syntax.wf Hp) n' bnd.
  unfold lookup_heap in H. rewrite H0 in H. simpl in H. discriminate.
Qed.

Lemma upper_bound_decidable :
  forall t Hp,
    forall n,  
    {~compact_at t Hp n} + {~~compact_at t Hp n}.
Proof.
  intros t Hp n.
  unfold compact_at. destruct (lookup_heap Hp n) eqn:lkup; 
  destruct (decide (n ∈ relevant_addresses_abstract (nxt Hp) (addrs t) Hp)) as [inn | outn].
  - right. unfold not. intros H. eapply H. intros; eassumption.
  - left; unfold not; intros H.
    eapply outn; eapply H. eexists; reflexivity.
  - right; unfold not; intros H; eapply H; intros; eassumption.
  - right. unfold not. intros H. eapply H. intros (t0, H0); discriminate.
Qed.  
  

Lemma no_gc_entails_compact : 
  forall v_size t Hp, 
    heap_dag Hp ->
      (forall t' Hp', ~cbn_reduce_rel_gc v_size t Hp t' Hp') ->
      compact_configuration t Hp.
Proof.
  intros v_size t Hp dag cmpct.
  unfold compact_configuration.
  intros n (t0, lkup).
  destruct (decide (n ∈ relevant_addresses_abstract (nxt Hp) (addrs t) Hp)) as [i|o]; [assumption|].
  pose proof maximality_helper (fun n => ~compact_at t Hp n) (upper_bound_compact t Hp) (upper_bound_decidable t Hp) as H.
  destruct H.
  - destruct H as (n', (H, H0)).
    specialize (cmpct t (del_heap Hp n')).   
    exfalso. 
    eapply cmpct.
    econstructor.
    + unfold compact_at in H.
      destruct (lookup_heap Hp n') eqn:lkup'; [eexists; reflexivity|].
      exfalso. eapply H. intros H1.
      destruct H1; discriminate.
    + intros n'0 H1 (t1, H2).
      eapply H0. unfold not. intros H3.
      specialize (H3 ltac:(exists t1; apply H2)).
      set_solver.
    + unfold not. intros H1. eapply H.
      unfold compact_at. intros (t1, H2); eassumption.
  - specialize (H n).
    exfalso; eapply H.
    unfold not; intros H0. specialize (H0 ltac:(exists t0; assumption)).
    set_solver.
Qed. 

Lemma compact_entails_no_gc : 
  forall t Hp, 
    compact_configuration t Hp -> 
    forall v_size t' Hp', 
      ~cbn_reduce_rel_gc v_size t Hp t' Hp'.
Proof.
  unfold not. intros t Hp cc v_size t' Hp' H.
  unfold compact_configuration in cc.
  inversion H; subst.
  destruct H0 as (t0, H0).
  specialize (cc n ltac:(exists t0; apply H0)).
  eapply H2; assumption.
Qed.         

Lemma gc_preserves_valid_config : 
  forall v_size t Hp, 
    valid_config (t, Hp, v_size) ->
    forall t' Hp', 
      cbn_reduce_rel_gc v_size t Hp t' Hp' ->
      valid_config (t', Hp', v_size).
Proof.  
  intros v_size t Hp (dag, (full, vld)) t' Hp' stp.
  inversion stp as [t0 Hp0 n H H0 H1 H2 H3 H4]; subst.
  destruct H as (t0, H).
  unfold valid_config. 
  split; [|split].
  - unfold heap_dag. intros n0 t1 H2 n1 el.
    destruct (Nat.eq_dec n n0); [subst; unfold lookup_heap, del_heap in H2; simpl in H2; rewrite lookup_delete_eq in H2; discriminate|].
    unfold lookup_heap, del_heap in H2. simpl in H2. rewrite lookup_delete_ne in H2; try lia.
    eapply dag; try eassumption.
  - unfold heap_missless. intros n0 t1 lkup n1 el.         
    destruct (Nat.eq_dec n n0); [subst; unfold lookup_heap, del_heap in lkup; simpl in lkup; rewrite lookup_delete_eq in lkup; discriminate|].
    unfold lookup_heap, del_heap in lkup. simpl in lkup. rewrite lookup_delete_ne in lkup; try lia.
    specialize (full n0 t1 lkup n1 el).
    destruct full as (t2, full). 
    pose proof dag as dag'. 
    specialize (dag n0 _ lkup _ el).
    exists t2.
    destruct (Nat.eq_dec n n1) as [e|ne]; subst; unfold lookup_heap, del_heap; simpl; [| rewrite lookup_delete_ne; simpl; assumption].
    exfalso. 
    specialize (H0 n0).
    rewrite H in full. inversion full; subst. clear full.
    enough (n0 ∉ relevant_addresses_abstract (nxt Hp) (addrs t') Hp) as H2; [specialize (H0 H2 ltac:(exists t1; eapply lkup)); lia|].
    unfold not. intros.
    assert (n0 ≤ nxt Hp) as ineq.
    {
     pose proof unsquash (wf_dec (Syntax.H Hp) (nxt Hp)) (wf Hp) n0.
     destruct (Nat.le_dec n0 (nxt Hp)) as [led|nled]; try lia.
     specialize (H3 ltac:(lia)). 
     rewrite H3 in lkup. simpl in lkup; discriminate.  
    }
    pose proof relevant_addresses_abstract_downward_closed (nxt Hp) n0 n1 t1 Hp (addrs t') dag' ineq lkup H2 el. 
    set_solver.
  - unfold term_valid_heap. intros n0 n0ads. 
    unfold dom_heap. unfold del_heap. simpl.
    rewrite elem_of_dom. unfold is_Some.
    pose proof relevant_addrs_mono_contra _ _ _ _ H1 as H2.
    destruct (Nat.eq_dec n n0) as [eq|neq]; [subst; set_solver| rewrite lookup_delete_ne; try lia]. 
    specialize (vld n0 n0ads).
    unfold dom_heap in vld. eapply elem_of_dom in vld.
    eapply vld.  
Qed. 

Variant step_type : Type :=
| fb : step_type
| sb : step_type
| ls : step_type
| gc : step_type.  

Lemma step_type_dec (x y : step_type) : 
  {x = y} + {~x = y}.
Proof.
  destruct x; destruct y. 
  - left; reflexivity.
  - right; congruence.
  - right; congruence.
  - right; congruence.
  - right; congruence.
  - left; reflexivity.
  - right; congruence.
  - right; congruence.
  - right; congruence.
  - right; congruence.
  - left; reflexivity.
  - right; congruence.
  - right; congruence.
  - right; congruence.
  - right; congruence.
  - left; reflexivity.
Qed. 


Variant cbn_reduce_with_gc (v_size : nat) : step_type -> HTerm -> Heap -> HTerm -> Heap -> Prop :=
| CBN_step_gc_fb : 
  forall t Hp t' Hp', 
    compact_configuration t Hp ->
    cbn_reduce_rel_fb v_size t Hp t' Hp' ->
    cbn_reduce_with_gc v_size fb t Hp t' Hp' 
| CBN_step_gc_hb : 
  forall t Hp t' Hp', 
    compact_configuration t Hp ->
    cbn_reduce_rel_sb v_size t Hp t' Hp' ->
    cbn_reduce_with_gc v_size sb t Hp t' Hp' 
| CBN_step_gc_ls : 
  forall t Hp t' Hp', 
    compact_configuration t Hp ->
    cbn_reduce_rel_ls v_size t Hp t' Hp' ->
    cbn_reduce_with_gc v_size ls t Hp t' Hp'
| CBN_step_gc_gc : 
  forall t Hp t' Hp', 
  cbn_reduce_rel_gc v_size t Hp t' Hp' ->
  cbn_reduce_with_gc v_size gc t Hp t' Hp'. 

Lemma cbn_step_fb_sb_mutex_forward :  
  forall v_size t Hp t' Hp', 
    cbn_reduce_rel_fb v_size t Hp t' Hp' ->
    forall t0 Hp0, 
      ~cbn_reduce_rel_sb v_size t Hp t0 Hp0.
Proof.
  intros v_size t Hp t' Hp' H. induction H.
  - unfold not. intros t0 Hp0 H0.
    inversion H0; subst.
    + eapply IHcbn_reduce_rel_fb; eassumption.
    + inversion H; subst.
  - unfold not. intros t0 Hp0 H0.
    inversion H0; subst; [inversion H6|].
    tauto.
Qed.     

Lemma cbn_step_fb_ls_mutex_forward :  
  forall v_size t Hp t' Hp', 
    cbn_reduce_rel_fb v_size t Hp t' Hp' ->
    forall t0 Hp0, 
      ~cbn_reduce_rel_ls v_size t Hp t0 Hp0.
Proof.
  intros v_size t Hp t' Hp' H. induction H.
  - unfold not. intros t0 Hp0 H0.
    inversion H0; subst.
    + eapply IHcbn_reduce_rel_fb; eassumption.
  - unfold not. intros t0 Hp0 H0.
    inversion H0; subst.
    inversion H6. 
Qed.  

Lemma cbn_step_sb_ls_mutex_forward :  
  forall v_size t Hp t' Hp', 
    cbn_reduce_rel_sb v_size t Hp t' Hp' ->
    forall t0 Hp0, 
      ~cbn_reduce_rel_ls v_size t Hp t0 Hp0.
Proof.
  intros v_size t Hp t' Hp' H. induction H.
  - unfold not. intros t0 Hp0 H0.
    inversion H0; subst.
    + eapply IHcbn_reduce_rel_sb; eassumption.
  - unfold not. intros t0 Hp0 H0.
    inversion H0; subst.
    inversion H6. 
Qed.  

Lemma cbn_reduce_with_gc_det : 
  forall v_size st st' t Hp t0 Hp0 t1 Hp1, 
    cbn_reduce_with_gc v_size st t Hp t0 Hp0 ->
    cbn_reduce_with_gc v_size st' t Hp t1 Hp1 ->
    st = st' /\ t0 = t1 /\ Hp0 = Hp1.
Proof.
  intros v_size st st' t Hp t0 Hp0 t1 Hp1 H H0; inversion H; inversion H0; subst.
  - split; [reflexivity|]. 
    pose proof cbn_reduce_rel_fb_correct _ _ _ _ _ H2.
    pose proof cbn_reduce_rel_fb_correct _ _ _ _ _ H9.
    eapply cbn_reduce_rel_det; eassumption.   
  - exfalso. eapply cbn_step_fb_sb_mutex_forward; eassumption.
  - exfalso. eapply cbn_step_fb_ls_mutex_forward; eassumption.
  - exfalso. eapply compact_entails_no_gc; eassumption.
  - exfalso. eapply cbn_step_fb_sb_mutex_forward; eassumption.
  - split; [reflexivity|]. 
    pose proof cbn_reduce_rel_sb_correct _ _ _ _ _ H2.
    pose proof cbn_reduce_rel_sb_correct _ _ _ _ _ H9.
    eapply cbn_reduce_rel_det; eassumption.   
  - exfalso. eapply cbn_step_sb_ls_mutex_forward; eassumption.
  - exfalso. eapply compact_entails_no_gc; eassumption.
  - exfalso. eapply cbn_step_fb_ls_mutex_forward; eassumption.
  - exfalso. eapply cbn_step_sb_ls_mutex_forward; eassumption.
  - split; [reflexivity|]. 
    pose proof cbn_reduce_rel_ls_correct _ _ _ _ _ H2.
    pose proof cbn_reduce_rel_ls_correct _ _ _ _ _ H9.
    eapply cbn_reduce_rel_det; eassumption.   
  - exfalso. eapply compact_entails_no_gc; eassumption.
  - exfalso. eapply compact_entails_no_gc; eassumption.
  - exfalso. eapply compact_entails_no_gc; eassumption.
  - exfalso. eapply compact_entails_no_gc; eassumption.
  - split; [reflexivity|].
    inversion H1; inversion H7; subst.
    specialize (H3 n0 H12 H10).
    specialize (H11 n H4 H2).
    assert (n0 = n) by lia; subst.
    split; reflexivity.      
Qed.  


Inductive cbn_multistep_reduce_with_gc (v_size : nat) : list step_type -> HTerm -> Heap -> nat -> HTerm -> Heap -> Prop :=
| one_step_with_gc : 
  forall t Hp t' Hp' st, 
    cbn_reduce_with_gc v_size st t Hp t' Hp' ->
    cbn_multistep_reduce_with_gc v_size [st] t Hp 1 t' Hp'
| inductive_step_with_gc :  
  forall n t Hp t0 Hp0 t1 Hp1 lst st, 
    cbn_multistep_reduce_with_gc v_size lst t Hp n t0 Hp0 ->
    cbn_reduce_with_gc v_size st t0 Hp0 t1 Hp1 ->
    cbn_multistep_reduce_with_gc v_size (lst ++ [st]) t Hp (S n) t1 Hp1.

Lemma cbn_multistep_reduce_with_gc_det : 
  forall lst lst' v_size t Hp n t0 Hp0 t1 Hp1, 
    cbn_multistep_reduce_with_gc v_size lst t Hp n t0 Hp0 ->
    cbn_multistep_reduce_with_gc v_size lst' t Hp n t1 Hp1 ->
    lst = lst' /\ t0 = t1 /\ Hp0 = Hp1.
Proof.
  induction lst using rev_ind; induction lst' using rev_ind; intros v_size t Hp n t0 Hp0 t1 Hp1 H H0; try reflexivity.
  - inversion H. subst. eapply app_nil_r_inv in H1. discriminate.
  - inversion H; subst. eapply app_nil_r_inv in H1. discriminate.
  - inversion H0; subst. eapply app_nil_r_inv in H1. discriminate.
  - inversion H; inversion H0; subst.
    + pose proof cbn_reduce_with_gc_det _ _ _ _ _ _ _ _ _ H2 H9 as (e1, (e2, e3)).
      subst. tauto. 
    + assert (n0 = 0) by lia; subst.
      inversion H9.
    + assert (n0 = 0) by lia; subst. inversion H2.
    + inversion H14; subst. clear H14.
      assert (lst0 = lst).
      {
        destruct (step_type_dec x st) as [eq|neq]; [subst|].
        - eapply app_inv_tail; eassumption.
        - exfalso.
          pose proof last_snoc st (lst0).
          pose proof last_snoc x (lst).
          rewrite H1 in H4.
          rewrite H5 in H4. inversion H4; congruence.   
      }
      subst.
      assert (lst1 = lst'). 
      {
        destruct (step_type_dec x0 st0) as [eq|neq]; [subst|].
        - eapply app_inv_tail; eassumption.
        - exfalso.
          pose proof last_snoc st0 (lst1).
          pose proof last_snoc x0 (lst').
          rewrite H9 in H4.
          rewrite H5 in H4. inversion H4; congruence.   
      }
      subst.  
      specialize (IHlst _ _ _ _ _ _ _ _ _ H2 H10).
      destruct IHlst as (e1, (e2, e3)); subst.
      destruct (cbn_reduce_with_gc_det _ _ _ _ _ _ _ _ _ H3 H11) as (e1, (e2, e3)); subst.
      split; [reflexivity|split; reflexivity].  
Qed.   

Inductive cbn_multistep_gc_chain (v_size : nat) : HTerm -> Heap -> nat -> HTerm -> Heap -> Prop :=
| one_gc : 
  forall t Hp t' Hp', 
    cbn_reduce_rel_gc v_size t Hp t' Hp' ->
    cbn_multistep_gc_chain v_size t Hp 1 t' Hp'
| multistep_gc : 
  forall n t Hp t1 Hp1 t2 Hp2, 
    cbn_multistep_gc_chain v_size t Hp n t1 Hp1 ->
    cbn_reduce_rel_gc v_size t1 Hp1 t2 Hp2 ->
    cbn_multistep_gc_chain v_size t Hp (S n) t2 Hp2.

Lemma cbn_multistep_gc_chain_entails_cbn_reduce_with_gc : 
  forall v_size t Hp n t' Hp', 
    cbn_multistep_gc_chain v_size t Hp n t' Hp' ->
    cbn_multistep_reduce_with_gc v_size (repeat gc n) t Hp n t' Hp'.
Proof.
  intros v_size t Hp n t' Hp' H.
  induction H.
  - econstructor. eapply CBN_step_gc_gc. eassumption.
  - simpl.  
    rewrite repeat_cons. 
    econstructor; try eassumption.
    eapply CBN_step_gc_gc. eassumption.
Qed. 

Inductive cbn_multistep_ls_chain (v_size : nat) : HTerm -> Heap -> nat -> HTerm -> Heap -> Prop :=
| one_ls : 
  forall t Hp t' Hp', 
    compact_configuration t Hp ->
    cbn_reduce_rel_ls v_size t Hp t' Hp' ->
    cbn_multistep_ls_chain v_size t Hp 1 t' Hp'
| multistep_ls : 
  forall n t Hp t1 Hp1 t2 Hp2, 
    compact_configuration t1 Hp1 ->
    cbn_multistep_ls_chain v_size t Hp n t1 Hp1 ->
    cbn_reduce_rel_ls v_size t1 Hp1 t2 Hp2 ->
    cbn_multistep_ls_chain v_size t Hp (S n) t2 Hp2.

Lemma cbn_multistep_ls_chain_entails_cbn_reduce_with_gc : 
  forall v_size t Hp n t' Hp', 
    cbn_multistep_ls_chain v_size t Hp n t' Hp' ->
    cbn_multistep_reduce_with_gc v_size (repeat ls n) t Hp n t' Hp'.
Proof.
  intros v_size t Hp n t' Hp' H.
  induction H.
  - econstructor. eapply CBN_step_gc_ls; eassumption.
  - simpl.  
    rewrite repeat_cons. 
    econstructor; try eassumption. eapply CBN_step_gc_ls; try eassumption.
Qed.

Lemma space_bound_unfold_step : 
  forall t n t' v_size Hp, 
    stored_size_sound v_size Hp ->
    lookup_heap Hp n = Some t' ->
    parameterized_size_hterm t Hp v_size ≤ parameterized_size_hterm (HTunfold t' n t) Hp v_size.
Proof.
  induction t; intros n0 t' v_size Hp sss lkup.
  - simpl in *. lia.
  - simpl in *.
    specialize (IHt1 n0 t' v_size Hp sss lkup).
    specialize (IHt2 n0 t' v_size Hp sss lkup).
    lia.
  - simpl in *.
    specialize (IHt n0 t' v_size Hp sss lkup).
    lia.
  - destruct (Nat.eq_dec n0 n); subst; simpl.
    + specialize (sss n). 
      unfold lookup_heap, lookup_heap_full in *.
      destruct (H Hp !! n) eqn:lkups; [|lia].
      destruct p.
      destruct (n =? n) eqn:neq; simpl.
      * specialize (sss _ _ eq_refl).
        simpl in lkup. inversion lkup; subst. assumption.
      * unfold lookup_heap_full. rewrite lkups.
        lia.
    + destruct (lookup_heap_full Hp n) eqn:lkups; [|lia].
      destruct p.
      destruct (n0 =? n) eqn:neq; simpl.
      * eapply Nat.eqb_eq in neq. lia.
      * clear neq. rewrite lkups. lia.
Qed.       

Lemma size_empty_heap_mono : 
  forall t Hp v_size, 
    parameterized_size_hterm t empty_heap v_size <= parameterized_size_hterm t Hp v_size.
Proof.
  induction t; intros Hp v_size.
  - simpl. lia.
  - simpl. 
    specialize (IHt1 Hp v_size).
    specialize (IHt2 Hp v_size).
    lia.
  - simpl.
    specialize (IHt Hp v_size).
    lia.
  - simpl in *.
    unfold lookup_heap_full. unfold empty_heap. simpl.
    rewrite lookup_empty. lia.
Qed. 

Lemma space_bound_pre_helper : 
  forall n v_size t Hp, 
    stored_size_sound v_size Hp ->
    parameterized_size_hterm t Hp v_size ≤ parameterized_size_hterm (HT_unfold_abstract n Hp t) Hp v_size. 
Proof.
  induction n; intros v_size t Hp sss.
  - simpl in *.  
    destruct (lookup_heap Hp 0) eqn:lkup; [|lia].
    eapply space_bound_unfold_step; eassumption.
  - simpl in *.
    destruct (lookup_heap Hp (S n)) eqn:lkup.
    + pose proof space_bound_unfold_step t _ _ _ _ sss lkup.
      enough (parameterized_size_hterm (HTunfold h (S n) t) Hp v_size <= parameterized_size_hterm (HT_unfold_abstract n Hp (HTunfold h (S n) t)) Hp v_size) by lia.
      eapply IHn; eassumption.
    + eapply IHn; eassumption.
Qed.     

Lemma space_bound_term : 
  forall t v_size Hp, 
    (* compact_configuration t Hp -> *)
    stored_size_sound v_size Hp ->
    parameterized_size_hterm t Hp v_size <= (parameterized_size_hterm (HT_unfold_concrete Hp t) Hp v_size).
Proof.
  unfold HT_unfold_concrete; intros; eapply space_bound_pre_helper; eassumption.  
Qed. 
(* 
Lemma space_bound_addrs_abstract : 
  forall n t Hp v_size, 
    heap_dag Hp ->
    compact_configuration_abstract n t Hp ->
    stored_size_sound v_size Hp -> 
    parameterized_size_addresses_abstract n Hp <= parameterized_size_hterm (HT_unfold_abstract n Hp t) Hp v_size.
Proof.
  induction n; intros t Hp v_size dag cc sss.
  - simpl in *. unfold lookup_heap_full, lookup_heap.
    destruct (H Hp !! 0) eqn:lkup.
    + destruct p as (t0, n0). simpl.
      unfold compact_configuration in cc.
      pose proof (sss 0 t0 n0 lkup) as help.
      pose proof space_bound_unfold_step t 0 t0 _ _ sss ltac:(unfold lookup_heap; rewrite lkup; simpl; reflexivity).
      unfold compact_configuration_abstract in cc.
      specialize (cc 0 ltac:(exists t0; unfold lookup_heap; simpl; rewrite lkup; reflexivity)).
      simpl in cc.   
      destruct (decide (0 ∈ addrs t)); [|set_solver].
      pose proof HTunfold_instance_subterm _ _ _ _ e ltac:(unfold lookup_heap; rewrite lkup; simpl; reflexivity) as H0.
      pose proof subterm_size_bound _ _ v_size Hp H0.
      lia.  
    + lia.
  - simpl in *.
    unfold lookup_heap_full, lookup_heap.
    destruct (H Hp !! S n) eqn:lkup; simpl.
    + destruct p as (t0, n0); simpl.
      pose proof cc as cc'. 
      specialize (cc (S n) ltac:(exists t0; unfold lookup_heap; rewrite lkup; simpl; reflexivity)).
      simpl in cc. unfold lookup_heap in cc; rewrite lkup in cc; simpl in cc.
      destruct (decide (S n ∈ addrs t)) as [inn | outn]; 
      [|
        pose proof relevant_addrs_upper_bound _ _ _ _ dag cc as H; destruct H; [lia|set_solver]
      ].
      assert (parameterized_size_hterm t0 Hp v_size + 
        parameterized_size_hterm (HT_unfold_abstract n (del_heap Hp (S n)) t) (del_heap Hp (S n)) v_size
        ≤ parameterized_size_hterm (HT_unfold_abstract n Hp (HTunfold t0 (S n) t)) Hp v_size) as H by admit.
        Search heap_dag. 
        specialize (IHn t (del_heap Hp (S n)) v_size ltac:(eapply delete_preserves_dag; eassumption)).   
      admit.
      (* needs subterm machinery *)
    + eapply IHn; try eassumption.
      unfold compact_configuration_abstract. intros n0 (t0, H).
      specialize (cc n0 ltac:(exists t0; eassumption)).
      simpl in cc. unfold lookup_heap in cc; rewrite lkup in cc; simpl in cc.
      destruct (decide (S n ∈ addrs t)); set_solver. 
Admitted.    

Definition space_bound_heap_ind_principle Hp :=
  forall t v_size, 
    heap_dag Hp ->
    compact_configuration t Hp ->
    stored_size_sound v_size Hp -> 
    parameterized_size_addresses_abstract (nxt Hp) Hp <= parameterized_size_hterm (HT_unfold_abstract (nxt Hp) Hp t) Hp v_size.


Lemma space_bound_addrs : 
  forall Hp t v_size, 
    heap_dag Hp ->
    compact_configuration t Hp ->
    stored_size_sound v_size Hp -> 
    parameterized_size_addresses_abstract (nxt Hp) Hp <= parameterized_size_hterm (HT_unfold_abstract (nxt Hp) Hp t) Hp v_size.
Proof.
  intros Hp. destruct Hp as (Hp, nxt0, bnd). revert bnd. revert Hp.  induction nxt0.
  - intros Hp bnd t v_size dag cc sss. admit. 
  - intros Hp bnd t v_size dag cc sss. unfold nxt. simpl in *.
    unfold lookup_heap, lookup_heap_full. simpl.
    pose proof unsquash (wf_dec _ _ ) bnd (S nxt0) ltac:(lia).
    rewrite H. simpl. destruct nxt0; simpl in *.
    + unfold lookup_heap, lookup_heap_full. simpl.
      destruct (Hp !! 0) eqn:lkup0; [|lia].
      destruct p. simpl. 
      specialize (cc 0 ltac:(exists h; unfold lookup_heap; simpl; rewrite lkup0; reflexivity)).
      simpl in cc. unfold lookup_heap in cc. simpl in cc. 
      rewrite lkup0 in cc.     
      simpl in cc. rewrite H in cc. simpl in cc.
      destruct (decide (1 ∈ addrs t)); 
      destruct (decide (0 ∈ addrs t)) as [inn0 | out0]; try set_solver;
      specialize (sss 0  h n ltac:(unfold lookup_heap_full; simpl; rewrite lkup0; reflexivity)). 
      pose proof subterm_size_bound. 
      admit. admit.
    + simpl in *.
      unfold lookup_heap, lookup_heap_full. simpl.
      assert (Squash (∀ n : nat, S nxt0 ≤ n → delete (S nxt0) Hp !! n = None)) as bnder by admit. 
      destruct (Hp !! S nxt0) eqn:lkup; [destruct p|].
      {
        simpl. 
        assert (heap_dag {| H := delete (S nxt0) Hp; nxt := S nxt0; wf := bnder |}) as dagger by admit.
        assert (compact_configuration (HTunfold h (S nxt0) t)
          {| H := delete (S nxt0) Hp; nxt := S nxt0; wf := bnder |}) as ccer by admit. 
        assert (stored_size_sound v_size {| H := delete (S nxt0) Hp; nxt := S nxt0; wf := bnder |}) as ssser by admit. 
        specialize (IHnxt0 (delete (S nxt0) Hp) bnder (HTunfold h (S nxt0) t) v_size dagger ccer ssser).
        unfold lookup_heap_full, lookup_heap in IHnxt0.
        simpl in IHnxt0.
        rewrite lookup_delete_eq in IHnxt0. simpl in IHnxt0.
        clear ssser ccer dagger H.   

      }



  (* apply (heap_induction space_bound_heap_ind_principle). 
  - unfold space_bound_heap_ind_principle. intros t v_size dag cc sss.
    unfold empty_heap; simpl.
    unfold lookup_heap, lookup_heap_full. simpl. rewrite lookup_empty.
    lia.
  - unfold space_bound_heap_ind_principle.
    intros Hp IH. split.
    + intros H n t0 v_size dag cc sss.           *)























  (* induction n; intros t Hp v_size dag cc sss.
  - simpl in *. unfold lookup_heap_full, lookup_heap.
    destruct (H Hp !! 0) eqn:lkup.
    + destruct p as (t0, n0). simpl.
      unfold compact_configuration in cc.
      pose proof (sss 0 t0 n0 lkup) as help.
      pose proof space_bound_unfold_step t 0 t0 _ _ sss ltac:(unfold lookup_heap; rewrite lkup; simpl; reflexivity).
      admit.
      (* needs subterm machinery *)
    + lia.
  - simpl in *.
    unfold lookup_heap_full, lookup_heap.
    destruct (H Hp !! S n) eqn:lkup; simpl.
    + destruct p as (t0, n0); simpl.
      admit.
      (* needs subterm machinery *)
    + eapply IHn; eassumption.
Admitted.     *)


 *)
