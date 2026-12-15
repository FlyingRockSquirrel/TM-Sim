From AbsMach Require Export Syntax Unfolding. 

Section GC. 

Search elem_of. 

Fixpoint relevant_addresses_abstract n ads Hp :=
  match n with
  | 0 => 
    if decide (elem_of 0 ads) then
      match lookup_heap Hp 0 with
      | Some t => union (addrs t) ads
      | None => ads
      end
      else ads
  | S n' =>
    if decide (elem_of (S n') ads) then
      match lookup_heap Hp (S n') with
      | Some t => relevant_addresses_abstract n' (union ads (addrs t)) Hp
      | None => relevant_addresses_abstract n' ads Hp
      end
      else relevant_addresses_abstract n' ads Hp
  end. 

Lemma relevant_addrs_heap_domain :  
  forall n ads Hp Hp', 
    heap_dag Hp ->
    (forall n', 
      n' <= n -> lookup_heap Hp n' = lookup_heap Hp' n') ->
    relevant_addresses_abstract n ads Hp = relevant_addresses_abstract n ads Hp'.
Proof.
  induction n.
  - intros ads Hp Hp' dag lkup.
    eapply set_eq; intros x; split; intros H.
    + unfold relevant_addresses_abstract in *.
      destruct (decide (0 ∈ ads)) as [i|i]; [| assumption]. 
      specialize (lkup 0 ltac:(lia)). rewrite lkup in *.
      destruct (lookup_heap Hp' 0); assumption.
    + unfold relevant_addresses_abstract in *.
      destruct (decide (0 ∈ ads)) as [i|i]; [| assumption]. 
      specialize (lkup 0 ltac:(lia)). rewrite lkup in *.
      destruct (lookup_heap Hp' 0); assumption.
  - intros ads Hp Hp' dag lkup.
    eapply set_eq; intros x; split; intros H.
    + simpl in *. 
      destruct (decide ((S n) ∈ ads)) as [i|i]; [|erewrite <- IHn; try eassumption; intros; eapply lkup; try lia].
      pose proof (lkup (S n) ltac:(lia)) as lkup'. rewrite lkup' in *.
      destruct (lookup_heap Hp' (S n)); erewrite <- IHn; try eassumption; intros; eapply lkup; try lia.
    + simpl in *. 
      destruct (decide ((S n) ∈ ads)) as [i|i]; [|erewrite IHn; try eassumption; intros; eapply lkup; try lia].
      pose proof (lkup (S n) ltac:(lia)) as lkup'. rewrite lkup' in *.
      destruct (lookup_heap Hp' (S n)); erewrite IHn; try eassumption; intros; eapply lkup; try lia.
Qed. 




Fixpoint HT_gc_abstract n t acc : Heap :=
  match n with
  | 0 => 
    match lookup_heap acc 0 with
    | Some t' => if HTerm_eq_dec (HTunfold t' 0 t) t then del_heap acc 0 else acc
    | None => acc
    end
  | S n' => 
    match lookup_heap acc (S n') with
    | Some t' => if HTerm_eq_dec (HTunfold t' (S n') t) t then HT_gc_abstract n' (HTunfold t' (S n') t) (del_heap acc (S n')) else HT_gc_abstract n' (HTunfold t' (S n') t) acc
    | None => HT_gc_abstract n' t acc
    end
  end.

Definition HT_gc_concrete t acc : Heap := HT_gc_abstract (nxt acc) t acc.

Lemma HT_gc_abstract_out_of_domain : 
  forall n t Hp, 
    forall n', 
      n < n' -> 
    lookup_heap (HT_gc_abstract n t Hp) n' = lookup_heap Hp n'. 
Proof.  
  induction n; intros t Hp n' H.
  - simpl. destruct (lookup_heap Hp 0) eqn:lkup.
    + destruct (HTerm_eq_dec (HTunfold h 0 t) t); try reflexivity.
      unfold lookup_heap. unfold del_heap. simpl. rewrite lookup_delete_ne; try lia.
      reflexivity.
    + reflexivity.
  - simpl. destruct (lookup_heap Hp (S n)).
    + destruct (HTerm_eq_dec (HTunfold h (S n) t) t).
      2:{ rewrite IHn; try lia. reflexivity.  }
      assert (lookup_heap Hp n' = lookup_heap (del_heap Hp (S n)) n').
      { unfold lookup_heap, del_heap. simpl. rewrite lookup_delete_ne; try lia. reflexivity. } 
      rewrite H0. apply IHn.  
      lia.
    + apply IHn. lia.   
Qed.   


Lemma gc_preserves_None : 
  forall n n' t Hp,
  lookup_heap Hp n' = None ->
  lookup_heap (HT_gc_abstract n t Hp) n' = None.
Proof.
  induction n; intros.
  - simpl. destruct (lookup_heap Hp 0) eqn:lkup; try assumption.
    destruct (HTerm_eq_dec (HTunfold h 0 t) t); try assumption.
    unfold del_heap. unfold lookup_heap. simpl.
    destruct (PeanoNat.Nat.eq_dec n' 0); subst.
    + rewrite lookup_delete_eq. simpl. reflexivity.
    + rewrite lookup_delete_ne; try congruence.
      apply H.
  - simpl. destruct (lookup_heap Hp (S n)) eqn:lkup.
    + destruct (HTerm_eq_dec (HTunfold h (S n) t) t) eqn:teq.
      * rewrite e. eapply IHn. destruct (PeanoNat.Nat.eq_dec (S n) (n')); subst.
        -- unfold lookup_heap. unfold del_heap. simpl. rewrite lookup_delete_eq.
          simpl. reflexivity.
        -- unfold lookup_heap. unfold del_heap. simpl. rewrite lookup_delete_ne; try congruence. apply H.
      * apply IHn. assumption.    
    + apply IHn; try eassumption.
Qed.           


Lemma unfold_gc_noop : 
  forall n t Hp,
    HT_unfold_abstract n Hp t = HT_unfold_abstract n (HT_gc_abstract n t Hp) t.
Proof.
  induction n; intros t Hp.
  - simpl in *. destruct (lookup_heap Hp 0) eqn:lkup; try congruence.
    + destruct (HTerm_eq_dec (HTunfold h 0 t) t); simpl.
      * unfold lookup_heap. unfold del_heap. simpl.
        rewrite lookup_delete_eq. simpl. assumption.
      * rewrite lkup. reflexivity.
    + rewrite lkup; reflexivity.
  - simpl. destruct (lookup_heap Hp (S n)) eqn:lkup. 
    + destruct (HTerm_eq_dec (HTunfold h (S n) t) t).
      * rewrite e.
        pose proof HT_unfold_abstract_domain n Hp ((del_heap Hp (S n))).
        rewrite H at 1.
        2:{ intros. unfold lookup_heap. unfold del_heap. simpl. rewrite lookup_delete_ne; try lia. reflexivity. }
        pose proof gc_preserves_None n (S n) t (del_heap Hp (S n)) as H1.
        unfold lookup_heap, del_heap in H1. simpl in H1.
        rewrite lookup_delete_eq in H1. simpl in H1.
        specialize (H1 eq_refl).
        unfold lookup_heap. unfold del_heap. rewrite H1. eapply IHn.
      * pose proof HT_gc_abstract_out_of_domain n (HTunfold h (S n) t) Hp (S n) ltac:(lia).
        rewrite H. rewrite lkup. eapply IHn.    
    + rewrite HT_gc_abstract_out_of_domain; try lia.
      rewrite lkup. eapply IHn.
Qed.     

Lemma gc_preserves_nxt :  
  forall n t Hp, 
    nxt Hp = nxt (HT_gc_abstract n t Hp).
Proof.
  induction n; intros t Hp.
  - simpl. destruct (lookup_heap Hp 0); simpl; try reflexivity.
    destruct (HTerm_eq_dec (HTunfold h 0 t) t); try reflexivity.
  - simpl. destruct (lookup_heap Hp (S n)); simpl; try (eapply IHn; eauto).
    destruct (HTerm_eq_dec (HTunfold h (S n) t) t); simpl; try (eapply IHn; eauto).
    assert (nxt Hp = nxt (del_heap Hp (S n))) by (unfold del_heap; simpl; reflexivity).
    rewrite H. eapply IHn.    
Qed. 
 
Lemma unfold_gc_concrete_noop : 
  forall t Hp, 
    HT_unfold_concrete Hp t = HT_unfold_concrete (HT_gc_concrete t Hp) t.
Proof.
  intros. unfold HT_unfold_concrete. unfold HT_gc_concrete.
  rewrite <- gc_preserves_nxt.  
  eapply unfold_gc_noop.
Qed. 

Lemma relevant_addrs_upper_bound : 
  forall n ads Hp n', 
    heap_dag Hp ->
    n' ∈ relevant_addresses_abstract n ads Hp ->
    n' < n \/ n' ∈ ads.
Proof. 
  induction n; intros ads Hp n' dag H.
  - simpl in *. destruct (decide (0 ∈ ads)) as [in0|out0].
    + destruct (lookup_heap Hp 0) eqn:lkup.
      * specialize (dag 0 _ lkup).
        rewrite elem_of_union in H.
        destruct H; [| right; assumption].
        left. specialize (dag _ H). lia.
      * right; assumption.
    + right; assumption.
  - simpl in *.
    destruct (decide (S n ∈ ads)) as [inn|outn].
    + destruct (lookup_heap Hp (S n)) eqn:lkup.
      * specialize (IHn _ _ _ dag H).
        destruct IHn; [left; lia|].
        rewrite elem_of_union in H0.
        destruct H0; [right; assumption|].
        left. specialize (dag (S n) _ lkup _ H0).
        lia.
      * specialize (IHn ads Hp n' dag H).
        destruct IHn; [left; lia|right; assumption].
    + specialize (IHn ads Hp n' dag H).
      destruct IHn; [left; lia|right; assumption].
Qed. 

Lemma relevant_addrs_domain : 
  forall n n' ads Hp, 
    heap_dag Hp ->
    n' ∈ ads ->
    n < n' ->
    forall n0, 
      n0 ∈ (relevant_addresses_abstract n ads Hp) -> 
      n0 ∈ (union (relevant_addresses_abstract n (ads ∖ {[ n' ]}) Hp) {[ n' ]}).
Proof.
  induction n; intros n' ads Hp H H0 H1 n0 H2.
  - simpl in *.
    destruct (lookup_heap Hp 0) eqn:lkup; 
    destruct (decide (0 ∈ ads)) as [oeq|oeq]; 
    destruct (decide (0 ∈ ads ∖ {[n']})) as [oeq'|oeq']; 
    [ | | set_solver | | | | set_solver | ]. 
    + do 2 rewrite elem_of_union.
      rewrite elem_of_union in H2. destruct H2; [left; left; set_solver|].
      destruct (Nat.eq_dec n0 n') as [neq|neq]; [subst; right; set_solver|].
      left. right. set_solver.        
    + rewrite elem_of_difference in oeq'.
      unfold not in oeq'.
      exfalso; eapply oeq'.
      split; [apply oeq|].
      intros H3. rewrite elem_of_singleton in H3. lia.
    + rewrite elem_of_union.
      destruct (Nat.eq_dec n0 n') as [neq|neq]; [subst; right; set_solver|].
      left. rewrite elem_of_difference. split; try assumption.
      rewrite elem_of_singleton. assumption.
    + rewrite elem_of_union.
      destruct (Nat.eq_dec n0 n') as [neq|neq]; [subst; right; set_solver|].
      left. rewrite elem_of_difference. split; try assumption.
      rewrite elem_of_singleton. assumption.
    + rewrite elem_of_union.
      destruct (Nat.eq_dec n0 n') as [neq|neq]; [subst; right; set_solver|].
      left. rewrite elem_of_difference. split; try assumption.
      rewrite elem_of_singleton. assumption.
    + rewrite elem_of_union.
      destruct (Nat.eq_dec n0 n') as [neq|neq]; [subst; right; set_solver|].
      left. rewrite elem_of_difference. split; try assumption.
      rewrite elem_of_singleton. assumption.
  - simpl in *. 
    destruct (lookup_heap Hp (S n)) eqn:lkup; 
    destruct (decide ((S n) ∈ ads)) as [oeq|oeq]; 
    destruct (decide ((S n) ∈ ads ∖ {[n']})) as [oeq'|oeq']; 
    [ | | set_solver | | | | set_solver | ]. 
    + assert ((ads ∖ {[n']} ∪ addrs h) = ((ads ∪ addrs h) ∖ {[n']} )) as commeq.
      {
        eapply set_eq. intros x; split; intros H3.
        - rewrite elem_of_union in H3.
          destruct H3.
          + rewrite elem_of_difference in H3.
            destruct H3 as (H3, H4).
            rewrite elem_of_difference.
            split; try eassumption.
            rewrite elem_of_union; left; eassumption.
          + rewrite elem_of_difference. split; [set_solver|].
            unfold not; intros. rewrite elem_of_singleton in H4.
            subst.
            pose proof H (S n) _ lkup _ H3.
            lia.
        - rewrite elem_of_difference in H3.
          destruct H3 as (H3, H4).
          rewrite elem_of_union in H3; destruct H3; try set_solver.                   
      }  
      rewrite commeq. eapply IHn; try eassumption; try lia; try set_solver.
    + exfalso. eapply oeq'. rewrite elem_of_difference. split; try assumption.
      unfold not; rewrite elem_of_singleton; intros. lia.
    + eapply IHn; try eassumption; try lia; try set_solver.
    + eapply IHn; try eassumption; try lia; try set_solver.
    + eapply IHn; try eassumption; try lia; try set_solver.
    + eapply IHn; try eassumption; try lia; try set_solver.
Qed. 

Lemma relevant_addrs_mono : 
  forall n n' ads Hp, 
    n' ∈ ads ->
    n' ∈ relevant_addresses_abstract n ads Hp.
Proof.
  induction n; intros n' ads Hp lkup.
  - simpl. destruct (lookup_heap Hp 0) eqn:lkup'; destruct (decide (0 ∈ ads)); set_solver.
  - simpl. destruct (lookup_heap Hp (S n)) eqn:lkup'; destruct (decide (S n ∈ ads)); eapply IHn; set_solver.
Qed.    

Lemma gc_abstract_present_addr_unchanged : 
  forall n t Hp n', 
    heap_dag Hp ->
    n' ∈ addrs t ->
    lookup_heap (HT_gc_abstract n t Hp) n' = lookup_heap Hp n'. 
Proof.
  induction n; intros t Hp n' H7 H. 
  - simpl in *.
    destruct (lookup_heap Hp 0) eqn:lkup; try reflexivity.
    destruct (decide (0 ∈ addrs t)) as [in0 | out0]. 
    + subst. pose proof HTunfold_instance _ _ _ _ H7 in0 lkup.
      destruct (HTerm_eq_dec (HTunfold h 0 t) t) as [teq|tneq]; try congruence.
    + pose proof HTunfold_no_instance h _ _ out0 as H0.
      rewrite H0. destruct (HTerm_eq_dec t t); try reflexivity. 
      unfold lookup_heap. unfold del_heap. simpl in *. 
      rewrite lookup_delete_ne; [ reflexivity | ].
      clear e. unfold not. intros. subst. set_solver.
  - simpl.
    destruct (lookup_heap Hp (S n)) eqn:lkup; [|eapply IHn; try eassumption].
    destruct (decide (S n ∈ addrs t)) as [inn | outn].
    + pose proof HTunfold_instance _ _ _ _ H7 inn lkup.
      destruct (HTerm_eq_dec (HTunfold h (S n) t) t) as [teq|tneq]; try congruence. clear H0.
      destruct (Nat.eq_dec n' (S n)).
      * subst. 
        eapply HT_gc_abstract_out_of_domain. lia.  
      * eapply IHn; try eassumption.
        eapply different_addr_unfold_untouched; try assumption.
    + pose proof HTunfold_no_instance h _ _ outn as H0.
      rewrite H0. destruct (HTerm_eq_dec t t); try congruence.  
      clear e.
      rewrite IHn; try eassumption.
      * unfold lookup_heap, del_heap.
        simpl. rewrite lookup_delete_ne; try reflexivity.
        unfold not; intros; subst.  set_solver.     
      * unfold heap_dag. intros n0 t0 lkup' n'0 int0.
        destruct (Nat.eq_dec n0 (S n)) as [seq|sneq]; [subst; unfold lookup_heap, del_heap in lkup'; simpl in lkup'; rewrite lookup_delete_eq in lkup'; simpl in *; discriminate|].
        unfold lookup_heap, del_heap in lkup'; simpl in lkup'.
        rewrite lookup_delete_ne in lkup'; try lia.
        specialize (H7 n0 _ lkup' _ int0). lia.    
Qed. 

Lemma gc_abstract_domain : 
  forall n Hp Hp', 
    (forall n', n' <= n -> lookup_heap Hp n' = lookup_heap Hp' n') ->
  forall t, 
    (forall n', n' <= n -> lookup_heap (HT_gc_abstract n t Hp) n' = lookup_heap (HT_gc_abstract n t Hp') n'). 
Proof.  
  induction n; intros Hp Hp' H t n' ineq.
  - simpl in *.
    assert (n' = 0) by lia. subst.  
    specialize (H 0 ltac:(lia)).
    rewrite H. 
    destruct (lookup_heap Hp' 0) eqn:hp'eq; try congruence.
    destruct (HTerm_eq_dec (HTunfold h 0 t) t); try congruence.
    unfold lookup_heap; unfold del_heap. simpl. do 2 rewrite lookup_delete_eq. reflexivity.      
  - simpl. pose proof (H (S n) ltac:(lia)) as H'.
    rewrite H'. destruct (lookup_heap Hp' (S n)) eqn:lkup. 
    + destruct (HTerm_eq_dec (HTunfold h (S n) t) t) as [teq|tneq].
      * destruct (Nat.eq_dec n' (S n)).
        2: {
          subst. eapply IHn; try eassumption; try lia.
          -- intros n'0 ineq'. destruct (Nat.eq_dec (S n) n'0) as [sneq'|sneq'].
            ++ subst. unfold lookup_heap, del_heap. simpl. do 2 rewrite lookup_delete_eq. reflexivity. 
            ++ unfold lookup_heap, del_heap. simpl. do 2 (rewrite lookup_delete_ne; try lia). eapply H. lia.
        } 
        subst. 
        do 2 (rewrite HT_gc_abstract_out_of_domain; try lia).
        unfold lookup_heap, del_heap. simpl. 
        do 2 (rewrite lookup_delete_eq). reflexivity.
      * destruct (Nat.eq_dec n' (S n)).
        -- subst. 
          do 2 (rewrite HT_gc_abstract_out_of_domain; try lia).
          eapply H; lia.
        -- eapply IHn; try eassumption; try lia.
          intros n'0 ineq'. destruct (Nat.eq_dec (S n) n'0) as [sneq'|sneq'].
          ++ subst. eapply H. lia.
          ++ eapply H. lia.
    + destruct (Nat.eq_dec n' (S n)) as [i|i]. 
      * subst. 
        do 2 (rewrite HT_gc_abstract_out_of_domain; try lia).
        eapply H; lia.
      * eapply IHn; try eassumption; try lia.
        intros n'0 ineq'. destruct (Nat.eq_dec (S n) n'0) as [sneq'|sneq'].
        -- subst. eapply H. lia.
        -- eapply H. lia.
Qed.   

Lemma gc_relevant_addrs_stable : 
  forall n n' t Hp, 
    heap_dag Hp ->
    elem_of n' (relevant_addresses_abstract n (addrs t) Hp) ->
    lookup_heap Hp n' = lookup_heap (HT_gc_abstract n t Hp) n'.
Proof. 
  induction n.
  - intros n' t Hp dag H. 
    unfold relevant_addresses_abstract in H.  
    unfold HT_gc_abstract. 
    destruct (lookup_heap Hp 0) eqn:lkup; [| congruence]. 
    destruct (decide (0 ∈ addrs t)) as [e|e].
    + pose proof HTunfold_instance t 0 Hp h dag e lkup.
      destruct (HTerm_eq_dec (HTunfold h 0 t) t); congruence.
    + pose proof HTunfold_no_instance h 0 t e.
      destruct (HTerm_eq_dec (HTunfold h 0 t) t) as [i|i]; try congruence.
      clear i.
      unfold lookup_heap, del_heap. destruct Hp; simpl.
      rewrite lookup_delete_ne; [reflexivity|].      
      unfold not. intros. subst. set_solver.
  - intros n' t Hp H H0.
    simpl. 
    simpl in H0.
    destruct (lookup_heap Hp (S n)) eqn:lkup;[|destruct (decide (S n ∈ addrs t)); eapply IHn; try eassumption].
    destruct (decide (S n ∈ addrs t)) as [i|i].
    + pose proof HTunfold_instance t _ _ _ H i lkup. 
      destruct (HTerm_eq_dec (HTunfold h (S n) t) t) as [heq|heq]; try congruence.
      clear heq.
      specialize (IHn n' (HTunfold h (S n) t) Hp H).
      destruct (Nat.eq_dec n' (S n)) as [seq|sneq]; [
        subst; symmetry; eapply HT_gc_abstract_out_of_domain; try lia| ].    
      eapply IHn. 
      pose proof relevant_addrs_domain n (S n) (addrs t ∪ addrs h) Hp H ltac:(set_solver) ltac:(lia) n' H0. 
      rewrite elem_of_union in H2; destruct H2; [|set_solver]. 
      rewrite HTunfold_addrs_explicit; try set_solver.  
      unfold not. intros.
      specialize (H (S n) h lkup (S n) H3).
      lia.   
    + pose proof HTunfold_no_instance h (S n) t i.
      destruct (HTerm_eq_dec (HTunfold h (S n) t) t) as [heq|heq]; try congruence.
      clear heq. 
      specialize (IHn n' t Hp H H0).
      rewrite IHn. rewrite H1.
      pose proof relevant_addrs_upper_bound _ _ _ _ H H0. 
      destruct H2.
      * eapply gc_abstract_domain; try lia.
        intros n'0 ineq.
        unfold lookup_heap, del_heap.
        simpl. rewrite lookup_delete_ne; try lia.
        reflexivity.     
      * rewrite gc_abstract_present_addr_unchanged; try assumption.
        rewrite gc_abstract_present_addr_unchanged; try assumption.
        -- unfold lookup_heap; unfold del_heap; simpl.
          rewrite lookup_delete_ne; try reflexivity.
          unfold not; intros; subst. set_solver.
        -- unfold heap_dag. intros n0 t0 lkup' n'0 int0.
          destruct (Nat.eq_dec n0 (S n)) as [seq|sneq]; [subst; unfold lookup_heap, del_heap in lkup'; simpl in lkup'; rewrite lookup_delete_eq in lkup'; simpl in *; discriminate|].
          unfold lookup_heap, del_heap in lkup'; simpl in lkup'.
          rewrite lookup_delete_ne in lkup'; try lia.
          specialize (H n0 _ lkup' _ int0). lia.    
Qed. 

Lemma relevant_addrs_mono_general : 
  forall n ads ads' Hp, 
    (forall n', n' ∈ ads -> n' ∈ ads') ->
    forall n', 
      n' ∉ relevant_addresses_abstract n ads' Hp ->
      n' ∉ relevant_addresses_abstract n ads Hp. 
Proof.
  induction n; intros ads ads' Hp H n' H0.
  - simpl in *. destruct (lookup_heap Hp 0) eqn:lkup.
    + destruct (decide (0 ∈ ads)) as [i|o].
      * pose proof (H 0 i) as H1.  
        destruct (decide (0 ∈ ads')); [|set_solver].
        unfold not in *; intros H2.
        eapply H0. rewrite elem_of_union in H2. 
        destruct H2; [set_solver|].
        rewrite elem_of_union; right. eapply H; eassumption.
      * unfold not. intros.
        destruct (decide (0 ∈ ads')); eapply H0; set_solver.
    + destruct (decide (0 ∈ ads)) as [i|o].
      * unfold not; intros.
        eapply H0. specialize (H n' H1).
        destruct (decide (0 ∈ ads')); set_solver.
      * unfold not. intros H1. specialize (H n' H1). destruct (decide (0 ∈ ads')); set_solver.
  - simpl in *. destruct (lookup_heap Hp (S n)) eqn:lkup.
    + destruct (decide (S n ∈ ads')) as [i | o]; destruct (decide (S n ∈ ads)) as [i'|o'].
      * eapply IHn; try eassumption.
        intros n'0 H1. specialize (H n'0).
        set_solver.
      * eapply (IHn _ (ads' ∪ addrs h)); try eassumption.
        intros n'0 H1. specialize (H n'0).
        set_solver.
      * specialize (H (S n)); set_solver.
      * eapply IHn; eassumption.
    + destruct (decide (S n ∈ ads')) as [i | o]; destruct (decide (S n ∈ ads)) as [i'|o']; eapply IHn; try eassumption; set_solver.
Qed.  


Lemma gc_irrelevant_addrs_gone : 
  forall n n' t Hp, 
    heap_dag Hp ->
    n' <= n ->
    ~ elem_of n' (relevant_addresses_abstract n (addrs t) Hp) ->
    lookup_heap (HT_gc_abstract n t Hp) n' = None.
Proof.
  induction n; intros n' t Hp H ineq nin.
  - simpl in *. assert (n' = 0) as n'eq by lia; subst. 
    destruct (lookup_heap Hp 0) eqn:lkup; [|congruence].
    destruct (decide (0 ∈ addrs t)) as [i|i]; [set_solver|].
    destruct (HTerm_eq_dec (HTunfold h 0 t) t) as [i'| i']; [unfold lookup_heap, del_heap; simpl; rewrite lookup_delete_eq; reflexivity|].
    exfalso; eapply i'; eapply HTunfold_no_instance; eassumption.
  - simpl in *; destruct (lookup_heap Hp (S n)) eqn:lkup.
    + destruct (HTerm_eq_dec (HTunfold h (S n) t) t) as [i | i].
      * destruct (decide (S n ∈ addrs t)) as [teq | tneq];[
        pose proof (HTunfold_instance _ _ _ _ H teq lkup); try congruence|].
        rewrite i.
        destruct (Nat.eq_dec (S n) n') as [ n'eq| n'neq]; [subst; eapply gc_preserves_None; unfold lookup_heap, del_heap; simpl; rewrite lookup_delete_eq; reflexivity|].
        eapply IHn; try lia; try eassumption; [eapply delete_preserves_dag; try eassumption|]. 
        erewrite relevant_addrs_heap_domain; try eassumption; [eapply delete_preserves_dag; assumption|].
        intros n'0 H0.
        unfold lookup_heap, del_heap. simpl. rewrite lookup_delete_ne; try lia.
        reflexivity.
      * destruct (decide (S n ∈ addrs t)) as [i'|i']; [|pose proof HTunfold_no_instance h (S n) t i'; congruence].
        eapply IHn; try eassumption.
        -- destruct (Nat.eq_dec n' (S n)) as [j | j]; try lia.
          subst.
          exfalso. eapply nin.
          pose proof relevant_addrs_upper_bound.   
          eapply relevant_addrs_mono. set_solver.
        -- rewrite HTunfold_addrs_explicit; try eassumption;  
          [|unfold not; intros; specialize (H (S n) _ lkup _ H0); ltac:(lia)].
          eapply relevant_addrs_mono_general; try eassumption.
          intros n'0 H0. set_solver.    
    + destruct (Nat.eq_dec n' (S n)) as [i|i].
      * subst. eapply gc_preserves_None. assumption.
      * destruct (decide (S n ∈ addrs t)); eapply IHn; try eassumption; try lia.  
Qed. 

Lemma relevant_addrs_mono_contra : 
  ∀ (n n' : nat) (ads : gset nat) (Hp : Heap),
    n' ∉ relevant_addresses_abstract n ads Hp -> n' ∉ ads. 
Proof.
  intros n n' ads Hp H. unfold not; intros H0.
  eapply H. eapply relevant_addrs_mono. assumption.  
Qed.

Lemma relevant_addrs_unfolding : 
  forall n t Hp, 
    heap_dag Hp ->
    forall n', 
      n' ∉ relevant_addresses_abstract n (addrs t) Hp ->
      HT_unfold_abstract n Hp t = HT_unfold_abstract n (del_heap Hp n') t.
Proof.
  induction n; intros t Hp H n' H0.
  - simpl in *.
    destruct (Nat.eq_dec n' 0) as [i | o]; unfold lookup_heap, del_heap; simpl; [subst; rewrite lookup_delete_eq; simpl| rewrite lookup_delete_ne; try lia; reflexivity].
    unfold lookup_heap in H0.  
    destruct ((Syntax.H Hp !! 0)) eqn:lkup; [|simpl; try reflexivity].
    simpl in *.
    destruct (decide (0 ∈ addrs t)) as [i | o]; [set_solver|].
    rewrite HTunfold_no_instance; eauto.
  - simpl in *.
    destruct (Nat.eq_dec (S n) n') as [e|i];
    destruct (lookup_heap Hp (S n)) eqn:lkup.
    + unfold lookup_heap, del_heap. simpl. 
      subst. rewrite lookup_delete_eq; try lia.
      simpl.
      destruct (decide (S n ∈ addrs t)) as [inn|outn]; [ pose proof relevant_addrs_mono_contra _ _ _ _ H0; try set_solver |].
      rewrite HTunfold_no_instance;[|assumption].
      eapply IHn; try eassumption.
    + unfold lookup_heap, del_heap. simpl. 
      subst. rewrite lookup_delete_eq; try lia.
      simpl.
      destruct (decide (S n ∈ addrs t)) as [inn|outn];
      eapply IHn; try eassumption.
    + unfold lookup_heap, del_heap. simpl. 
      rewrite lookup_delete_ne; try lia. 
      unfold lookup_heap in lkup.
      rewrite lkup.
      destruct (decide (S n ∈ addrs t)) as [inn|outn]; eapply IHn; try eassumption.
      * eapply relevant_addrs_mono_general; try eassumption.
        intros n'0 innie.
        rewrite HTunfold_addrs_explicit in innie; [set_solver | | set_solver].
        unfold not. intros. 
        specialize (H (S n) h lkup _ H1).
        lia.  
      * rewrite HTunfold_no_instance; try eassumption.
    + unfold lookup_heap, del_heap. simpl. 
      rewrite lookup_delete_ne; try lia. 
      unfold lookup_heap in lkup; rewrite lkup. 
      destruct (decide (S n ∈ addrs t)) as [inn|outn]; eapply IHn; try eassumption.
Qed. 
            
Lemma relevant_addresses_abstract_downward_closed : 
  forall n n1 n2 t Hp ads, 
    heap_dag Hp ->
    n1 <= n ->
    lookup_heap Hp n1 = Some t ->
    n1 ∈ relevant_addresses_abstract n ads Hp ->
    n2 ∈ addrs t ->
    n2 ∈ relevant_addresses_abstract n ads Hp.
Proof.
  induction n; intros n1 n2 t Hp ads dag ineq lkup n1elem n2elem.
  - simpl in *.
    assert (n1 = 0) as oeq by lia; subst.
    rewrite lkup in *.
    destruct (decide (0 ∈ ads)) as [i|o]; set_solver.
  - simpl in *.
    destruct (Nat.eq_dec n1 (S n)) as [eq|neq]; [subst|].
    + rewrite lkup in *.
      destruct (decide (S n ∈ ads)) as [inn|outn].
      * eapply relevant_addrs_mono. set_solver.
      * pose proof relevant_addrs_upper_bound n ads Hp (S n) dag n1elem as H.
        destruct H; [lia|set_solver].
    + destruct (decide (S n ∈ ads)) as [inn|outn]; destruct (lookup_heap Hp (S n)) eqn:lkerupper.
      * eapply (IHn n1 n2 t Hp (ads ∪ addrs h) dag ltac:(lia) lkup n1elem n2elem).
      * eapply  (IHn n1 n2 t Hp ads dag ltac:(lia) lkup n1elem n2elem).
      * eapply (IHn n1 n2 t Hp ads dag ltac:(lia) lkup n1elem n2elem).
      * eapply (IHn n1 n2 t Hp ads dag ltac:(lia) lkup n1elem n2elem).
Qed. 

End GC. 

Section Compactness. 

Definition compact_at t Hp : nat -> Prop :=
fun n => 
  (exists t,
  lookup_heap Hp n = Some t) ->
  n ∈ relevant_addresses_abstract (nxt Hp) (addrs t) Hp.

Definition compact_configuration_abstract n' t Hp : Prop :=
  forall n, 
  (exists t,
  lookup_heap Hp n = Some t) ->
  n ∈ relevant_addresses_abstract n' (addrs t) Hp.

(* Lemma compact_configuration_special_case : 
  forall n t Hp, 
    compact_configuration_abstract (S n) t Hp ->
    compact_configuration_abstract n t (del_heap Hp (S n)). 
Proof.
  induction n; intros t Hp H n' (t0, H0).
  - admit.
  - simpl in *.
    unfold compact_configuration_abstract in H.
    destruct (decide (S n ∈ addrs t)) as [inn|outn].
    + unfold lookup_heap, del_heap. simpl. rewrite lookup_delete_ne; try lia.
      destruct (Syntax.H Hp !! S n) eqn:lkup.
      * destruct p; simpl.
        unfold lookup_heap, del_heap in H0.
        simpl in H0.
        destruct (Nat.eq_dec (S (S n)) n'); [unfold lookup_heap in H0; subst; rewrite lookup_delete_eq in H0; simpl; discriminate|].
        rewrite lookup_delete_ne in H0; try lia. 
        specialize (H n' ltac:(exists t0; unfold lookup_heap; apply H0)). 
        simpl in H.     
        destruct (decide (S n ∈ addrs t)); [|set_solver]. 
        unfold lookup_heap in H; rewrite lkup in H; simpl in H.  *)

Definition compact_configuration t Hp : Prop :=
  forall n, 
  (exists t,
  lookup_heap Hp n = Some t) ->
  n ∈ relevant_addresses_abstract (nxt Hp) (addrs t) Hp.


Definition collected_version t Hp Hp' : Prop :=
  (forall n t', 
    lookup_heap Hp' n = Some t' ->
    lookup_heap Hp n = Some t')
    /\
    compact_configuration t Hp'. 

Definition stored_size_sound (v_size : nat) (Hp : Heap) : Prop :=
  forall n t sz, 
    lookup_heap_full Hp n  = Some (t, sz) ->
    sz <= parameterized_size_hterm t Hp v_size. 

End Compactness.  

