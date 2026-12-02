From Stdlib Require Export Nat List Lia StrictProp.          
From stdpp Require Export gmap. 

Set Allow StrictProp.

Section HTerms. 

Inductive HTerm :=
| HVar : nat -> HTerm
| HApp : HTerm -> HTerm -> HTerm
| HAbs : nat -> HTerm -> HTerm
| HAddr : nat -> HTerm.

Fixpoint subst substin substout body :=
match body with
| HVar i =>
  if Nat.eqb i substout then substin else HVar i
| HApp t u => HApp (subst substin substout t) (subst substin substout u)
| HAbs n t => 
  if Nat.eqb n substout then HAbs n t 
    else HAbs n (subst substin substout t)
| HAddr n => HAddr n
end. 

Fixpoint is_closed_aux (vars : list nat) (t : HTerm) : Prop := 
  match t with
  | HVar n => In n vars
  | HApp t1 t2 => is_closed_aux vars t1 /\ is_closed_aux vars t2
  | HAbs n t' => is_closed_aux (n::vars) t'
  | HAddr _ => True
  end.  

Definition is_closed (t : HTerm) : Prop :=
  is_closed_aux nil t. 

Lemma subst_is_closed_noop_aux : 
  forall t n t' aux, 
    ~In n aux ->
    is_closed_aux aux t ->
    subst t' n t = t.
Proof. 
  induction t; intros n' t' aux H H0.
  - simpl in *.
    destruct (n =? n') eqn:neq; simpl; try reflexivity. 
    eapply Nat.eqb_eq in neq. subst.
    exfalso. apply H. apply H0.
  - simpl in *.
    rewrite (IHt1 _ _ aux); try rewrite (IHt2 _ _ aux); try assumption; try tauto.
  - simpl in *. destruct (n =? n') eqn:neq; try reflexivity.
    eapply Nat.eqb_neq in neq.
    rewrite (IHt _ _ (n :: aux)); try reflexivity.
    + unfold not. intros. destruct H1; try congruence.
    + assumption.
  - simpl. reflexivity.        
Qed. 

Lemma subst_is_closed_noop :
  forall t n t', 
    is_closed t ->
      subst t' n t = t.
Proof.
  intros. eapply (subst_is_closed_noop_aux _ _ _ nil).
  - simpl. intros H0. inversion H0.
  - eapply H.
Qed.  

Global Instance HTerm_eq_dec : 
  EqDecision HTerm.
Proof.
  unfold EqDecision. intros. unfold Decision.
  revert x. revert y. 
  induction y; induction x; try (right; congruence).
  - destruct (PeanoNat.Nat.eq_dec n n0); [left|right]; congruence.
  - specialize (IHy1 x1). specialize (IHy2 x2). 
    destruct IHy1; destruct IHy2; try (right; congruence).
    left. congruence.
  - specialize (IHy x).
    destruct (PeanoNat.Nat.eq_dec n n0); [|right]; try congruence.
    subst.
    destruct IHy; [left | right]; try congruence.
  - destruct (PeanoNat.Nat.eq_dec n n0); [left|right]; congruence.
Qed. 

Fixpoint ast_size t : nat :=
  match t with
  | HVar _ => 1
  | HApp t1 t2 => 1 + ast_size t1 + ast_size t2
  | HAbs _ t => 1 + ast_size t
  | HAddr _ => 1
  end.

Fixpoint vars t : gset nat :=
match t with
  | HVar n => union {[n]} ∅
  | HApp t1 t2 => union (vars t1) (vars t2)
  | HAbs n t => union {[n]} (vars t)
  | HAddr _ => ∅
  end.

Fixpoint addrs t : gset nat :=
match t with
  | HVar n => ∅
  | HApp t1 t2 => union (addrs t1) (addrs t2)
  | HAbs n t => (addrs t)
  | HAddr n => union {[n]} ∅
  end.

Inductive Subterm : HTerm -> HTerm -> Prop :=
| HAppSTL :
  forall t1 t2 t_sub, 
    Subterm t_sub t1 ->
    Subterm t_sub (HApp t1 t2)
| HAppSTR : 
  forall t1 t2 t_sub, 
    Subterm t_sub t2 ->
    Subterm t_sub (HApp t1 t2)
| HAbsST : 
  forall n t t_sub, 
    Subterm t_sub t ->
    Subterm t_sub (HAbs n t)
| HReflST : 
  forall t, 
    Subterm t t. 


Lemma subst_addr_subset : 
  forall t1 n t2, 
    forall n', 
      elem_of n' (addrs (subst t2 n t1)) ->
      elem_of n' (addrs (HApp (HAbs n t1) t2)). 
Proof.
  induction t1; pose proof True as H. 
  - simpl. intros. destruct (n =? n0) eqn:neq.
    + rewrite elem_of_union. right. eassumption. 
    + simpl in H0. rewrite elem_of_empty in H0. contradiction.
  - intros. simpl in *.
    specialize (IHt1_1 n t2 n').
    specialize (IHt1_2 n t2 n').
    rewrite elem_of_union in H0.
    destruct H0.
    + specialize (IHt1_1 H0).
      rewrite elem_of_union in IHt1_1.
      destruct IHt1_1.
      * eapply elem_of_union. left. eapply elem_of_union. left; assumption.
      * eapply elem_of_union. right; assumption.
    + specialize (IHt1_2 H0).
      rewrite elem_of_union in IHt1_2.
      destruct IHt1_2.
      * eapply elem_of_union. left. eapply elem_of_union. right. assumption.
      * eapply elem_of_union. right. assumption.
  - intros. simpl in *. destruct (n =? n0) eqn:neq.
    + simpl in H0.  
      eapply elem_of_union. left. assumption.
    + simpl in H0. 
      eapply IHt1; eassumption.
  - intros. simpl in *. eapply elem_of_union. left. assumption.
Qed. 

Lemma subterm_dom_subset : 
  forall t t', 
    Subterm t' t ->
    subseteq (addrs t') (addrs t). 
Proof. 
  induction t; pose proof True as H; intros. 
  - inversion H0; subst. 
    simpl in *.  set_solver. 
  - inversion H0; subst. 
    + simpl.  specialize (IHt1 _ H3).
      set_solver. 
    + simpl in *. specialize (IHt2 _ H3).
      set_solver. 
    + set_solver. 
  - simpl in *. inversion H0; subst; simpl;[ eapply IHt; try eassumption|].
    set_solver. 
  - inversion H0; subst. set_solver. 
Qed.  

End HTerms. 

Section Terms. 

Inductive Term :=
| Var : nat -> Term
| App : Term -> Term -> Term
| Abs : nat -> Term -> Term.

Fixpoint t_subst substin substout body :=
  match body with
  | Var i =>
    if Nat.eqb i substout then substin else Var i
  | App t u => App (t_subst substin substout t) (t_subst substin substout u)
  | Abs n t => 
    if Nat.eqb n substout then Abs n t 
      else Abs n (t_subst substin substout t)
  end. 

Fixpoint t_step t : option Term :=
  match t with
  | App (Abs n t1) t2 => Some (t_subst t2 n t1)
  | App t1 t2 =>
    match t_step t1 with
    | Some t1' => Some (App t1' t2)
    | None => None
    end
  | _ => None
  end.

Fixpoint term_to_hterm (t : Term) : HTerm :=
  match t with
  | Var n => HVar n
  | App t1 t2 => HApp (term_to_hterm t1) (term_to_hterm t2)
  | Abs n t => HAbs n (term_to_hterm t)
  end.

Fixpoint hterm_to_term (t : HTerm) : option Term :=
  match t with
  | HVar n => Some (Var n)
  | HApp t1 t2 => 
    match (hterm_to_term t1, hterm_to_term t2) with
    | (Some t1', Some t2') => Some (App t1' t2')
    | _ => None
    end
  | HAbs n t =>
    match (hterm_to_term t) with
    | Some t' => Some (Abs n t')
    | None => None
    end
  | _ => None
  end.

Lemma term_to_hterm_roundtrip_noop :
  forall t, 
    hterm_to_term (term_to_hterm t) = Some t.
Proof. 
  induction t; simpl; intros.
  - reflexivity.
  - rewrite IHt1; rewrite IHt2. reflexivity.
  - rewrite IHt. reflexivity.
Qed.

Lemma hterm_to_term_roundtrip_noop : 
  forall t t', 
    hterm_to_term t = Some t' ->
    term_to_hterm t' = t.
Proof.
  induction t; intros; simpl in *.
  - inversion H; subst. simpl. reflexivity.
  - destruct (hterm_to_term t1) eqn:t1eq; try discriminate.
    destruct (hterm_to_term t2) eqn:t2eq; try discriminate.
    inversion H; subst.
    specialize (IHt1 _ eq_refl).
    specialize (IHt2 _ eq_refl).
    simpl. subst. congruence.
  - destruct (hterm_to_term t) eqn:teq; try discriminate.
    specialize (IHt _ eq_refl).
    inversion H; subst. simpl. reflexivity.
  - discriminate.
Qed.      

Lemma hterm_to_term_some_clean : 
  forall t t', 
    hterm_to_term t = Some t' ->
    (forall n, n ∉ addrs t).
Proof. 
  induction t; pose proof True as H; intros; simpl; unfold not; intros.
  - set_solver.
  - simpl in H0.   
    destruct (hterm_to_term t1) eqn:t1eq; try discriminate.
    destruct (hterm_to_term t2) eqn:t2eq; try discriminate.
    specialize (IHt1 _ eq_refl n).
    specialize (IHt2 _ eq_refl n).
    set_solver.
  - simpl in H0. destruct (hterm_to_term t) eqn:teq; try discriminate.
    specialize (IHt _ eq_refl n0). set_solver.
  - simpl in H0. discriminate.
Qed. 


Lemma to_term_clean_term : 
  forall t, 
    (forall n, n ∉ addrs t) ->
    exists t', hterm_to_term t = Some t'.
Proof. 
  induction t; intros H.
  - simpl in H. simpl. eexists; reflexivity.
  - simpl in *.
    specialize (IHt1 ltac:(intros; specialize (H n); set_solver)).
    specialize (IHt2 ltac:(intros; specialize (H n); set_solver)).
    destruct IHt1 as (?, IHt1); destruct IHt2 as (?, IHt2).
    rewrite IHt1; rewrite IHt2.
    eexists; reflexivity.
  - simpl in *.  
    specialize (IHt H).
    destruct IHt as (?, IHt).
    rewrite IHt.
    eexists; reflexivity.
  - simpl in H. specialize (H n). set_solver.
Qed.    

Lemma hterm_to_term_subst_comm :
  forall t2 t1 t1' t2' n, 
    hterm_to_term t1 = Some t1' ->
    hterm_to_term t2 = Some t2' ->
    hterm_to_term (subst t1 n t2) = Some (t_subst t1' n t2').
Proof.
  induction t2; intros t1 t1' t2' n' H H0; try discriminate. 
  - simpl in *. inversion H0; subst. unfold t_subst.
    destruct (n =? n') eqn:neq; try assumption.
  - simpl in *.   
    destruct (hterm_to_term t2_1) eqn:t2_1eq; try discriminate.
    destruct (hterm_to_term t2_2) eqn:t2_2eq; try discriminate. 
    inversion H0; subst.
    rewrite (IHt2_1 t1 t1' t n' H eq_refl).
    rewrite (IHt2_2 t1 t1' t0 n' H eq_refl).
    simpl. reflexivity.
  - simpl in *.    
    destruct (hterm_to_term t2) eqn:t2eq; try discriminate.
    inversion H0; subst. simpl.    
    destruct (n =? n') eqn:neq; try congruence; [simpl; rewrite t2eq; reflexivity|]. 
    simpl. 
    rewrite (IHt2 t1 t1' t n' H eq_refl).
    reflexivity.
Qed.   

End Terms. 

Section Heaps. 

Lemma wf_dec (H : gmap nat (HTerm * nat)) : 
  forall nxt, 
  Decision (forall n, nxt <= n -> H !! n  = None).
Proof.
  intros. unfold Decision.
  pose proof set_Exists_dec (C := gset nat) (A := nat) (fun x => nxt <= x) (dom H).
  destruct H0.
  - right. unfold not. intros.
    unfold set_Exists in s.
    destruct s.
    specialize (H0 x).
    destruct H1.
    specialize (H0 H2).
    pose proof elem_of_dom H x.
    destruct H3.
    specialize (H3 H1).
    unfold is_Some in H3.
    destruct H3.
    congruence.
  - left. intros. unfold set_Exists in n. unfold not in n.
    pose proof not_elem_of_dom H n0.
    destruct H1. eapply H1. unfold not. intros. eapply n. exists n0. 
    split; tauto.
Qed.  

Record Heap := 
  { 
    H : gmap nat (HTerm * nat); 
    nxt : nat; 
    wf : Squash (forall n, nxt <= n -> H !! n  = None)
  }. 

  (* Check (_ : EqDecision (gmap nat nat)). *)

Global Instance Heap_eq_dec : 
  EqDecision Heap.
Proof.
  unfold EqDecision.
  intros. unfold Decision. destruct x. destruct y.
  destruct (gmap_eq_dec _ H0 H1); [|right; try congruence].
  destruct (PeanoNat.Nat.eq_dec nxt0 nxt1); [|right].
  2:{ unfold not. intros. eapply n. inversion H2. reflexivity. }
  subst.
  left. reflexivity.
Qed.  


Lemma del_preserves_nxt (H : gmap nat (HTerm * nat)) : 
  forall nxt, 
    Squash (forall n, nxt <= n -> H !! n  = None) ->
    forall n', 
      Squash (forall n, nxt <= n -> (delete n' H) !! n  = None).
Proof.
  intros.
  destruct H0.
  econstructor.
  intros.   
  specialize (e _ H0).
  pose proof PeanoNat.Nat.eq_dec n n'.
  destruct H1.
  - subst. rewrite lookup_delete_eq. reflexivity.
  - rewrite lookup_delete_ne; try congruence.
Qed.   

Definition del_heap (Hp : Heap) n : Heap :=
  {|
    H := delete n (H Hp); 
    nxt := (nxt Hp);
    wf := del_preserves_nxt (H Hp) (nxt Hp) (wf Hp) n
  |}.

Definition lookup_heap Hp n : option HTerm :=
  option_map fst ((H Hp) !! n).

Definition lookup_heap_full Hp n : option (HTerm * nat) :=
  (H Hp) !! n. 

Definition dom_heap Hp :=
  dom (H Hp). 

Definition card_dom_heap Hp :=
  size (dom_heap Hp). 

Lemma insert_inc_next (Hp : Heap) : 
  forall t (n' : nat), 
    Squash (forall n, (S (nxt Hp)) <= n -> (insert (nxt Hp) (t, n') (H Hp)) !! n  = None).
Proof.
  intros. pose proof (wf Hp).
  destruct H0. rename e into H0.
  econstructor. intros.  
  destruct (PeanoNat.Nat.eq_dec n (nxt Hp)).
  - rewrite e in *. lia.
  - destruct (le_lt_dec (nxt Hp) n).
    + specialize (H0 n l).
      rewrite lookup_insert_ne; try congruence.
    + lia.
Qed.

Definition insert_heap (Hp : Heap) t n :=
  {|
    H := insert (nxt Hp) (t, n) (H Hp); 
    nxt := S (nxt Hp);
    wf := insert_inc_next Hp t n
  |}.

Lemma empty_heap_wf : 
  Squash (forall n, 0 <= n -> ((∅ : gmap nat (HTerm * nat))) !! n  = None).
Proof.
  econstructor. intros.
  exact (lookup_empty (M := gmap nat) (A := (HTerm * nat)) n).
Defined. 

(* Search squash.  *)

Definition empty_heap : Heap :=
  {|
    H := ∅;
    nxt := 0;
    wf :=  empty_heap_wf
  |}.

Lemma empty_heap_lookup : 
  forall n, 
    lookup_heap empty_heap n = None. 
Proof. 
  intros. unfold empty_heap. unfold lookup_heap. simpl. rewrite lookup_empty. reflexivity. 
Qed.     

Inductive HeapConstructible : Heap -> Prop :=
  | EmptyConstructible : 
    HeapConstructible empty_heap
  | InsertionConstructible :
    forall Hp t n,
      HeapConstructible Hp ->
      HeapConstructible (insert_heap Hp t n)
  | DeletionConstructible : 
    forall Hp n, 
      HeapConstructible Hp ->
      HeapConstructible (del_heap Hp n).

Lemma Heap_eq_ext : 
  forall Hp Hp',
    (H Hp) = (H Hp') -> (nxt Hp) = (nxt Hp') -> Hp = Hp'.
Proof.
  intros. destruct Hp. destruct Hp'. simpl in *.
  subst.
  reflexivity.
Qed.     
  
Lemma unsquash {P : Prop} (d : Decision P) (s : Squash P) : P.
Proof.
  destruct d; try auto.
  enough sEmpty.
  destruct H0.
  destruct s.
  exfalso; eapply n. eassumption.     
Qed. 

Lemma delete_top_wf (Hp : Heap) : 
  forall n', 
  (nxt Hp) = S n' ->
  Squash (∀ n : nat, (nxt Hp) ≤ n → (H Hp) !! n = None) ->
  Squash (∀ n : nat, n' ≤ n → (H (del_heap Hp (n'))) !! n = None). 
Proof.
  intros.
  destruct H1.
  rename e into H1.
  econstructor.   
  rewrite H0 in *. intros.  
  destruct (PeanoNat.Nat.eq_dec n' n).
  - subst. destruct Hp. simpl. rewrite lookup_delete_eq. reflexivity.
  - specialize (H1 n ltac:(lia)). destruct Hp. simpl.
    rewrite lookup_delete_ne; try congruence.
    simpl in H1. eauto.
Defined.        

Definition delete_top (Hp : Heap) : Heap :=
match (nxt Hp) as y return ((nxt Hp) = y) -> Heap with
  | 0 => (fun _ => Hp)
  | S n => fun heq =>
    {|
      H := (H (del_heap Hp (n)));
      nxt := n;
      wf := (delete_top_wf Hp n heq (wf Hp))
    |}
end eq_refl. 

Lemma all_heaps_constructible :
  forall Hp, 
  HeapConstructible Hp.
Proof.
  intros. destruct Hp. revert wf0. revert H0.
  induction nxt0.
  - intros. 
    assert ({| H := H0; nxt := 0; wf := wf0 |} = empty_heap); [|rewrite H1; econstructor]. 
    unfold empty_heap.
    eapply Heap_eq_ext; simpl; try congruence. 
    pose proof unsquash (wf_dec _ 0) wf0.
    eapply map_eq.
    intros. specialize (H1 i ltac:(lia)).
    rewrite H1.
    rewrite lookup_empty. 
    reflexivity.
  - intros.
    destruct (H0 !! (nxt0)) eqn:heq.
    + pose (delete_top {| H := H0; nxt := S nxt0; wf := wf0 |}) as h0.
      unfold delete_top in h0.
      simpl in h0.
      specialize (IHnxt0 (H h0) (wf h0)).
      unfold h0 in IHnxt0. simpl in IHnxt0.
      destruct p as (p, n'). 
      enough ({| H := H0; nxt := S nxt0; wf := wf0 |} = insert_heap h0 p n').
      {
       rewrite H1. econstructor. unfold h0. eassumption.     
      }
      unfold insert_heap. eapply Heap_eq_ext.
      * simpl. eapply map_eq. intros.
        destruct (PeanoNat.Nat.eq_dec i nxt0).
        -- rewrite lookup_insert. rewrite e. unfold decide. unfold decide_rel. destruct (Nat.eq_dec nxt0 nxt0); try congruence. 
        -- rewrite lookup_insert_ne; try congruence. rewrite lookup_delete_ne; try congruence.
      * simpl. reflexivity.      
    + pose (delete_top {| H := H0; nxt := S nxt0; wf := wf0 |}) as h0.
      unfold delete_top in h0.
      simpl in h0.
      specialize (IHnxt0 (H h0) (wf h0)).
      unfold h0 in IHnxt0. simpl in IHnxt0.
      enough ({| H := H0; nxt := S nxt0; wf := wf0 |} = del_heap (insert_heap h0 (HAddr nxt0) 0) nxt0).
      {
       rewrite H1. econstructor. econstructor. unfold h0. eassumption.     
      }
      unfold insert_heap. unfold del_heap. eapply Heap_eq_ext.
      * simpl. eapply map_eq. intros.
        destruct (PeanoNat.Nat.eq_dec i nxt0).
        -- rewrite lookup_delete; try congruence. rewrite lookup_insert. rewrite e. unfold decide. unfold decide_rel. destruct (Nat.eq_dec nxt0 nxt0); congruence. 
        -- rewrite lookup_delete_ne; try congruence. rewrite lookup_insert_ne; try congruence. rewrite lookup_delete_ne; try congruence.
      * simpl. reflexivity.
Qed. 

Lemma constructible_induction_helper (P : Heap -> Prop) : 
  (forall hp, HeapConstructible hp -> P hp) -> 
  forall hp, P hp.
Proof.
  intros. eapply H0. eapply all_heaps_constructible.
Qed. 


Lemma heap_induction (P : Heap -> Prop) : 
  P empty_heap ->
  (forall Hp,
    P Hp -> ((forall t n, P (insert_heap Hp t n)) /\ (forall n, P (del_heap Hp n)))) ->
  forall Hp, 
  P Hp.
Proof.
  intros. 
  pose proof HeapConstructible_ind.
  specialize (H2 P H0). 
  eapply H2.
  - intros. specialize (H1 Hp0 H4).
    destruct H1. eapply H1.
  - intros. specialize (H1 Hp0 H4).
    destruct H1. eapply H5.
  - eapply all_heaps_constructible.
Qed.  

Lemma card_bound :
forall Hp, 
  card_dom_heap Hp <= nxt Hp.
Proof.
  eapply heap_induction. 
  - unfold empty_heap. simpl. unfold card_dom_heap. unfold dom_heap.
    simpl. rewrite dom_empty. rewrite size_empty. lia.
  - intros. split.
    + intros. unfold insert_heap. simpl. unfold card_dom_heap.
      unfold dom_heap. simpl. rewrite dom_insert. rewrite size_union; destruct Hp.
      { 
        unfold nxt. rewrite size_singleton.  unfold card_dom_heap in H0. unfold dom_heap in H0. simpl in *. lia.  
      }
      unfold nxt.
      unfold H.
      rewrite disjoint_singleton_l.
      eapply not_elem_of_dom.
      eapply (unsquash (wf_dec _ _) (wf0) nxt0 ltac:(lia)).
    + intros. unfold del_heap. simpl. unfold card_dom_heap in *. unfold dom_heap in *. unfold H in *. destruct Hp. unfold nxt in *.
      rewrite dom_delete.    
      rewrite size_difference_alt.
      lia.
Qed. 

Lemma elem_dom_heap_wf : 
  forall Hp n, 
    n ∈ dom_heap Hp ->
    n < nxt Hp. 
Proof. 
  intros. unfold dom_heap in H0. destruct Hp. simpl in *.
  pose proof (unsquash (wf_dec _ _ ) wf0). 
  pose proof elem_of_dom H1 n.
  destruct H3; clear H4.
  specialize (H3 H0). unfold is_Some in H3.
  destruct (Nat.le_dec nxt0 n ).
  + specialize (H2 n l).
    destruct H3. congruence.
  + lia.
Qed.     


Lemma insert_heap_mono : 
  forall n n' Hp t t',
    lookup_heap Hp n = Some t ->
    lookup_heap (insert_heap Hp t' n') n = Some t.
Proof.
  intros.
  destruct Hp; simpl. unfold lookup_heap in *. simpl in *.
  pose proof unsquash (wf_dec _ _) wf0.
  rewrite lookup_insert_ne; try eassumption.
  unfold not. intros.
  specialize (H2 n ltac:(lia)).
  destruct (H1 !! n); simpl in H0; try congruence. 
Qed.  

End Heaps. 

Section Configurations. 

Definition configuration := (HTerm * Heap * nat)%type. 

Definition heap_dag (Hp : Heap) : Prop :=
  forall n t,
  lookup_heap Hp n = Some t ->
  forall n',
  (elem_of n' (addrs t)) ->
  n' < n. 

Definition heap_missless (Hp : Heap) : Prop :=
  forall n t,
    lookup_heap Hp n = Some t ->
      forall n',
        (elem_of n' (addrs t)) ->
        exists t', 
          lookup_heap Hp n' = Some t'.

Definition term_valid_heap t Hp : Prop :=
  forall n, 
    elem_of n (addrs t) ->
    elem_of n (dom_heap Hp).

Definition heap_closed Hp : Prop :=
  forall n t, 
    lookup_heap Hp n = Some t ->
    is_closed t.

 

Definition valid_config (config : configuration) : Prop :=
  let '(t, Hp, v_size) := config in 
  heap_dag (Hp) /\
  heap_missless (Hp) /\
  term_valid_heap t Hp.

Lemma subset_term_valid_heap :
  forall t t' Hp,
  subseteq (addrs t) (addrs t') ->
  term_valid_heap t' Hp ->
  term_valid_heap t Hp. 
Proof. 
  intros. unfold term_valid_heap in *. intros. eapply H1; try eassumption.
  set_solver.
Qed.    

Lemma subterm_term_valid_heap : 
  forall t t' Hp, 
    Subterm t' t ->
    term_valid_heap t Hp ->
    term_valid_heap t' Hp. 
Proof. 
  intros. 
  unfold term_valid_heap in *; intros. 
  pose proof subterm_dom_subset t t' H0.
  specialize (H1 n).
  set_solver. 
Qed.

Lemma app_valid_heap : 
  forall t t' Hp, 
    term_valid_heap t Hp ->
    term_valid_heap t' Hp ->
    term_valid_heap (HApp t t') Hp.
Proof. 
  intros. unfold term_valid_heap in *; intros.
  simpl in *. eapply elem_of_union in H2. destruct H2. 
  + unfold dom_heap in *; destruct Hp; simpl in *. 
    eapply H0; eassumption. 
  + unfold dom_heap in *; destruct Hp; simpl in *. 
    eapply H1; eassumption.
Qed.  

Lemma valid_config_app :  
  forall t1 t2 Hp v_size, 
    valid_config (HApp t1 t2, Hp, v_size) ->
    valid_config (t1, Hp, v_size) /\ valid_config (t2, Hp, v_size).
Proof.
  intros t1 t2 Hp v_size H0. 
  destruct H0 as (dag, (full, vld)).
  split; split; try split; try tauto.
  - unfold term_valid_heap. intros.
    specialize (vld n).
    simpl in vld.
    eapply vld; set_solver.
  - unfold term_valid_heap. intros.
    specialize (vld n).
    simpl in vld.
    eapply vld; set_solver.
Qed. 

Lemma valid_config_abs :  
  forall n t Hp v_size, 
    valid_config (HAbs n t, Hp, v_size) ->
    valid_config (t, Hp, v_size).
Proof.
  intros n t Hp v_size H0. 
  destruct H0 as (dag, (full, vld)).
  split; try split; try tauto.
Qed. 

Fixpoint parameterized_size_hterm t Hp n : nat :=
  match t with
  | HVar _ => Nat.log2_up n
  | HApp t1 t2 => 1 + parameterized_size_hterm t1 Hp n + parameterized_size_hterm t2 Hp n
  | HAbs _ t => 1 + parameterized_size_hterm t Hp n
  | HAddr n => 
    match lookup_heap_full Hp n with
    | Some (_, n') => n'
    | None => 0
    end
  end.

End Configurations. 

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
  unfold HT_unfold_concrete. 
  intros; eapply HT_unfold_abstract_all; try eassumption.
  intros. 
  destruct H0 as (dag, (full, vld)).
  unfold not; intros. 
  specialize (vld n'0 H0).
  unfold dom_heap in vld. destruct Hp; simpl in *.
  pose proof unsquash (wf_dec _ _) wf0.
  specialize (H3 n'0 ltac:(lia)).
  eapply elem_of_dom in vld.
  destruct vld. congruence.
Qed. 

Lemma HTunfold_no_instance : 
forall t n t', 
  n ∉ addrs t' ->
  HTunfold t n t' = t'.
Proof. 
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
  intros. unfold HT_unfold_concrete.
  eapply HT_unfold_abstract_addr; try eassumption.
  destruct H1 as (dag, (full, vld)).
  destruct Hp. simpl in *.
  pose proof unsquash (wf_dec _ _) wf0 n.
  pose proof Nat.le_dec nxt0 n.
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
    rewrite elem_of_singleton in H0.
    subst. destruct (n =? n) eqn:neq; simpl; [eapply set_eq; intros x; split; intros H; try set_solver|rewrite Nat.eqb_neq in neq; congruence].
Qed. 



End Unfolding. 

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
      apply H0.
  - simpl. destruct (lookup_heap Hp (S n)) eqn:lkup.
    + destruct (HTerm_eq_dec (HTunfold h (S n) t) t) eqn:teq.
      * rewrite e. eapply IHn. destruct (PeanoNat.Nat.eq_dec (S n) (n')); subst.
        -- unfold lookup_heap. unfold del_heap. simpl. rewrite lookup_delete_eq.
          simpl. reflexivity.
        -- unfold lookup_heap. unfold del_heap. simpl. rewrite lookup_delete_ne; try congruence. apply H0.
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
        rewrite H0 at 1.
        2:{ intros. unfold lookup_heap. unfold del_heap. simpl. rewrite lookup_delete_ne; try lia. reflexivity. }
        pose proof gc_preserves_None n (S n) t (del_heap Hp (S n)) as H1.
        unfold lookup_heap, del_heap in H1. simpl in H1.
        rewrite lookup_delete_eq in H1. simpl in H1.
        specialize (H1 eq_refl).
        unfold lookup_heap. unfold del_heap. rewrite H1. eapply IHn.
      * pose proof HT_gc_abstract_out_of_domain n (HTunfold h (S n) t) Hp (S n) ltac:(lia).
        rewrite H0. rewrite lkup. eapply IHn.    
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
    rewrite H0. eapply IHn.    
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
        left. specialize (dag _ H0). lia.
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

End GC. 
