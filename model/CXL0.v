(******************************************************************************)
(** * CXL0 system   *)
(******************************************************************************)

Set Implicit Arguments.

Require Import PeanoNat Lt Gt.
Require Import Lia.
Require Import FinFun ListDec.
Require Import List.
Import ListNotations.

Require Import Hahn.

Parameter Loc : Type.

Definition Tid := nat.
Parameter NVM_Tid : Tid -> Prop.

Parameter loc_of : Loc -> Tid.

Definition Val := nat.

(******************************************************************************)
(** ** Labels  *)
(******************************************************************************)

Section Labels.

Inductive Lab := 
  | LStore (i:Tid) (x:Loc) (v:Val)
  | RStore (i:Tid) (x:Loc) (v:Val)
  | MStore (i:Tid) (x:Loc) (v:Val)
  | Load   (i:Tid) (x:Loc) (v:Val)
  | LFlush (i:Tid) (x:Loc)
  | RFlush (i:Tid) (x:Loc)
  | Crash  (i:Tid)
  | PCache (i:Tid) (x:Loc)
  | PMem   (x:Loc).

(*
Definition loc_l l :=
  match l with
  | Aload  x _
  | Astore x _
  | Armw   x _ _ => x
  end.

Definition valr_l l :=
  match l with
  | Aload  _ v
  | Armw   _ v _ => v
  | _ => 0 
  end.

Definition valw_l l :=
  match l with
  | Astore _ v
  | Armw   _ _ v => v
  | _ => 0 
  end.

Definition is_r_l l := 
  match l with
  | Aload  _ _ => true
  | Armw   _ _ _ => true
  | _ => false
  end.

Definition is_w_l l := 
  match l with
  | Astore  _ _  => true
   | Armw   _ _ _ => true
  | _ => false
  end.

Definition is_rmw_l l := 
  match l with
  | Armw   _ _ _ => true
  | _ => false
  end.

Definition default_lab := Astore X0 0.
*)
End Labels.

(******************************************************************************)
(** ** CXL0 transition system  *)
(******************************************************************************)

Section CXL0.

Definition Cache := Tid -> Loc -> option Val.
Definition Mem := Tid -> Loc -> Val.

Definition cache0 : Cache := fun i => fun x => None.
Definition mem0 : Mem := fun i => fun x => 0.

Inductive step : Cache -> Mem -> Cache -> Mem -> Lab -> Prop :=
| step_lstore c m c' i x v
  (CACHE: c' i = upd (c i) x (Some v))
  (CACHE_OTHER: forall j, j <> i -> c' j = upd (c j) x None)
  : step c m c' m (LStore i x v)
| step_rstore c m c' i x v k
  (LOC : loc_of x = k)
  (CACHE: c' k = upd (c k) x (Some v))
  (CACHE_OTHER: forall j, j <> k -> c' j = upd (c j) x None)
  : step c m c' m (RStore i x v)
| step_mstore c m c' m' i x v k
  (LOC : loc_of x = k)
(*   (CACHE1: c' i = upd (c i) x (Some v))
  (CACHE2: c' k = upd (c k) x (Some v))
  (CACHE_OTHER: forall j, j <> i -> j <> k -> c' j = upd (c j) x None)  *)  
  (CACHE: forall j, c' j = upd (c j) x None)
  (MEM: m'= upd m k (upd (m k) x v))
  : step c m c' m' (MStore i x v)
| step_load_from_cache c m c' i x v j
  (VAL: c j x = Some v)
  (CACHE: c' = upd c i (upd (c i) x (Some v)))
  : step c m c' m (Load i x v)
| step_load_from_mem c m i x v k
  (LOC : loc_of x = k)
  (CACHE: forall j, c j x = None)
  (MEM: m k x = v)
(*   (CACHE1: c' i = upd (c i) x (Some v))
  (CACHE2: c' k = upd (c k) x (Some v))
  (CACHE_OTHER: forall j, j <> i -> j <> k -> c' j = upd (c j) x None)
 *)  : step c m c m (Load i x v)
| step_lflush c m i x
  (CACHE: c i x = None)
  : step c m c m (LFlush i x)
| step_rflush c m i x
  (CACHE: forall j, c j x = None)
  : step c m c m (RFlush i x)
| step_crash c m c' m' i
  (CACHE: c' = upd c i (fun x => None))
  (NVM: NVM_Tid i -> m' = m)
  (VM: ~ NVM_Tid i -> m' = upd m i (fun x => 0))
  : step c m c' m' (Crash i)
| step_prop_cache_cache c m c' i x v k
  (NEQ : i <> k)
  (LOC : loc_of x = k)
  (VAL: c i x = Some v)
  (CACHE1: c' i = upd (c i) x None)
  (CACHE2: c' k = upd (c k) x (Some v))
  (CACHE_OTHER: forall j, j <> i -> j <> k -> c' j = upd (c j) x None)
  : step c m c' m (PCache i x)
| step_prop_cache_mem c m c' m' x v k
  (LOC : loc_of x = k)
  (CACHE: c k x = Some v)
  (CACHE': forall j, c' j = upd (c j) x None)
  (MEM: m'= upd m k (upd (m k) x v))
  : step c m c' m' (PMem x)
.

End CXL0.


(******************************************************************************)
(** * Runs   *)
(******************************************************************************)

Section Runs.

Inductive is_silent : Lab -> Prop :=
 | silent_PCache i x : is_silent (PCache i x)
 | silent_PMem x : is_silent (PMem x)
.

Inductive run_1n : 
  Cache -> Mem -> Cache -> Mem -> list Lab -> Prop := 
  | empty_1n : forall c m, run_1n c m c m nil 
  | step_1n  : forall c0 m0 c m c' m' l L, 
                ~ is_silent l ->
                step c0 m0 c m l -> 
                run_1n c m c' m' L -> 
                run_1n c0 m0 c' m' (l :: L)
  | eps_1n   : forall c0 m0 c m c' m' l L, 
                is_silent l ->
                step c0 m0 c m l -> 
                run_1n c m c' m' L -> 
                run_1n c0 m0 c' m' L.

Lemma trans_1n c1 m1 c2 m2 c3 m3 L1 L2 : 
 run_1n c1 m1 c2 m2 L1 -> 
 run_1n c2 m2 c3 m3 L2 -> 
 run_1n c1 m1 c3 m3 (L1 ++ L2).
Proof.
ins; induction H; ins.
- econs; eauto.
- econs; eauto.
Qed.

End Runs.


(******************************************************************************)
(** * Propoerties  *)
(******************************************************************************)

Section Properties.

Lemma RStore_LStore c m c' m' i x v
 (STEP: step c m c' m' (RStore i x v))
  : run_1n c m c' m' [LStore i x v].
Proof.
inversion STEP; desf; clear STEP.
remember (fun j => ifP (j=i) then upd (c i) x (Some v)
                else (upd (c j) x None)) as c1.
eapply step_1n with (c:= c1); eauto.
by intro A; inversion A.
by econs; desf; ins; desf.
destruct (classic (i = loc_of x)); try subst i.
- replace c1 with c'.
  by econs.
  apply functional_extensionality; ins; desf; eauto.
- eapply eps_1n with (l:=(PCache i x)); [vauto| |by econs].
  eapply step_prop_cache_cache; try edone; ins; unfold upd in *; desf.
+ rewrite CACHE_OTHER; try edone.
  apply functional_extensionality; ins; desf; eauto.
+ rewrite CACHE.
  apply functional_extensionality; ins; desf; eauto.
+ rewrite CACHE_OTHER; try edone.
  apply functional_extensionality; ins; desf; eauto.
Qed.

Lemma RStore_LStore_owner c m c' m' k x v (LOC : loc_of x = k)
 (STEP: step c m c' m' (LStore k x v))
  : step c m c' m' (RStore k x v).
Proof.
inversion STEP; desf; clear STEP.
econs; eauto.
Qed.

Lemma MStore_RStore c m c' m' i x v
 (STEP: step c m c' m' (MStore i x v))
  : run_1n c m c' m' [RStore i x v].
Proof.
inversion STEP; desf; clear STEP.
remember (fun j => ifP (j=loc_of x) then upd (c j) x (Some v)
                   else (upd (c j) x None)) as c1.
eapply step_1n with (c:=c1); eauto; desf.
by intro A; inversion A.
by econs; desf; ins; desf.
eapply eps_1n; [apply silent_PMem| |by econs].
eapply step_prop_cache_mem; try edone; ins; unfold upd in *; desf.
+ rewrite CACHE.
  apply functional_extensionality; ins; desf; eauto.
+ rewrite CACHE.
  apply functional_extensionality; ins; desf; eauto.
Qed.

Lemma RFlush_LFlush c m c' m' i x
 (STEP: step c m c' m' (RFlush i x))
  : step c m c' m' (LFlush i x).
Proof.
inversion STEP; desf; clear STEP.
econs; eauto.
Qed.

Lemma RStore_LFlush c m c' m' j x v (NEQ: j <> loc_of x)
 (STEP: step c m c' m' (RStore j x v))
  : step c' m' c' m' (LFlush j x).
Proof.
inversion STEP; desf; clear STEP.
econs; eauto.
rewrite CACHE_OTHER; eauto.
unfold upd; desf; eauto.
Qed.

Lemma MStore_RFlush c m c' m' i x v 
 (STEP: step c m c' m' (MStore i x v))
  : step c' m' c' m' (RFlush i x).
Proof.
inversion STEP; desf; clear STEP.
econs; eauto; ins.
rewrite CACHE; eauto.
unfold upd; desf; eauto.
Qed.

Lemma helper_split1 c m c' m' l1 l2
 (RUN: run_1n c m c' m' [l1 ; l2]) :
  exists cm mm, 
run_1n c m cm mm [l1] /\ run_1n cm mm c' m' [l2].
Proof.
remember [l1;l2] as L.
induction RUN; desf.
- exists c, m.
splits; eauto.
econs; eauto.
econs; eauto.
- specialize (IHRUN eq_refl); desc.
exists cm, mm.
splits; eauto.
vauto.
Qed.

Lemma helper_split2 c m c' m' l
 (RUN: run_1n c m c' m' [l]) :
  exists c1 m1 c2 m2, 
run_1n c m c1 m1 [] /\ 
step c1 m1 c2 m2 l /\
run_1n c2 m2 c' m' [].
Proof.
remember [l] as L.
induction RUN; desf.
- exists c0, m0, c, m.
splits; vauto.
- specialize (IHRUN eq_refl); desc.
exists c1, m1, c2, m2; splits; vauto.
Qed.

Lemma helper_split3 c m c' m' c1 m1
(RUN1: run_1n c m c1 m1 [])
(RUN2: run_1n c1 m1 c' m' []) :
run_1n c m c' m' [].
Proof.
remember [] as L.
induction RUN1; desf.
eapply eps_1n; eauto.
Qed.

Lemma LStore_prop_cache_cache_commute_neq_loc 
 c m c' m' c'' m'' j x v i y
 (NEQ : y <> x)
 (STEP1: step c m c' m' (LStore j x v))
 (STEP2: step c' m' c'' m'' (PCache i y))
 : exists c1 m1, step c m c1 m1 (PCache i y) /\ step c1 m1 c'' m'' (LStore j x v).
Proof.
inversion STEP1; desf. clear STEP1. 
inversion STEP2; desf. clear STEP2.
rename m'' into m. 
exists (fun j => ifP (j=loc_of y) then upd (c j) y (Some v0)
                   else (upd (c j) y None)).
exists m.
split.
- econs; try edone.
  + rewrite <- VAL.
    destruct (classic (i = j)); desf.
    * rewrite CACHE. unfold upd; desf.
    * rewrite CACHE_OTHER. unfold upd; desf. done.
  + desf.
  + desf.
  + ins; desf.
- econs; desf.
  + rewrite CACHE2, CACHE.
    unfold upd; apply functional_extensionality;
    ins; desf.
  + destruct (classic (i = j)); desf.
    * rewrite CACHE1, CACHE. 
      unfold upd; apply functional_extensionality;
      ins; desf.
    * rewrite CACHE_OTHER0, CACHE; eauto.
      unfold upd; apply functional_extensionality;
      ins; desf.
  + ins. desf.
    * rewrite CACHE2, CACHE_OTHER; eauto.
      unfold upd; apply functional_extensionality;
      ins; desf.
    * destruct (classic (i = j0)); desf.
      -- rewrite CACHE1, CACHE_OTHER; eauto.
        unfold upd; apply functional_extensionality;
        ins; desf.
      -- rewrite CACHE_OTHER0, CACHE_OTHER; eauto.
        unfold upd; apply functional_extensionality;
        ins; desf.
Qed.

Lemma LStore_prop_cache_mem_commute_neq_loc 
 c m c' m' c'' m'' j x v y
 (NEQ_LOC : y <> x)
 (STEP1: step c m c' m' (LStore j x v))
 (STEP2: step c' m' c'' m'' (PMem y))
 : exists c1 m1, step c m c1 m1 (PMem y) /\ step c1 m1 c'' m'' (LStore j x v).
Proof.
inversion STEP1; desf. clear STEP1. 
inversion STEP2; desf. clear STEP2. 
rename m' into m.
exists (fun j => upd (c j) y None).
exists (upd m (loc_of y) (upd (m (loc_of y)) y v0)).
split.
- econs; try edone.
    destruct (classic ((loc_of y) = j)); desf.
    * rewrite <- CACHE0. rewrite CACHE.
      unfold upd; desf.
    * rewrite <- CACHE0. rewrite CACHE_OTHER. 
      unfold upd; desf. done.
- econs; desf.
  + rewrite CACHE', CACHE.
    unfold upd; apply functional_extensionality; ins; desf.
  + ins. desf.
    rewrite CACHE', CACHE_OTHER; eauto.
    unfold upd; apply functional_extensionality;
    ins; desf.
Qed.

Lemma RStore_prop_cache_cache_commute_neq_loc 
 c m c' m' c'' m'' j x v i y
 (NEQ : y <> x)
 (STEP1: step c m c' m' (RStore j x v))
 (STEP2: step c' m' c'' m'' (PCache i y))
 : exists c1 m1, step c m c1 m1 (PCache i y) /\ step c1 m1 c'' m'' (RStore j x v).
Proof.
inversion STEP1; desf. clear STEP1. 
inversion STEP2; desf. clear STEP2.
rename m'' into m. 
exists (fun j => ifP (j=loc_of y) then upd (c j) y (Some v0)
                   else (upd (c j) y None)).
exists m.
split.
- econs; try edone.
  + rewrite <- VAL.
    destruct (classic (i = (loc_of x))); desf.
    * rewrite CACHE. unfold upd; desf.
    * rewrite CACHE_OTHER. unfold upd; desf. done.
  + desf.
  + desf.
  + ins; desf.
- econs; desf.
  + rewrite e.
    rewrite CACHE2. rewrite <- e.
    rewrite CACHE.
    unfold upd; apply functional_extensionality;
    ins; desf.
  + destruct (classic (i = (loc_of x))); desf.
    * rewrite CACHE1, CACHE. 
      unfold upd; apply functional_extensionality;
      ins; desf.
    * rewrite CACHE_OTHER0, CACHE; eauto.
      unfold upd; apply functional_extensionality;
      ins; desf.
  + ins. desf.
    * rewrite CACHE2, CACHE_OTHER; eauto.
      unfold upd; apply functional_extensionality;
      ins; desf.
    * destruct (classic (i = j0)); desf.
      -- rewrite CACHE1, CACHE_OTHER; eauto.
        unfold upd; apply functional_extensionality;
        ins; desf.
      -- rewrite CACHE_OTHER0, CACHE_OTHER; eauto.
        unfold upd; apply functional_extensionality;
        ins; desf.
Qed.

Lemma RStore_prop_cache_mem_commute_neq_loc 
 c m c' m' c'' m'' j x v y
 (NEQ : y <> x)
 (STEP1: step c m c' m' (RStore j x v))
 (STEP2: step c' m' c'' m'' (PMem y))
 : exists c1 m1, step c m c1 m1 (PMem y) /\ step c1 m1 c'' m'' (RStore j x v).
Proof.
inversion STEP1; desf. clear STEP1. 
inversion STEP2; desf. clear STEP2. 
rename m' into m.
exists (fun j => upd (c j) y None).
exists (upd m (loc_of y) (upd (m (loc_of y)) y v0)).
split.
- econs; try edone.
    destruct (classic ((loc_of y) = (loc_of x))); desf.
    * rewrite <- CACHE0. rewrite H. rewrite CACHE.
      unfold upd; desf.
    * rewrite <- CACHE0. rewrite CACHE_OTHER. 
      unfold upd; desf. done.
- econs; desf.
  + rewrite CACHE', CACHE.
    unfold upd; apply functional_extensionality; ins; desf.
  + ins. desf.
    rewrite CACHE', CACHE_OTHER; eauto.
    unfold upd; apply functional_extensionality;
    ins; desf.
Qed.

Lemma RStore_LStore_LFlush_helper c m c' m' c'' m'' c''' m''' j x v (NEQ: j <> loc_of x)
 (STEP1: step c m c' m' (LStore j x v))
 (RUN: run_1n c' m' c'' m'' [])
 (STEP2: step c'' m'' c''' m''' (LFlush j x))
  : run_1n c m c''' m''' [RStore j x v].
Proof.
inversion STEP2; desf. clear STEP2.
remember [] as L.
generalize dependent c. generalize dependent m.
induction RUN; desf; ins.
{ exfalso.
  inversion STEP1; desf.
  rewrite CACHE0 in CACHE.
  unfold upd in *; desf. }
specialize (IHRUN eq_refl CACHE).
inversion H; clear H; desf; rename x0 into y.
- destruct (classic (y = x)); desf.
  2 : { eapply LStore_prop_cache_cache_commute_neq_loc in STEP1; try edone; desf.
        clear H0. eapply eps_1n; eauto. econs. }
  inversion STEP1; desf; clear STEP1.
  inversion H0; clear H0; desf.
  destruct (classic (j = i)); desf.
  2: { exfalso.
       rewrite CACHE_OTHER in VAL; try done.
       unfold upd in VAL; desf. eauto. }
  assert (Some v0 = Some v).
  { rewrite <- VAL. rewrite CACHE0. unfold upd; ins; desf. }
  desf.
  eapply step_1n; try edone.
  by intro A; inversion A.
  econs; eauto.
  + rewrite CACHE2.
    rewrite CACHE_OTHER; eauto.
    unfold upd; ins; desf.
    apply functional_extensionality.
    ins; desf.
  + ins.
    destruct (classic (j = i)); desf.
    * rewrite CACHE1, CACHE0.
      unfold upd; ins; desf. apply functional_extensionality; ins; desf.
    * rewrite CACHE_OTHER0, CACHE_OTHER; try done.
      unfold upd; ins; desf. apply functional_extensionality; ins; desf.
- destruct (classic (y = x)); desf.
  2: { eapply LStore_prop_cache_mem_commute_neq_loc in STEP1; try edone; desf.
       clear H0. eapply eps_1n. by apply silent_PMem. edone. eauto. }
  inversion STEP1; desf; clear STEP1.
  inversion H0; clear H0; desf.
  exfalso.
  rewrite CACHE_OTHER in CACHE1; eauto.
  unfold upd in *; desf.
Qed.

Lemma RStore_LStore_LFlush c m c' m' j x v (NEQ: j <> loc_of x)
 (RUN: run_1n c m c' m' [LStore j x v ; LFlush j x])
  : run_1n c m c' m' [RStore j x v].
Proof.
apply helper_split1 in RUN; desc.
apply helper_split2 in RUN; desc.
apply helper_split2 in RUN0; desc.
eapply helper_split3 in RUN0; try edone; clear RUN2.
eapply RStore_LStore_LFlush_helper in RUN1; eauto.
replace [RStore j x v] with ([] ++ [RStore j x v]); [|vauto].
eapply trans_1n; eauto.
replace [RStore j x v] with ([RStore j x v] ++ []); [|vauto].
eapply trans_1n; eauto.
Qed.

Lemma LStore_Pcache_Rstore
 c m c' m' c'' m'' j x v
 (STEP1: step c m c' m' (LStore j x v))
 (STEP2: step c' m' c'' m'' (PCache j x))
 : step c m c'' m'' (RStore j x v).
Proof.
inversion STEP1; desf. clear STEP1.
inversion STEP2; desf. clear STEP2.
assert (Some v0 = Some v).
{ rewrite <- VAL. rewrite CACHE.
  unfold upd; ins; desf. }
econs; eauto.
rewrite CACHE2, CACHE_OTHER; eauto.
by unfold upd; ins; desf; apply functional_extensionality; ins; desf.
ins.
destruct (classic (j = j0)); desf.
- rewrite CACHE1. rewrite CACHE.
by unfold upd; ins; desf; apply functional_extensionality; ins; desf.
- rewrite CACHE_OTHER0; eauto. rewrite CACHE_OTHER; eauto.
by unfold upd; ins; desf; apply functional_extensionality; ins; desf.
Qed.

Lemma MStore_RStore_RFlush_helper c m c' m' c'' m'' c''' m''' i x v
 (STEP1: step c m c' m' (RStore i x v))
 (RUN: run_1n c' m' c'' m'' [])
 (STEP2: step c'' m'' c''' m''' (RFlush i x))
  : run_1n c m c''' m''' [MStore  i x v].
Proof.
inversion STEP2; desf. clear STEP2.
remember [] as L.
generalize dependent c. generalize dependent m.
induction RUN; desf; ins.
{ exfalso.
  inversion STEP1; desf.
  specialize (CACHE (loc_of x)).
  rewrite CACHE0 in CACHE.
  unfold upd in *; desf. }
specialize (IHRUN eq_refl CACHE).
inversion H; clear H; desf; rename x0 into y.
- destruct (classic (y = x)); desf.
  2 : { eapply RStore_prop_cache_cache_commute_neq_loc in STEP1; try edone; desf.
        clear H0. eapply eps_1n; eauto. econs. }
  exfalso.
  inversion STEP1; desf; clear STEP1.
  inversion H0; clear H0; desf.
  rewrite CACHE_OTHER in VAL; eauto.
  unfold upd in VAL; desf.
- destruct (classic (y = x)); desf.
  2 : { eapply RStore_prop_cache_mem_commute_neq_loc in STEP1; try edone; desf.
        clear H0. eapply eps_1n; eauto. econs. }
  inversion STEP1; desf; clear STEP1.
  inversion H0; clear H0; desf.
  assert (Some v0 = Some v); desf.
  { rewrite <- CACHE1. rewrite CACHE0. unfold upd; ins; desf. }
  clear CACHE1.
  rename m0 into m1.
  eapply step_1n; try edone.
  by intro A; inversion A.
  econs; eauto.
ins.
rewrite CACHE'.
destruct (classic (j = loc_of x)); desf.
+ rewrite CACHE0. 
      unfold upd; ins; desf. apply functional_extensionality; ins; desf.
+ rewrite CACHE_OTHER; eauto.
      unfold upd; ins; desf. apply functional_extensionality; ins; desf.
Qed.

Lemma MStore_LStore_RFlush_helper c m c' m' c'' m'' c''' m''' i x v
 (STEP1: step c m c' m' (LStore i x v))
 (RUN: run_1n c' m' c'' m'' [])
 (STEP2: step c'' m'' c''' m''' (RFlush i x))
  : run_1n c m c''' m''' [MStore  i x v].
Proof.
inversion STEP2; desf. clear STEP2.
remember [] as L.
generalize dependent c. generalize dependent m.
induction RUN; desf; ins.
{ exfalso.
  inversion STEP1; desf.
  specialize (CACHE i).
  rewrite CACHE0 in CACHE.
  unfold upd in *; desf. }
inversion H; clear H; desf; rename x0 into y.
- destruct (classic (y = x)); desf.
  2: { eapply LStore_prop_cache_cache_commute_neq_loc in STEP1; try edone; desf.
       clear H0. eapply eps_1n. by apply silent_PCache. edone. eauto. }
  destruct (classic (i0 = i)); desf.
  + eapply MStore_RStore_RFlush_helper; eauto.
    eapply LStore_Pcache_Rstore; eauto.
    econs; eauto.
  + exfalso.
  inversion STEP1; desf; clear STEP1.
  inversion H0; clear H0; desf.
  rewrite CACHE_OTHER in VAL; eauto.
  unfold upd in *; desf.
- destruct (classic (y = x)); desf.
  2: { eapply LStore_prop_cache_mem_commute_neq_loc in STEP1; try edone; desf.
       clear H0. eapply eps_1n. by apply silent_PMem. edone. eauto. }
  eapply step_1n; try edone.
  by intro A; inversion A.
  inversion STEP1; desf; clear STEP1.
  inversion H0; clear H0; desf.
  destruct (classic (i = loc_of x)); desf.
  + econs; eauto.
    * ins. rewrite CACHE'.
      destruct (classic (j = loc_of x)); desf.
      -- rewrite CACHE0.
         unfold upd; ins; desf. apply functional_extensionality; ins; desf.
      -- rewrite CACHE_OTHER; eauto.
         unfold upd; ins; desf. apply functional_extensionality; ins; desf.
    * assert (Some v0 = Some v); desf.
      rewrite <- CACHE1. rewrite CACHE0. unfold upd; ins; desf.
  + exfalso. rewrite CACHE_OTHER in CACHE1; eauto. unfold upd in *; desf.
Qed.


Lemma MStore_LStore_RFlush c m c' m' i x v
 (RUN: run_1n c m c' m' [LStore i x v ; RFlush i x])
  : run_1n c m c' m' [MStore i x v].
Proof.
apply helper_split1 in RUN; desc.
apply helper_split2 in RUN; desc.
apply helper_split2 in RUN0; desc.
eapply helper_split3 in RUN0; try edone; clear RUN2.
eapply MStore_LStore_RFlush_helper in RUN1; eauto.
replace [MStore i x v] with ([] ++ [MStore i x v]); [|vauto].
eapply trans_1n; eauto.
replace [MStore i x v] with ([MStore i x v] ++ []); [|vauto].
eapply trans_1n; eauto.
Qed.

End Properties.


(******************************************************************************)
(** * Invariants  *)
(******************************************************************************)

Section Inv.

Definition inv0 (c : Cache) := 
  forall j1 j2 x v1 v2 (C1: c j1 x = Some v1) (C2: c j2 x = Some v2),
  v1 = v2.

Lemma inv0_init : inv0 cache0.
Proof.
unfold inv0, cache0. ins.
Qed.

Lemma inv0_preserved c m c' m' ol (INV: inv0 c)
  (STEP: step c m c' m' ol)
  : inv0 c'.
Proof.
unfold inv0 in *. ins.
inversion STEP; desf; clear STEP; eauto.
all: try destruct (classic (j1 = i)); desf.
all: try destruct (classic (j2 = i)); desf.
all: try destruct (classic (j1 = loc_of x0)); desf.
all: try destruct (classic (j2 = loc_of x0)); desf.
all: try destruct (classic (i = loc_of x0)); desf.
all: unfold upd in *; desf; eauto 10.
all: try (rewrite CACHE in C1; desf); eauto 10.
all: try (rewrite CACHE in C2; desf); eauto 10.
all: try (rewrite CACHE_OTHER in C1; [desf|by eauto]; eauto 10).
all: try (rewrite CACHE_OTHER in C2; [desf|by eauto]; eauto 10).
all: try (rewrite CACHE_OTHER in C1; [desf|by eauto|by eauto]; eauto 10).
all: try (rewrite CACHE_OTHER in C2; [desf|by eauto|by eauto]; eauto 10).
all: try (rewrite CACHE1 in C1; desf; eauto 10).
all: try (rewrite CACHE1 in C2; desf; eauto 10).
all: try (rewrite CACHE2 in C1; desf; eauto 10).
all: try (rewrite CACHE2 in C2; desf; eauto 10).
all: try (rewrite CACHE' in C1; desf; eauto 10).
all: try (rewrite CACHE' in C2; desf; eauto 10).
Qed.

End Inv.

