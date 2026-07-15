(******************************************************************************)
(** Regression test for the CXL0 crash post-state.                           *)
(******************************************************************************)

From Top Require Import CXL0.
From Top.hahn Require Import Hahn.

Lemma crash_reaches_computed_poststate c m c' m' i
  (CACHE : c' = upd c i (fun _ => None))
  (NVM : NVM_Tid i -> m' = m)
  (VM : ~ NVM_Tid i -> m' = upd m i (fun _ => 0)) :
  step c m c' m' (Crash i).
Proof.
  eapply step_crash; eauto.
Qed.
