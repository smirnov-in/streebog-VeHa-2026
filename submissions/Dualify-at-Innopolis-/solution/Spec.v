Require Import Task.
From Stdlib Require Import Lia List Utf8 ZArith.
Import ListNotations.
Open Scope Z_scope.

(** Число полных блоков задаёт частное от деления длины на 512. *)
Fixpoint split_blocks (k : nat) (M : list bool) : list (list bool) * list bool :=
  match k with
  | O => ([], M)
  | S i =>
      let '(bs, r) := split_blocks i (skipn 512 M) in
      (firstn 512 M :: bs, r)
  end.

Definition blocks (M : list bool) := split_blocks (length M / 512) M.
Definition last_bits (r : list bool) := r ++ true :: repeat false (511 - length r).

Fixpoint chain_blocks (bs : list (list bool)) (h : V512) (n : nat) : V512 :=
  match bs with
  | [] => h
  | b :: tl => chain_blocks tl (g (of_nat n) (h, toV b)) (n + 512)%nat
  end.

Fixpoint block_sum (bs : list (list bool)) : Z :=
  match bs with
  | [] => 0
  | b :: tl => toZ b + block_sum tl
  end.

Definition checksum_spec (M : list bool) :=
  let '(bs, r) := blocks M in
  block_sum bs + toZ (last_bits r).

(** Счётчик задаётся длиной префикса. Сумму считаем в Z до финализации. *)
Definition H512_spec (M : list bool) : V512 :=
  let '(bs, r) := blocks M in
  let h := chain_blocks bs zero 0 in
  let a := g (of_nat (length (concat bs))) (h, toV (last_bits r)) in
  g zero (g zero (a, of_nat (length M)), repr (checksum_spec M)).

Lemma split_valid : ∀ k M,
  (k * 512 <= length M < k * 512 + 512)%nat →
  let '(bs, r) := split_blocks k M in
  concat bs ++ r = M ∧ Forall (fun b => length b = 512%nat) bs ∧
  (length r < 512)%nat.
Proof.
  induction k as [|k IH]; intros M H.
  - cbn [split_blocks concat app]. split; [reflexivity|].
    split; [constructor|lia].
  - cbn [split_blocks].
    specialize (IH (skipn 512 M) ltac:(rewrite length_skipn; lia)).
    destruct (split_blocks k (skipn 512 M)) as [bs r].
    destruct IH as [E [F R]]. cbn [concat].
    split.
    + rewrite <- app_assoc, E. apply firstn_skipn.
    + split; [constructor|exact R].
      * rewrite length_firstn. lia.
      * exact F.
Qed.

Theorem block_decomposition : ∀ M,
  concat (fst (blocks M)) ++ snd (blocks M) = M ∧
  Forall (fun b => length b = 512%nat) (fst (blocks M)) ∧
  (length (snd (blocks M)) < 512)%nat.
Proof.
  intro M. unfold blocks.
  pose proof (Nat.div_mod (length M) 512 ltac:(lia)) as D.
  pose proof (Nat.mod_upper_bound (length M) 512 ltac:(lia)) as B.
  pose proof (split_valid (length M / 512) M ltac:(lia)) as S.
  now destruct (split_blocks (length M / 512) M).
Qed.

Local Opaque g repr modulus.

Lemma repr_modulo : ∀ x, unsigned (repr x) = x mod modulus.
Proof. Local Transparent repr. reflexivity. Qed.
Local Opaque repr.

Lemma repr_add_mod : ∀ x y, repr x ⊞ repr y = repr (x + y).
Proof.
  intros x y. apply unsigned_inj. unfold add.
  rewrite !repr_modulo. symmetry. apply Z.add_mod.
  pose proof modulus_pos. lia.
Qed.

Lemma counter_add_mod : ∀ n m, of_nat n ⊞ of_nat m = of_nat (n + m).
Proof.
  intros. unfold of_nat. rewrite Nat2Z.inj_add. apply repr_add_mod.
Qed.

(** Инвариант для произвольного начального состояния и полного префикса. *)
Lemma consume_blocks : ∀ bs r,
  Forall (fun b : list bool => length b = 512%nat) bs →
  (length r < 512)%nat →
  ∀ fuel h n s, (length bs <= fuel)%nat →
  consume fuel h (of_nat n) (repr s) (concat bs ++ r) =
    (chain_blocks bs h n, of_nat (n + length (concat bs)),
     repr (s + block_sum bs), r).
Proof.
  intros bs r F R. induction F as [|b bs B F IH]; intros fuel h n s H.
  - cbn [concat app length chain_blocks block_sum].
    rewrite Nat.add_0_r, Z.add_0_r.
    destruct fuel; cbn [consume]; [reflexivity|].
    rewrite (proj2 (Nat.leb_gt _ _) R). reflexivity.
  - destruct fuel as [|f]; [rewrite length_cons in H; lia|].
    cbn [concat chain_blocks block_sum]. rewrite <- app_assoc.
    cbn [consume].
    assert (T : (512 <= length (b ++ concat bs ++ r))%nat)
      by (rewrite length_app, B; lia).
    rewrite (proj2 (Nat.leb_le _ _) T).
    rewrite firstn_app, skipn_app, B, Nat.sub_diag.
    rewrite firstn_all2, skipn_all2 by lia.
    cbn [firstn skipn app]. rewrite app_nil_r, counter_add_mod.
    unfold toV. rewrite repr_add_mod.
    rewrite IH by (rewrite length_cons in H; lia).
    rewrite length_app, B, Nat.add_assoc, Z.add_assoc. reflexivity.
Qed.

Lemma consume_spec : ∀ M,
  let bs := fst (blocks M) in
  consume (length M) zero zero zero M =
    (chain_blocks bs zero 0, of_nat (length (concat bs)),
     repr (block_sum bs), snd (blocks M)).
Proof.
  intro M. destruct (block_decomposition M) as [E [F R]].
  assert (L : (length (fst (blocks M)) <= length M)%nat).
  { pose proof (f_equal (@length bool) E) as D. rewrite length_app in D.
    assert (A : (length (fst (blocks M)) <= length (concat (fst (blocks M))))%nat).
    { clear D E R. induction F; [constructor|].
      cbn [length concat]. rewrite length_app. lia. }
    lia. }
  pose proof (consume_blocks _ _ F R (length M) zero 0 0 L) as C.
  rewrite E, Z.add_0_l in C. exact C.
Qed.

Theorem fuel_sufficient : ∀ M,
  (length (snd (consume (length M) zero zero zero M)) < 512)%nat.
Proof.
  intro M. rewrite consume_spec. exact (proj2 (proj2 (block_decomposition M))).
Qed.

Lemma initial_blocks : ∀ M,
  let bs := fst (blocks M) in
  let r := snd (blocks M) in
  initial M =
    (g (of_nat (length (concat bs))) (chain_blocks bs zero 0, toV (last_bits r)),
     of_nat (length M), repr (checksum_spec M)).
Proof.
  intro M. unfold initial, body, checksum_spec. rewrite consume_spec.
  pose proof (proj1 (block_decomposition M)) as E.
  apply (f_equal (@length bool)) in E. rewrite length_app in E.
  destruct (blocks M) as [bs r]. cbn [fst snd] in *.
  rewrite counter_add_mod, E. unfold toV. rewrite repr_add_mod. reflexivity.
Qed.

Theorem counter_correct : ∀ M, snd (fst (initial M)) = of_nat (length M).
Proof. intro M. rewrite initial_blocks. reflexivity. Qed.

Theorem checksum_correct : ∀ M,
  unsigned (snd (initial M)) = checksum_spec M mod modulus.
Proof. intro M. rewrite initial_blocks. apply repr_modulo. Qed.

Theorem H512_equiv : ∀ M : list bool, H512 M = H512_spec M.
Proof.
  intro M.
  assert (E : H512 M =
    let '(a, n, s) := initial M in g zero (g zero (a, n), s)).
  { unfold H512, initial, body.
    destruct (consume (length M) zero zero zero M) as [[[a n] s] r].
    reflexivity. }
  rewrite E, initial_blocks. unfold H512_spec. now destruct (blocks M).
Qed.
