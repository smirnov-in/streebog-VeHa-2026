Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith Eqdep_dec PeanoNat.

Import ListNotations.
Open Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответствии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

Definition pad (M : list bool) : list bool :=
  M ++ [true] ++ repeat false ((512 - (length M + 1) mod 512) mod 512)%nat.

Fixpoint split512 (fuel : nat) (xs : list bool) : list (list bool) :=
  match fuel with
  | O   => []
  | S k => firstn 512%nat xs :: split512 k (skipn 512%nat xs)
  end.

Definition step (s : V512 * V512 * V512) (b : list bool) : V512 * V512 * V512 :=
  let '(h, N, Σ) := s in
  let w := toV b in
  (g N (h, w), N ⊞ of_nat 512%nat, Σ ⊞ w).

Definition H512 (M : list bool) : V512 :=
  let r        := (length M mod 512)%nat in
  let nfull    := (length M - r)%nat in
  let fullpart := firstn nfull M in
  let hi       := skipn nfull M in
  let blocks   := split512 (nfull / 512)%nat fullpart in
  let '(h, N, Σ) := fold_left step blocks (zero, zero, zero) in
  let wlast    := toV (pad hi) in
  let h        := g N (h, wlast) in
  let N        := N ⊞ of_nat r in
  let Σ        := Σ ⊞ wlast in
  let h        := g zero (h, N) in
  g zero (h, Σ).

(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

Lemma unsigned_inj' (x y : V512) : unsigned x = unsigned y -> x = y.
Proof.
  destruct x as [xz xpz]. destruct y as [yz ypz]. intro H. simpl in H. subst yz.
  apply (f_equal (exist _ xz)).
  destruct xpz as [a b], ypz as [c d].
  f_equal; unfold Z.lt; apply UIP_dec; decide equality.
Qed.

Lemma xor_self (x : V512) : x ⊕ x = zero.
Proof.
  apply unsigned_inj'. rewrite unsigned_xor, Z.lxor_nilpotent. reflexivity.
Qed.

Lemma xor_cancel (x y : V512) : x ⊕ (x ⊕ y) = y.
Proof.
  apply unsigned_inj'. rewrite !unsigned_xor, <- Z.lxor_assoc.
  now rewrite Z.lxor_nilpotent, Z.lxor_0_l.
Qed.

(* При N = h ключ не зависит от h. Выбираем h так, чтобы
   результат сжатия был нулевым для любого блока m. *)
Definition diagonal_h (m : V512) := E (LPS zero) m ⊕ m.

Lemma g_diagonal (m : V512) : g (diagonal_h m) (diagonal_h m, m) = zero.
Proof.
  unfold g. rewrite (xor_self (diagonal_h m)). unfold diagonal_h.
  rewrite (xor_cancel (E (LPS zero) m) m). apply xor_self.
Qed.

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  exists (diagonal_h zero), (diagonal_h (of_nat 1)),
         (diagonal_h zero, zero), (diagonal_h (of_nat 1), of_nat 1).
  split.
  - intro H.
    pose proof (f_equal (fun p => unsigned (snd (snd p))) H) as Hm.
    change (0 = 1) in Hm. discriminate.
  - now rewrite !g_diagonal.
Qed.

(** В задании 2а значения `N₁` и `N₂` могут различаться. Поэтому полученная
    пара является коллизией отображения `(N, s) ↦ g N s`, но не обязательно
    коллизией какой-либо функции `g N` с фиксированным значением `N`.

    Для редукции в следующем задании требуется найти одно значение `N`
    и различные `s₁`, `s₂`, для которых `g N s₁ = g N s₂`,
    то есть выполняется `collision (g N) s₁ s₂`.
    Именно трудность поиска таких коллизий подразумевается в предположении
    об устойчивости функции сжатия. *)

(**  Для дальнейшего конкретное определение функции `g` не имеет значения.
     Удобно сделать константу `g` непрозрачной, чтобы Rocq не раскрывал её
     при вычислениях. *)

#[local] Opaque g.

(** **  Задание 2б

    Определите функцию редукции `find_collision`.
    Она должна превращать коллизию `M₁`, `M₂` функции `H512`
    в коллизию функции сжатия `g`.
    Здесь `find_collision M₁ M₂ = (N, s₁, s₂)`,
    где `s₁`, `s₂` — коллизия функции `g N`. *)

Record gstep : Type := mkGstep { gs_N : V512; gs_h : V512; gs_m : V512; gs_out : V512 }.

Definition gs_in (s : gstep) : V512 * V512 := (gs_h s, gs_m s).

Definition V512_eqb (x y : V512) : bool := Z.eqb (unsigned x) (unsigned y).

Definition input_eqb (p q : V512 * V512) : bool :=
  V512_eqb (fst p) (fst q) && V512_eqb (snd p) (snd q).

Fixpoint block_chain (bs : list (list bool)) (h N Σ : V512) (acc : list gstep) : list gstep :=
  match bs with
  | [] => acc
  | b :: rest =>
      let w := toV b in
      let h2 := g N (h, w) in
      block_chain rest h2 (N ⊞ of_nat 512%nat) (Σ ⊞ w) (mkGstep N h w h2 :: acc)
  end.

Definition chain (M : list bool) : list gstep :=
  let r        := (length M mod 512)%nat in
  let nfull    := (length M - r)%nat in
  let fullpart := firstn nfull M in
  let hi       := skipn nfull M in
  let blocks   := split512 (nfull / 512)%nat fullpart in
  let acc      := block_chain blocks zero zero zero [] in
  let '(h, N, Σ) := fold_left step blocks (zero, zero, zero) in
  let wlast    := toV (pad hi) in
  let h3       := g N (h, wlast) in
  let N2       := N ⊞ of_nat r in
  let Σ2       := Σ ⊞ wlast in
  let h4       := g zero (h3, N2) in
  let h5       := g zero (h4, Σ2) in
  mkGstep zero h4 Σ2 h5 :: mkGstep zero h3 N2 h4 :: mkGstep N h wlast h3 :: acc.

Fixpoint walk (c1 c2 : list gstep) : V512 * (V512 * V512) * (V512 * V512) :=
  match c1, c2 with
  | s1 :: r1, s2 :: r2 =>
      if input_eqb (gs_in s1) (gs_in s2)
      then walk r1 r2
      else ((gs_N s1, gs_in s1), gs_in s2)
  | _, _ => ((zero, (zero, zero)), (zero, zero))
  end.

Definition find_collision (M₁ M₂ : list bool) :
  V512 * (V512 * V512) * (V512 * V512) :=
  walk (chain M₁) (chain M₂).

(** **  Задание 3

     Докажите корректность функции `find_collision`.
     Это даёт доказательство условной устойчивости к коллизиям функции `H512`:
     если `g` устойчива к коллизиям, то и `H512` тоже. *)

Definition dummy : gstep := mkGstep zero zero zero zero.

Lemma chain_head_out (M : list bool) : gs_out (hd dummy (chain M)) = H512 M.
Proof.
  unfold chain, H512, dummy.
  match goal with |- context [fold_left step ?bs (zero, zero, zero)] =>
    destruct (fold_left step bs (zero, zero, zero)) as [[h N] Σ]
  end.
  cbn [hd gs_out]. reflexivity.
Qed.

Lemma chain_head_N (M : list bool) : gs_N (hd dummy (chain M)) = zero.
Proof.
  unfold chain, dummy.
  match goal with |- context [fold_left step ?bs (zero, zero, zero)] =>
    destruct (fold_left step bs (zero, zero, zero)) as [[h N] Σ]
  end.
  cbn [hd gs_N]. reflexivity.
Qed.

Definition cstep (p : list gstep * (V512 * V512 * V512)) (b : list bool)
  : list gstep * (V512 * V512 * V512) :=
  let '(acc, s) := p in
  let '(h, N, Σ) := s in
  let w := toV b in
  let h2 := g N (h, w) in
  (mkGstep N h w h2 :: acc, (h2, N ⊞ of_nat 512%nat, Σ ⊞ w)).

Lemma block_chain_fold (bs : list (list bool)) (h N Σ : V512) (acc : list gstep) :
  block_chain bs h N Σ acc = fst (fold_left cstep bs (acc, (h, N, Σ))).
Proof.
  revert h N Σ acc.
  induction bs as [| b bs IH]; intros h N Σ acc.
  - reflexivity.
  - cbn [block_chain fold_left cstep].
    rewrite IH. reflexivity.
Qed.

Fixpoint consistent (c : list gstep) : Prop :=
  match c with
  | [] => True
  | s :: r => gs_h s = gs_out (hd dummy r) /\ consistent r
  end.

Lemma block_chain_consistent_acc (bs : list (list bool)) (h N Σ : V512) (acc : list gstep) :
  consistent acc ->
  gs_out (hd dummy acc) = h ->
  consistent (block_chain bs h N Σ acc).
Proof.
  revert h N Σ acc.
  induction bs as [| b bs IH]; intros h N Σ acc Hc Hconn.
  - exact Hc.
  - cbn [block_chain].
    apply IH.
    + cbn [consistent]. split.
      * cbn [gs_h]. symmetry. exact Hconn.
      * exact Hc.
    + cbn [hd gs_out]. reflexivity.
Qed.

Lemma block_chain_consistent (bs : list (list bool)) (N Σ : V512) :
  consistent (block_chain bs zero N Σ []).
Proof.
  apply block_chain_consistent_acc.
  - exact I.
  - cbn [hd gs_out dummy]. reflexivity.
Qed.

Lemma snd_cstep (p : list gstep * (V512 * V512 * V512)) (b : list bool) :
  snd (cstep p b) = step (snd p) b.
Proof.
  destruct p as [acc st]. destruct st as [[h N] Σ]. reflexivity.
Qed.

Lemma cstep_snd (bs : list (list bool)) (acc : list gstep) (st : V512 * V512 * V512) :
  snd (fold_left cstep bs (acc, st)) = fold_left step bs st.
Proof.
  revert acc st.
  induction bs as [| b bs IH]; intros acc st.
  - reflexivity.
  - destruct st as [[h N] Σ].
    cbn [fold_left cstep step]. rewrite IH. reflexivity.
Qed.

Lemma cstep_head (bs : list (list bool)) (acc : list gstep) (st : V512 * V512 * V512) :
  gs_out (hd dummy (fst (fold_left cstep bs (acc, st)))) =
  match bs with
  | [] => gs_out (hd dummy acc)
  | _ :: _ => fst (fst (fold_left step bs st))
  end.
Proof.
  revert acc st.
  induction bs as [| b bs IH]; intros acc st.
  - reflexivity.
  - destruct st as [[h N] Σ].
    cbn [fold_left cstep].
    destruct bs as [| b' bs'].
    + cbn [fold_left cstep step hd gs_out gs_h]. reflexivity.
    + rewrite IH. cbn [fold_left step]. reflexivity.
Qed.

Lemma block_chain_head_out (bs : list (list bool)) (N Σ : V512) :
  gs_out (hd dummy (block_chain bs zero N Σ [])) = fst (fst (fold_left step bs (zero, N, Σ))).
Proof.
  rewrite block_chain_fold.
  rewrite cstep_head.
  destruct bs as [| b bs'].
  - cbn [fold_left hd gs_out dummy]. reflexivity.
  - reflexivity.
Qed.

Lemma chain_consistent (M : list bool) : consistent (chain M).
Proof.
  unfold chain.
  match goal with |- context [fold_left step ?bs (zero, zero, zero)] =>
    destruct (fold_left step bs (zero, zero, zero)) as [[h N] Σ] eqn:E
  end.
  cbn [consistent hd gs_h gs_out].
  pose proof (block_chain_head_out (split512 ((length M - length M mod 512) / 512)
    (firstn (length M - length M mod 512) M)) zero zero) as Hhead.
  rewrite E in Hhead. cbn [fst] in Hhead.
  rewrite <- Hhead.
  repeat split; try reflexivity.
  apply block_chain_consistent.
Qed.

Lemma of_nat_inj (n m : nat) :
  Z.of_nat n < modulus -> Z.of_nat m < modulus -> of_nat n = of_nat m -> n = m.
Proof.
  intros Hn Hm H. apply (f_equal unsigned) in H. unfold of_nat in H.
  rewrite unsigned_repr in H by (split; [apply Nat2Z.is_nonneg | exact Hn]).
  rewrite unsigned_repr in H by (split; [apply Nat2Z.is_nonneg | exact Hm]).
  apply Nat2Z.inj. exact H.
Qed.

Lemma unsigned_repr_eq (z : Z) : unsigned (repr z) = z mod modulus.
Proof. unfold repr, unsigned. reflexivity. Qed.

Lemma unsigned_zero : unsigned zero = 0.
Proof. unfold zero. rewrite unsigned_repr_eq. apply Z.mod_small. split; [lia | exact modulus_pos]. Qed.

Lemma unsigned_add (x y : V512) : unsigned (x ⊞ y) = (unsigned x + unsigned y) mod modulus.
Proof. unfold add. rewrite unsigned_repr_eq. reflexivity. Qed.

Lemma unsigned_of_nat (n : nat) : unsigned (of_nat n) = Z.of_nat n mod modulus.
Proof. unfold of_nat. rewrite unsigned_repr_eq. reflexivity. Qed.

Lemma add_zero_r (x : V512) : x ⊞ zero = x.
Proof.
  apply unsigned_inj'. rewrite unsigned_add, unsigned_zero.
  rewrite Z.add_0_r. apply Z.mod_small. apply unsigned_range.
Qed.

Lemma of_nat_zero : of_nat 0 = zero.
Proof. apply unsigned_inj'. rewrite unsigned_of_nat, unsigned_zero. reflexivity. Qed.

Lemma of_nat_add (a b : nat) :
  Z.of_nat (a + b) < modulus -> of_nat a ⊞ of_nat b = of_nat (a + b).
Proof.
  intro H. apply unsigned_inj'. rewrite unsigned_add, !unsigned_of_nat.
  assert (Ha : Z.of_nat a < modulus) by (apply Z.le_lt_trans with (Z.of_nat (a+b)); [apply Nat2Z.inj_le; lia | exact H]).
  assert (Hb : Z.of_nat b < modulus) by (apply Z.le_lt_trans with (Z.of_nat (a+b)); [apply Nat2Z.inj_le; lia | exact H]).
  assert (Hab : Z.of_nat a + Z.of_nat b < modulus) by (rewrite <- Nat2Z.inj_add; exact H).
  rewrite (Z.mod_small (Z.of_nat a) modulus) by (split; [apply Nat2Z.is_nonneg | exact Ha]).
  rewrite (Z.mod_small (Z.of_nat b) modulus) by (split; [apply Nat2Z.is_nonneg | exact Hb]).
  rewrite (Z.mod_small (Z.of_nat a + Z.of_nat b) modulus) by (split; [lia | exact Hab]).
  rewrite (Z.mod_small (Z.of_nat (a+b)) modulus) by (split; [apply Nat2Z.is_nonneg | exact H]).
  rewrite Nat2Z.inj_add. reflexivity.
Qed.

Lemma modulus_neq0 : modulus <> 0.
Proof. intro H. pose proof modulus_pos as Hp. rewrite H in Hp. lia. Qed.

Lemma add_assoc (x y z : V512) : x ⊞ y ⊞ z = x ⊞ (y ⊞ z).
Proof.
  apply unsigned_inj'. rewrite !unsigned_add.
  rewrite Z.add_mod_idemp_l by exact modulus_neq0.
  rewrite Z.add_mod_idemp_r by exact modulus_neq0.
  f_equal. lia.
Qed.

Lemma fold_step_N (bs : list (list bool)) (h N Σ : V512) :
  Z.of_nat (512 * length bs) < modulus ->
  snd (fst (fold_left step bs (h, N, Σ))) = N ⊞ of_nat (512 * length bs).
Proof.
  revert h N Σ. induction bs as [| b bs IH]; intros h N Σ Hb.
  - simpl. rewrite add_zero_r. reflexivity.
  - cbn [fold_left step length]. cbn [length] in Hb.
    rewrite IH.
    + rewrite add_assoc, of_nat_add.
      * f_equal. f_equal. lia.
      * lia.
    + lia.
Qed.

Fixpoint valid (c : list gstep) : Prop :=
  match c with
  | [] => True
  | s :: r => gs_out s = g (gs_N s) (gs_in s) /\ valid r
  end.

Lemma block_chain_valid (bs : list (list bool)) (h N Σ : V512) (acc : list gstep) :
  valid acc -> valid (block_chain bs h N Σ acc).
Proof.
  revert h N Σ acc. induction bs as [| b bs IH]; intros h N Σ acc Hv.
  - exact Hv.
  - cbn [block_chain]. apply IH. cbn [valid]. split.
    + cbn [gs_out gs_N gs_in gs_h gs_m]. reflexivity.
    + exact Hv.
Qed.

Lemma chain_valid (M : list bool) : valid (chain M).
Proof.
  unfold chain.
  match goal with |- context [fold_left step ?bs (zero, zero, zero)] =>
    destruct (fold_left step bs (zero, zero, zero)) as [[h N] Σ]
  end.
  cbn [valid gs_out gs_N gs_in gs_h gs_m].
  repeat split; try reflexivity.
  apply block_chain_valid. exact I.
Qed.

Lemma V512_eqb_refl (x : V512) : V512_eqb x x = true.
Proof. unfold V512_eqb. apply Z.eqb_refl. Qed.

Lemma input_eqb_true (p q : V512 * V512) : input_eqb p q = true -> p = q.
Proof.
  unfold input_eqb. intro H. apply andb_true_iff in H. destruct H as [H1 H2].
  destruct p as [h1 m1]. destruct q as [h2 m2]. cbn [fst snd] in H1, H2.
  unfold V512_eqb in H1, H2. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2.
  apply unsigned_inj' in H1. apply unsigned_inj' in H2. subst. reflexivity.
Qed.

Lemma input_eqb_refl (p : V512 * V512) : input_eqb p p = true.
Proof. unfold input_eqb. rewrite !V512_eqb_refl. reflexivity. Qed.

Lemma input_eqb_false (p q : V512 * V512) : input_eqb p q = false -> p <> q.
Proof.
  intro H. intro Heq.
  assert (Htrue : input_eqb p q = true).
  { rewrite Heq. apply input_eqb_refl. }
  rewrite H in Htrue. discriminate.
Qed.

Fixpoint input_identical (c1 c2 : list gstep) : Prop :=
  match c1, c2 with
  | [], [] => True
  | s1 :: r1, s2 :: r2 => gs_in s1 = gs_in s2 /\ input_identical r1 r2
  | _, _ => False
  end.

Fixpoint parallel (c1 c2 : list gstep) : Prop :=
  match c1, c2 with
  | s1 :: r1, s2 :: r2 =>
      gs_out s1 = gs_out s2 /\ gs_N s1 = gs_N s2 /\
      (gs_in s1 = gs_in s2 -> parallel r1 r2)
  | [], [] => True
  | _, _ => False
  end.

Definition is_collision (r : V512 * (V512 * V512) * (V512 * V512)) : Prop :=
  let '(N, s1, s2) := r in s1 <> s2 /\ g N s1 = g N s2.

(* Совпадение входов позволяет перейти к следующей паре шагов.
   Цепочки могут иметь разную длину до сравнения полей длины. *)
Lemma walk_spec (c1 c2 : list gstep) :
  parallel c1 c2 -> valid c1 -> valid c2 ->
  is_collision (walk c1 c2) \/ input_identical c1 c2.
Proof.
  revert c2. induction c1 as [| s1 r1 IH]; intros [| s2 r2] Hpar Hv1 Hv2.
  - right. exact I.
  - contradiction.
  - contradiction.
  - cbn [walk]. destruct Hpar as [Hout [HN Htail]].
    destruct Hv1 as [Hs1 Hr1], Hv2 as [Hs2 Hr2].
    destruct (input_eqb (gs_in s1) (gs_in s2)) eqn:Heq.
    + apply input_eqb_true in Heq.
      destruct (IH r2 (Htail Heq) Hr1 Hr2) as [Hcol | Hid].
      * left. exact Hcol.
      * right. split; assumption.
    + left. split.
      * apply input_eqb_false. exact Heq.
      * rewrite <- Hs1, Hout, HN, Hs2. reflexivity.
Qed.

Lemma parallel_cons (s1 s2 : gstep) (r1 r2 : list gstep) :
  consistent (s1 :: r1) -> consistent (s2 :: r2) ->
  gs_out s1 = gs_out s2 -> gs_N s1 = gs_N s2 ->
  (gs_m s1 = gs_m s2 ->
   gs_out (hd dummy r1) = gs_out (hd dummy r2) -> parallel r1 r2) ->
  parallel (s1 :: r1) (s2 :: r2).
Proof.
  intros [H1 _] [H2 _] Hout HN Hnext.
  split; [exact Hout | split; [exact HN |]].
  unfold gs_in. intro Hin. injection Hin as Hh Hm.
  apply Hnext; [exact Hm | now rewrite <- H1, <- H2].
Qed.

Lemma parallel_counters (c1 c2 : list gstep) :
  consistent c1 -> consistent c2 ->
  gs_out (hd dummy c1) = gs_out (hd dummy c2) ->
  map gs_N c1 = map gs_N c2 -> parallel c1 c2.
Proof.
  revert c2. induction c1 as [|s1 r1 IH]; intros [|s2 r2] H1 H2 Hout HN;
    try discriminate HN.
  - exact I.
  - cbn [map] in HN. injection HN as HN Hr.
    apply parallel_cons; try assumption.
    intros _ H. exact (IH r2 (proj2 H1) (proj2 H2) H Hr).
Qed.

(* Восстановление битов из слов фиксированной длины. *)
Lemma toZ_inj (xs ys : list bool) :
  length xs = length ys -> toZ xs = toZ ys -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] Hlen H; try discriminate Hlen.
  - reflexivity.
  - injection Hlen as Hlen.
    cbn [toZ] in H. destruct x, y; cbn [Z.b2z] in H;
      try lia; f_equal; apply IH; lia.
Qed.

Lemma toV_inj512 (xs ys : list bool) :
  length xs = 512%nat -> length ys = 512%nat ->
  toV xs = toV ys -> xs = ys.
Proof.
  intros Hx Hy H.
  assert (Hu : forall bs, length bs = 512%nat -> unsigned (toV bs) = toZ bs).
  { intros bs Hb. apply unsigned_repr. split; [apply toZ_nonneg |].
    pose proof (toZ_bound bs 512%nat ltac:(lia)) as Hbound.
    rewrite two_power_nat_equiv in Hbound. exact Hbound. }
  apply toZ_inj; [now rewrite Hx, Hy |].
  now rewrite <- (Hu xs Hx), <- (Hu ys Hy), H.
Qed.

Lemma pad_length (xs : list bool) :
  (length xs < 512)%nat -> length (pad xs) = 512%nat.
Proof.
  intro H. unfold pad. rewrite !length_app, repeat_length.
  change (length xs + (1 + (512 - (length xs + 1) mod 512) mod 512) = 512)%nat.
  destruct (Nat.eq_dec (length xs + 1) 512) as [He | He].
  - rewrite He. change (length xs + (1 + 0) = 512)%nat. lia.
  - rewrite (Nat.mod_small (length xs + 1) 512) by lia. rewrite Nat.mod_small by lia. lia.
Qed.

Lemma pad_inj (xs ys : list bool) :
  length xs = length ys -> (length xs < 512)%nat ->
  toV (pad xs) = toV (pad ys) -> xs = ys.
Proof.
  intros Hlen Hx H.
  apply toV_inj512 in H; [|apply pad_length; lia |apply pad_length; lia].
  unfold pad in H. rewrite Hlen in H. now apply app_inv_tail in H.
Qed.

Lemma split512_length (k : nat) (xs : list bool) :
  length (split512 k xs) = k.
Proof.
  revert xs. induction k as [|k IH]; intro xs; cbn [split512 length].
  - reflexivity.
  - now rewrite IH.
Qed.

Lemma cons_inj {A : Type} (x y : A) (xs ys : list A) :
  x :: xs = y :: ys -> x = y /\ xs = ys.
Proof. intro H. now injection H. Qed.

Lemma split512_inj (k : nat) (xs ys : list bool) :
  length xs = (512 * k)%nat -> length ys = (512 * k)%nat ->
  map toV (split512 k xs) = map toV (split512 k ys) -> xs = ys.
Proof.
  revert xs ys. induction k as [|k IH]; intros xs ys Hx Hy H.
  - destruct xs, ys; try discriminate; reflexivity.
  - cbn [split512 map] in H. apply cons_inj in H as [Hfirst Hrest].
    apply toV_inj512 in Hfirst; [|rewrite length_firstn; lia |rewrite length_firstn; lia].
    apply IH in Hrest; [|rewrite length_skipn; lia |rewrite length_skipn; lia].
    rewrite <- (firstn_skipn 512 xs), <- (firstn_skipn 512 ys).
    now rewrite Hfirst, Hrest.
Qed.

Definition full_bits (n : nat) := (n - n mod 512)%nat.

Lemma full_bits_spec (n : nat) :
  full_bits n = (512 * (full_bits n / 512))%nat /\
  (full_bits n + n mod 512 = n)%nat /\ (n mod 512 < 512)%nat.
Proof.
  pose proof (Nat.div_mod n 512 ltac:(lia)) as H.
  assert (E : full_bits n = (n / 512 * 512)%nat) by (unfold full_bits; lia).
  rewrite E, Nat.div_mul by lia.
  split; [lia | split; [lia |apply Nat.mod_upper_bound; lia]].
Qed.

Definition blocks (M : list bool) :=
  split512 (full_bits (length M) / 512) (firstn (full_bits (length M)) M).

(* Слова в порядке обхода walk, от последнего блока к первому. *)
Definition words (M : list bool) :=
  toV (pad (skipn (full_bits (length M)) M)) :: rev (map toV (blocks M)).

Lemma words_inj (M1 M2 : list bool) :
  length M1 = length M2 -> words M1 = words M2 -> M1 = M2.
Proof.
  intros Hlen H. unfold words, blocks in H. rewrite Hlen in H.
  apply cons_inj in H as [Hlast Hfull].
  destruct (full_bits_spec (length M2)) as [Hbits [Hsum Hr]].
  apply pad_inj in Hlast; [|rewrite !length_skipn; lia |rewrite length_skipn; lia].
  apply (f_equal (@rev V512)) in Hfull. rewrite !rev_involutive in Hfull.
  apply split512_inj in Hfull; [|rewrite length_firstn; lia |rewrite length_firstn; lia].
  set (n := full_bits (length M2)) in *.
  rewrite <- (firstn_skipn n M1), <- (firstn_skipn n M2) at 1.
  now rewrite Hfull, Hlast.
Qed.

(* Счётчики полных блоков зависят только от их количества. *)
Fixpoint counters (k : nat) (N : V512) (acc : list V512) : list V512 :=
  match k with
  | O => acc
  | S j => counters j (N ⊞ of_nat 512) (N :: acc)
  end.

Lemma block_chain_counters bs h N Σ acc :
  map gs_N (block_chain bs h N Σ acc) =
  counters (length bs) N (map gs_N acc).
Proof.
  revert h N Σ acc. induction bs as [|b bs IH]; intros h N Σ acc.
  - reflexivity.
  - cbn [block_chain length counters]. rewrite IH. reflexivity.
Qed.

Lemma block_chain_words bs h N Σ acc :
  map gs_m (block_chain bs h N Σ acc) =
  rev (map toV bs) ++ map gs_m acc.
Proof.
  revert h N Σ acc. induction bs as [|b bs IH]; intros h N Σ acc.
  - reflexivity.
  - cbn [block_chain map rev]. rewrite IH, <- app_assoc. reflexivity.
Qed.

Lemma blocks_length M :
  length (blocks M) = (full_bits (length M) / 512)%nat.
Proof. apply split512_length. Qed.

Lemma blocks_N M :
  Z.of_nat (length M) < modulus ->
  snd (fst (fold_left step (blocks M) (zero, zero, zero))) =
  of_nat (full_bits (length M)).
Proof.
  intro H. destruct (full_bits_spec (length M)) as [Hbits [Hsum _]].
  rewrite fold_step_N, blocks_length, <- Hbits.
  - rewrite <- of_nat_zero at 1. apply of_nat_add. lia.
  - rewrite blocks_length, <- Hbits. lia.
Qed.

(* Первые два шага обхода обрабатывают контрольную сумму и длину.
   Остальные шаги хранят слова сообщения и соответствующие счётчики. *)
Lemma chain_shape M :
  Z.of_nat (length M) < modulus ->
  exists a b c, chain M = a :: b :: c /\
    gs_N a = zero /\ gs_N b = zero /\ gs_m b = of_nat (length M) /\
    map gs_N c = of_nat (full_bits (length M)) ::
      counters (full_bits (length M) / 512) zero [] /\
    map gs_m c = words M.
Proof.
  intro H. pose proof (blocks_N M H) as HN.
  destruct (full_bits_spec (length M)) as [_ [Hsum _]].
  unfold chain. fold (full_bits (length M)). fold (blocks M).
  destruct (fold_left step (blocks M) (zero, zero, zero)) as [[h N] Σ] eqn:E.
  cbn [fst snd] in HN. subst N.
  do 3 eexists. split; [reflexivity |].
  cbn [map gs_N gs_m]. split; [reflexivity |]. split; [reflexivity |].
  split.
  - rewrite of_nat_add by lia. now rewrite Hsum.
  - split.
    + rewrite block_chain_counters, blocks_length. reflexivity.
    + rewrite block_chain_words, app_nil_r. reflexivity.
Qed.

Lemma identical_words c1 c2 :
  input_identical c1 c2 -> map gs_m c1 = map gs_m c2.
Proof.
  revert c2. induction c1 as [|s1 r1 IH]; intros [|s2 r2] H; try contradiction.
  - reflexivity.
  - destruct H as [Hin Hr]. cbn [map]. rewrite (IH r2 Hr).
    f_equal. exact (f_equal snd Hin).
Qed.

Theorem H512_collision_res : ∀ M₁ M₂ : list bool,
  Z.of_nat (length M₁) < modulus →
  Z.of_nat (length M₂) < modulus →
  collision H512 M₁ M₂ →
  let '(N, s₁, s₂) := find_collision M₁ M₂ in
  collision (g N) s₁ s₂.
Proof.
  intros M₁ M₂ H₁ H₂ [Hneq Hhash].
  change (is_collision (walk (chain M₁) (chain M₂))).
  rewrite <- !chain_head_out in Hhash.
  pose proof (chain_consistent M₁) as C₁.
  pose proof (chain_consistent M₂) as C₂.
  pose proof (chain_valid M₁) as V₁.
  pose proof (chain_valid M₂) as V₂.
  destruct (chain_shape M₁ H₁) as (a₁ & b₁ & c₁ & E₁ & A₁ & B₁ & L₁ & N₁ & W₁).
  destruct (chain_shape M₂ H₂) as (a₂ & b₂ & c₂ & E₂ & A₂ & B₂ & L₂ & N₂ & W₂).
  rewrite E₁ in C₁, V₁, Hhash |- *.
  rewrite E₂ in C₂, V₂, Hhash |- *.
  assert (Hlen : gs_m b₁ = gs_m b₂ -> length M₁ = length M₂).
  { rewrite L₁, L₂. exact (of_nat_inj _ _ H₁ H₂). }
  assert (Hpar : parallel (a₁ :: b₁ :: c₁) (a₂ :: b₂ :: c₂)).
  { apply parallel_cons; [exact C₁ | exact C₂ | exact Hhash | congruence |].
    intros _ Hout.
    apply parallel_cons; [exact (proj2 C₁) | exact (proj2 C₂) | exact Hout | congruence |].
    intros Hm Hprev.
    apply parallel_counters; [exact (proj2 (proj2 C₁)) | exact (proj2 (proj2 C₂)) | exact Hprev |].
    now rewrite N₁, N₂, (Hlen Hm). }
  destruct (walk_spec _ _ Hpar V₁ V₂) as [Hcol | Hid]; [exact Hcol |].
  (* При совпадении всех входов восстанавливается одно и то же сообщение. *)
  destruct Hid as [_ [Hin Hrest]].
  exfalso. apply Hneq. apply words_inj.
  - apply Hlen. exact (f_equal snd Hin).
  - rewrite <- W₁, <- W₂. now apply identical_words.
Qed.
