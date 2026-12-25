Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith Eqdep_dec.
From Stdlib Require Recdef.

Import ListNotations.
Close Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

(* Record State := {
  h : V512;
  N : V512;
  Σ : V512;
  M : list bool;
}. *)

(* 
Definition step1 (M : list bool) : State := 
  {| h := IV; N := zero; Σ := zero; M := M |}.

Definition step3 (st: State) : State :=
  let m := 
    (repeat false (511 - length st.(M))) ++ [true] ++ st.(M) in
  let h := (g st.(N)) (st.(h), toV m) in
  let N := st.(N) ⊞ of_nat (length st.(M)) in
  let Σ := st.(Σ) ⊞ toV m in
  let h := (g zero) (st.(h), N) in
  let h := (g zero) (st.(h), Σ) in
  {| h := h'; N := N; Σ := Σ; M := st.(M) |}.

Function step2 (st : State) {measure (fun st => length st.(M))} : State :=
  if Nat.ltb (length st.(M)) 512 then
    step3 st
  else
    let M'' := firstn (length st.(M) - 512) st.(M) in
    let m' := skipn (length st.(M) - 512) st.(M) in
    let h' := (g st.(N)) (st.(h), toV m) in
    let N' := st.(N) ⊞ of_nat 512 in
    let Σ' := st.(Σ) ⊞ toV m in
    let M' := M'' in
    step2 {| h := h'; N := N'; Σ := Σ'; M := M' |}.
Proof.
  intros st Hlen.
  simpl.
  rewrite length_firstn.
  apply Nat.ltb_ge in Hlen.
  lia.
Defined. *)

Section Blocks.
  Context {A : Type}.
  Variable k : nat.
  Hypothesis Hk : 0 < k.

  Function chunks (xs : list A) {measure length xs} : list (list A) :=
    match xs with
    | []     => []
    | _ :: _ => firstn k xs :: chunks (skipn k xs)
    end.
  Proof.
    intros xs x tail Hxs. subst xs.
    rewrite length_skipn. simpl length. lia.
  Defined.

End Blocks.

Definition split (m : list bool) := chunks 512 (Nat.lt_0_succ 511) m.

Definition IV : V512 := zero.

Definition G '(N, h) (m : V512) : V512 * V512 :=
  (N ⊞ of_nat 512, g N (h, m)).

Definition Σ (ms : list V512) : V512 :=
  fold_left add ms zero.

Definition blocks (M : list bool) := map toV (split (M ++ [true])).

(* toV reads the least significant bit first, so trailing false bits
   after the marker would not change the value of the last block. *)
Definition H512 (M : list bool) : V512 :=
  let ms := blocks M in
  let h' := g zero (snd (fold_left G ms (zero, IV)), of_nat (length M)) in
  g zero (h', Σ ms).

(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

Definition one := repr (2^512 - 1).

Lemma zero_neq_one : zero ≠ one.
Proof.
  intro H.
  apply (f_equal unsigned) in H.
  vm_compute in H.
  discriminate H.
Qed.

Definition g_triple '(N, h, m) := g N (h, m).

Definition zero_key := LPS zero.

Definition make_collision (h₁ m₁ m₂ : V512) : (V512 * V512 * V512) * (V512 * V512 * V512) :=
  let f := E zero_key in
  let h₂ := f m₂ ⊕ f m₁ ⊕ h₁ ⊕ m₁ ⊕ m₂ in
  (
    (h₁, h₁, m₁),
    (h₂, h₂, m₂)
  ).

Lemma unsigned_inj (x y : V512) : unsigned x = unsigned y → x = y.
Proof.
  destruct x as [x [Hx Hx']], y as [y [Hy Hy']].
  cbn. intros ->. f_equal. f_equal; apply UIP_dec; decide equality.
Qed.

Lemma xor_comm (x y : V512) : x ⊕ y = y ⊕ x.
Proof. apply unsigned_inj. rewrite !unsigned_xor. apply Z.lxor_comm. Qed.

Lemma xor_nilpotent (x : V512) : x ⊕ x = zero.
Proof. unfold xor. now rewrite Z.lxor_nilpotent. Qed.

Lemma xor_0_r (x : V512) : x ⊕ zero = x.
Proof. apply unsigned_inj. rewrite unsigned_xor. apply Z.lxor_0_r. Qed.

Lemma xor_0_l (x : V512) : zero ⊕ x = x.
Proof. now rewrite xor_comm, xor_0_r. Qed.

Lemma xor_assoc (x y z : V512) : (x ⊕ y) ⊕ z = x ⊕ (y ⊕ z).
Proof. apply unsigned_inj. rewrite !unsigned_xor. apply Z.lxor_assoc. Qed.

Lemma xor_cancel_l (x y : V512) : x ⊕ (x ⊕ y) = y.
Proof. now rewrite <- xor_assoc, xor_nilpotent, xor_0_l. Qed.

Lemma g_diagonal (x m : V512) : g x (x, m) = E zero_key m ⊕ x ⊕ m.
Proof. unfold g. now rewrite (xor_nilpotent x). Qed.

Theorem make_collision_constructs_collision (h₁ m₁ m₂ : V512) :
  m₁ ≠ m₂ →
  let args := make_collision h₁ m₁ m₂ in
    collision g_triple (fst args) (snd args).
Proof.
  intro Hneq. unfold make_collision. simpl.
  split.
  - congruence.
  - unfold g_triple. rewrite !g_diagonal. rewrite !xor_assoc.
    rewrite (xor_nilpotent m₂), (xor_0_r m₁). 
    now rewrite xor_cancel_l.
Qed.

(* Corollary *)
Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  pose proof (make_collision_constructs_collision zero zero one zero_neq_one) as H.
  destruct (make_collision zero zero one) as [[[N₁ h₁] m₁] [[N₂ h₂] m₂]].
  simpl in H. destruct H as [Hneq Heq].
  exists N₁, N₂, (h₁, m₁), (h₂, m₂).
  split.
  - congruence.
  - exact Heq.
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
    Она должна превращать коллизию `M₁`, `M₂` фукнции `H512`
    в коллизию функции сжатия `g`.
    Здесь `find_collision M₁ M₂ = (N, s₁, s₂)`,
    где `s₁`, `s₂` — коллизия функции `g N`. *)

Definition word_eq_dec (x y : V512) : {x = y} + {x ≠ y}.
Proof.
  destruct (Z.eq_dec (unsigned x) (unsigned y)) as [Heq | Hneq].
  - left. exact (unsigned_inj x y Heq).
  - right. intros ->. contradiction.
Defined.

Definition state := (V512 * V512)%type.
Definition witness := (V512 * state * state)%type.

Definition state_eq_dec (x y : state) : {x = y} + {x ≠ y}.
Proof. decide equality; apply word_eq_dec. Defined.

Definition no_witness_stub : witness := (zero, (IV, zero), (IV, zero)).

Fixpoint scan (ms₁ ms₂ : list V512) (N h₁ h₂ : V512) (last : witness) : witness :=
  match ms₁, ms₂ with
  | m₁ :: ms₁', m₂ :: ms₂' =>
      let a₁ := (h₁, m₁) in
      let a₂ := (h₂, m₂) in
      let last' := if state_eq_dec a₁ a₂ then last else (N, a₁, a₂) in
      scan ms₁' ms₂' (N ⊞ of_nat 512) (g N a₁) (g N a₂) last'
  | _, _ => last
  end.

Definition find_collision (M₁ M₂ : list bool) :
  V512 * (V512 * V512) * (V512 * V512) :=
  let ms₁ := blocks M₁ in
  let ms₂ := blocks M₂ in
  let len₁ := (snd (fold_left G ms₁ (zero, IV)), of_nat (length M₁)) in
  let len₂ := (snd (fold_left G ms₂ (zero, IV)), of_nat (length M₂)) in
  let checksum₁ := (g zero len₁, Σ ms₁) in
  let checksum₂ := (g zero len₂, Σ ms₂) in
  if state_eq_dec checksum₁ checksum₂ then
    if state_eq_dec len₁ len₂ then
      scan ms₁ ms₂ zero IV IV no_witness_stub
    else (zero, len₁, len₂)
  else (zero, checksum₁, checksum₂).

(** **  Задание 3

     Докажите корректность фукции `find_collision`.
     Это даёт доказательство условной устойчивости к коллизиям функции `H512`:
     если `g` устойчива к коллизиям, то и `H512` тоже. *)

Lemma block_inj (xs ys : list bool) :
  length xs = length ys → length xs ≤ 512 → toV xs = toV ys → xs = ys.
Proof.
  intros Hlen Hsize Heq.
  assert (decode : ∀ bs, length bs ≤ 512 → unsigned (toV bs) = toZ bs).
  { intros bs H.
    apply unsigned_repr. split.
    - apply toZ_nonneg.
    - pose proof (toZ_bound bs 512 H) as Hb.
      now rewrite two_power_nat_equiv in Hb. }
  apply (f_equal unsigned) in Heq.
  rewrite !decode in Heq by lia.
  clear Hsize decode.
  revert ys Hlen Heq.
  induction xs as [| x xs IH].
  - intros [| y ys] Hlen. reflexivity. discriminate.
  - intros [| y ys] Hlen Heq. discriminate.
    injection Hlen as Hlen.
    change (Z.b2z x + 2 * toZ xs = Z.b2z y + 2 * toZ ys)%Z in Heq.
    assert (x = y) by (destruct x, y; cbn [Z.b2z] in Heq; lia).
    subst y. f_equal.
    apply IH. exact Hlen. lia.
Qed.

Definition valid (w : witness) : Prop :=
  let '(N, s₁, s₂) := w in collision (g N) s₁ s₂.

Lemma scan_correct (xs ys : list bool) (N h₁ h₂ : V512) (last : witness) :
  let ms₁ := map toV (split xs) in
  let ms₂ := map toV (split ys) in
  length xs = length ys →
  (h₁ = h₂ → xs = ys → valid last) →
  snd (fold_left G ms₁ (N, h₁)) = snd (fold_left G ms₂ (N, h₂)) →
  valid (scan ms₁ ms₂ N h₁ h₂ last).
Proof.
  unfold split. cbv zeta.
  revert ys N h₁ h₂ last.
  induction xs, (chunks 512 (Nat.lt_0_succ 511) xs)
    as [xs Hxs | xs x tail Hxs IH] using (chunks_ind 512 (Nat.lt_0_succ 511)).
  - intros [| y ys] N h₁ h₂ last Hlen Hold Hhash. 2: discriminate.
    rewrite chunks_equation in Hhash.
    apply Hold. exact Hhash. reflexivity.
  - intros [| y ys] N h₁ h₂ last Hlen Hold Hhash. discriminate.
    rewrite (chunks_equation _ _ (y :: ys)) in Hhash |- *.
    rewrite <- Hxs in Hlen, Hold.
    cbn [map fold_left G scan] in Hhash |- *.
    apply IH.
    + now rewrite !length_skipn, Hlen.
    + intros Hout Htail.
      destruct (state_eq_dec _ _) as [Hin | Hdiff].
      * apply Hold.
        -- exact (f_equal fst Hin).
        -- assert (Hblock : firstn 512 xs = firstn 512 (y :: ys)).
           { apply block_inj.
             - now rewrite !length_firstn, Hlen.
             - apply firstn_le_length.
             - exact (f_equal snd Hin). }
           rewrite <- (firstn_skipn 512 xs), Hblock, Htail.
           apply firstn_skipn.
      * split. exact Hdiff. exact Hout.
    + exact Hhash.
Qed.

   

Theorem H512_collision_res : ∀ M₁ M₂ : list bool,
  (Z.of_nat (length M₁) < modulus)%Z →
  (Z.of_nat (length M₂) < modulus)%Z →
  collision H512 M₁ M₂ →
  let '(N, s₁, s₂) := find_collision M₁ M₂ in
  collision (g N) s₁ s₂.
Proof.
  intros M₁ M₂ Hbound₁ Hbound₂ [Hdiff Hhash].
  unfold find_collision.
  destruct (state_eq_dec _ _) as [Hsum | Hsum].
  2: { split. exact Hsum. exact Hhash. }
  destruct (state_eq_dec _ _) as [Hlen | Hlen].
  2: { split. exact Hlen. exact (f_equal fst Hsum). }

  pose proof (f_equal snd Hlen) as Hlength.
  cbn [snd] in Hlength.
  apply (f_equal unsigned) in Hlength.
  unfold of_nat in Hlength.
  rewrite !unsigned_repr in Hlength by lia.
  apply Nat2Z.inj in Hlength.

  apply scan_correct.
  - now rewrite !length_app, Hlength.
  - intros _ Heq. apply app_inv_tail in Heq. contradiction.
  - exact (f_equal fst Hlen).
Qed.
