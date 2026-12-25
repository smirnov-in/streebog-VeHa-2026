Require Export Streebog.
From Stdlib Require Import Bool Eqdep_dec Lia List Utf8 ZArith.

Import ListNotations.
Open Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

Fixpoint read_bits (width : nat) (bits : list bool) : Z * list bool :=
  match width, bits with
  | O, _ => (0, bits)
  | S _, [] => (1, [])
  | S i, b :: bs =>
      let '(x, rest) := read_bits i bs in
      (Z.b2z b + 2 * x, rest)
  end.

Definition read_block (bits : list bool) : V512 * list bool :=
  let '(x, rest) := read_bits 512 bits in (repr x, rest).

Fixpoint process_blocks {A : Type} (step : V512 → V512 → A → A)
    (k : nat) (bits : list bool) (n : V512) (acc : A) : A :=
  let '(m, rest) := read_block bits in
  let next := step n m acc in
  match k with
  | O => next
  | S i => process_blocks step i rest (n ⊞ of_nat 512) next
  end.

Definition hash_state := (V512 * V512)%type.

Definition absorb (n m : V512) (s : hash_state) : hash_state :=
  (g n (fst s, m), snd s ⊞ m).

Definition absorb_message (len : nat) (M : list bool) : hash_state :=
  process_blocks absorb (Nat.div len 512) M zero (zero, zero).

Definition finish (total : V512) (s : hash_state) : V512 :=
  g zero (g zero (fst s, total), snd s).

Definition H512 (M : list bool) : V512 :=
  let len := length M in
  finish (of_nat len) (absorb_message len M).

(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

Lemma xor_self : ∀ x : V512, x ⊕ x = zero.
Proof.
  intro x.
  unfold xor. 
  rewrite Z.lxor_nilpotent.
  reflexivity.
Qed.

Lemma cancel : ∀ x m : V512, x ⊕ (x ⊕ m) ⊕ m = zero. 
Proof.
  intros x m.
  unfold xor at 1.
  rewrite !unsigned_xor.
  rewrite <- Z.lxor_assoc.
  rewrite Z.lxor_nilpotent.
  rewrite Z.lxor_0_l, Z.lxor_nilpotent.
  reflexivity.
Qed.

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  pose (h := fun m : V512 => E (LPS zero) m ⊕ m).
  assert (compress_zero : ∀ m : V512, g (h m) (h m, m) = zero).
  {
    intro m.
    unfold g.
    rewrite (xor_self (h m)).
    exact (cancel (E (LPS zero) m) m).
  }

  exists (h zero), (h (repr 1)), (h zero, zero), (h (repr 1), repr 1).
  split.
  - intro Hinputs_equal.
    pose proof (f_equal (fun p => unsigned (snd (snd p))) Hinputs_equal)
      as Hblocks_equal.
    discriminate Hblocks_equal.
  - now rewrite !compress_zero.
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

Definition word_eqb (x y : V512) : bool :=
  Z.eqb (unsigned x) (unsigned y).

Definition candidate := (V512 * (V512 * V512) * (V512 * V512))%type.

Definition no_candidate : candidate := (zero, (zero, zero), (zero, zero)).

Definition remember (n h₁ m₁ h₂ m₂ : V512) (prev : candidate) : candidate :=
  if word_eqb h₁ h₂ && word_eqb m₁ m₂ then prev
  else (n, (h₁, m₁), (h₂, m₂)).

Definition pair_state := (list bool * hash_state * hash_state * candidate)%type.

Definition absorb_pair (n m₁ : V512) (p : pair_state) : pair_state :=
  let '(bits, s₁, s₂, prev) := p in
  let '(m₂, rest) := read_block bits in
  (rest, absorb n m₁ s₁, absorb n m₂ s₂,
   remember n (fst s₁) m₁ (fst s₂) m₂ prev).

Definition finish_pair (len₁ len₂ : V512) (p : pair_state) : candidate :=
  let '(_, s₁, s₂, prev) := p in
  let h₁ := fst s₁ in
  let h₂ := fst s₂ in
  let last := remember zero h₁ len₁ h₂ len₂ prev in
  remember zero (g zero (h₁, len₁)) (snd s₁)
                (g zero (h₂, len₂)) (snd s₂) last.

Definition find_collision (M₁ M₂ : list bool) :
  V512 * (V512 * V512) * (V512 * V512) :=
  let l₁ := length M₁ in
  let l₂ := length M₂ in
  let p :=
    if Nat.eqb l₁ l₂ then
      process_blocks absorb_pair (Nat.div l₁ 512) M₁ zero
        (M₂, (zero, zero), (zero, zero), no_candidate)
    else
      ([], absorb_message l₁ M₁, absorb_message l₂ M₂, no_candidate) in
  finish_pair (of_nat l₁) (of_nat l₂) p.

(** **  Задание 3

     Докажите корректность фукции `find_collision`.
     Это даёт доказательство условной устойчивости к коллизиям функции `H512`:
     если `g` устойчива к коллизиям, то и `H512` тоже. *)

Lemma V512_ext : ∀ x y : V512, unsigned x = unsigned y → x = y.
Proof.
  intros [x [lower_x upper_x]] [y [lower_y upper_y]] Hvalues_equal.
  cbn [unsigned proj1_sig] in Hvalues_equal.
  subst y.
  assert (compare_dec : ∀ a b : comparison, {a = b} + {a ≠ b})
    by decide equality.
  replace lower_y with lower_x by (apply UIP_dec; exact compare_dec).
  replace upper_y with upper_x by (apply UIP_dec; exact compare_dec).
  reflexivity.
Qed.

Lemma word_eqb_eq : ∀ x y, word_eqb x y = true ↔ x = y.
Proof.
  intros x y.
  unfold word_eqb.
  rewrite Z.eqb_eq.
  split.
  - apply V512_ext.
  - intros ->. reflexivity.
Qed.

Lemma read_bits_spec : ∀ width bits, read_bits width bits =
  (toZ (firstn width (bits ++ [true])), skipn width bits).
Proof.
  induction width as [|i IH].
  - intros bits. reflexivity.
  - intros [|b bs].
    + destruct i; reflexivity.
    + cbn [read_bits].
      rewrite IH.
      reflexivity.
Qed.

Lemma read_block_spec : ∀ bits, read_block bits =
  (toV (firstn 512 (bits ++ [true])), skipn 512 bits).
Proof.
  intro bits.
  unfold read_block.
  rewrite read_bits_spec.
  reflexivity.
Qed.

Lemma toZ_injective_length : ∀ a b,
  length a = length b → toZ a = toZ b → a = b.
Proof.
  induction a as [|x a IH].
  - intros b Hlengths_equal _.
    symmetry.
    now apply length_zero_iff_nil.
  - intros [|y b] Hlengths_equal Hvalues_equal.
    + discriminate Hlengths_equal.
    + injection Hlengths_equal as Htails_length.
      change (Z.b2z x + 2 * toZ a = Z.b2z y + 2 * toZ b) in Hvalues_equal.
      assert (Hheads_equal : x = y).
      {
        destruct x, y; try reflexivity.
        - cbn [Z.b2z] in Hvalues_equal. lia.
        - cbn [Z.b2z] in Hvalues_equal. lia.
      }
      subst y.
      f_equal.
      apply IH.
      * exact Htails_length.
      * lia.
Qed.

Lemma unsigned_toV : ∀ bits,
  (length bits <= 512)%nat → unsigned (toV bits) = toZ bits.
Proof.
  intros bits Hsize.
  apply unsigned_repr.
  split.
  - apply toZ_nonneg.
  - pose proof (toZ_bound bits 512 Hsize) as Hbound.
    rewrite two_power_nat_equiv in Hbound.
    exact Hbound.
Qed.

Lemma toV_injective_length : ∀ a b,
  (length a <= 512)%nat → length a = length b → toV a = toV b → a = b.
Proof.
  intros a b Hsize Hlengths_equal Hwords_equal.
  apply toZ_injective_length.
  - exact Hlengths_equal.
  - apply (f_equal unsigned) in Hwords_equal.
    rewrite !unsigned_toV in Hwords_equal by lia.
    exact Hwords_equal.
Qed.

Lemma block_injective : ∀ a b,
  length a = length b →
  toV (firstn 512 (a ++ [true])) = toV (firstn 512 (b ++ [true])) →
  skipn 512 a = skipn 512 b → a = b.
Proof.
  intros a b Hlengths_equal Hblocks_equal Htails_equal.
  assert (Hprefixes_equal : firstn 512 (a ++ [true]) = firstn 512 (b ++ [true])).
  {
    apply toV_injective_length.
    - rewrite length_firstn. lia.
    - now rewrite !length_firstn, !length_app, Hlengths_equal.
    - exact Hblocks_equal.
  }
  apply (app_inv_tail [true]).
  rewrite <- (firstn_skipn 512 (a ++ [true])).
  rewrite <- (firstn_skipn 512 (b ++ [true])).
  now rewrite Hprefixes_equal, !skipn_app, Hlengths_equal, Htails_equal.
Qed.

Definition valid_candidate (c : candidate) : Prop :=
  let '(n, s1, s2) := c in collision (g n) s1 s2.

Lemma remember_valid : ∀ n h1 m1 h2 m2 prev,
  g n (h1, m1) = g n (h2, m2) →
  (h1 = h2 → m1 = m2 → valid_candidate prev) →
  valid_candidate (remember n h1 m1 h2 m2 prev).
Proof.
  intros n h1 m1 h2 m2 prev Houtputs_equal Hprevious.
  unfold remember.
  destruct (word_eqb h1 h2 && word_eqb m1 m2) eqn:Hinputs_equal.
  - rewrite andb_true_iff, !word_eqb_eq in Hinputs_equal.
    destruct Hinputs_equal as [Hstates_equal Hblocks_equal].
    exact (Hprevious Hstates_equal Hblocks_equal).
  - split.
    + intros [= -> ->].
      unfold word_eqb in Hinputs_equal.
      now rewrite !Z.eqb_refl in Hinputs_equal.
    + exact Houtputs_equal.
Qed.

Lemma finish_pair_valid : ∀ l1 l2 s1 s2 bits prev,
  finish l1 s1 = finish l2 s2 →
  (fst s1 = fst s2 → l1 = l2 → valid_candidate prev) →
  valid_candidate (finish_pair l1 l2 (bits, s1, s2, prev)).
Proof.
  intros l1 l2 s1 s2 bits prev Hhashes_equal Hprevious.
  unfold finish_pair.
  apply remember_valid.
  - exact Hhashes_equal.
  - intros Hlength_outputs_equal _.
    apply remember_valid.
    + exact Hlength_outputs_equal.
    + exact Hprevious.
Qed.

Lemma block_candidate_valid : ∀ a b n s1 s2 prev,
  let m1 := toV (firstn 512 (a ++ [true])) in
  let m2 := toV (firstn 512 (b ++ [true])) in
  length a = length b →
  (fst s1 = fst s2 → a = b → valid_candidate prev) →
  fst (absorb n m1 s1) = fst (absorb n m2 s2) →
  skipn 512 a = skipn 512 b →
  valid_candidate (remember n (fst s1) m1 (fst s2) m2 prev).
Proof.
  intros a b n s1 s2 prev m1 m2 Hlengths_equal Hprevious Houtputs_equal Htails_equal.
  apply remember_valid.
  - exact Houtputs_equal.
  - intros Hstates_equal Hblocks_equal.
    apply Hprevious.
    + exact Hstates_equal.
    + exact (block_injective a b Hlengths_equal Hblocks_equal Htails_equal).
Qed.

Lemma paired_search : ∀ k a b n s1 s2 prev total,
  (length a < 512 * S k)%nat → length a = length b →
  finish total (process_blocks absorb k a n s1) =
  finish total (process_blocks absorb k b n s2) →
  (fst s1 = fst s2 → a = b → valid_candidate prev) →
  valid_candidate (finish_pair total total
    (process_blocks absorb_pair k a n (b, s1, s2, prev))).
Proof.
  induction k as [|i IH].
  all: intros a b n s1 s2 prev total Hsize Hlengths_equal Hhashes_equal Hprevious.
  all: cbn [process_blocks] in Hhashes_equal |- *.
  all: rewrite (read_block_spec a), (read_block_spec b) in Hhashes_equal.
  all: rewrite (read_block_spec a).
  all: cbn [absorb_pair].
  all: rewrite (read_block_spec b).
  - apply finish_pair_valid.
    + exact Hhashes_equal.
    + intros Houtputs_equal _.
      apply (block_candidate_valid a b n s1 s2 prev Hlengths_equal Hprevious).
      * exact Houtputs_equal.
      * rewrite !skipn_all2 by lia. reflexivity.
  - apply IH.
    + rewrite length_skipn. lia.
    + now rewrite !length_skipn, Hlengths_equal.
    + exact Hhashes_equal.
    + exact (block_candidate_valid a b n s1 s2 prev Hlengths_equal Hprevious).
Qed.

Theorem H512_collision_res : ∀ M1 M2 : list bool,
  Z.of_nat (length M1) < modulus →
  Z.of_nat (length M2) < modulus →
  collision H512 M1 M2 →
  let '(N, s1, s2) := find_collision M1 M2 in
  collision (g N) s1 s2.
Proof.
  intros M1 M2 Hbound1 Hbound2 [Hmessages_distinct Hhashes_equal].
  change (valid_candidate (find_collision M1 M2)).
  unfold H512 in Hhashes_equal.
  unfold find_collision.
  cbv zeta.
  destruct (Nat.eqb (length M1) (length M2)) eqn:Hlengths.
  - apply Nat.eqb_eq in Hlengths.
    rewrite <- Hlengths in Hhashes_equal |- *.
    apply paired_search.
    + pose proof (Nat.div_mod (length M1) 512 ltac:(lia)) as Hdivision.
      pose proof (Nat.mod_upper_bound (length M1) 512 ltac:(lia)) as Hremainder.
      lia.
    + exact Hlengths.
    + exact Hhashes_equal.
    + intros _ Hmessages_equal.
      contradiction.
  - apply Nat.eqb_neq in Hlengths.
    apply finish_pair_valid.
    + exact Hhashes_equal.
    + intros _ Hencoded_lengths_equal.
      exfalso.
      apply Hlengths.
      apply Nat2Z.inj.
      apply (f_equal unsigned) in Hencoded_lengths_equal.
      unfold of_nat in Hencoded_lengths_equal.
      rewrite !unsigned_repr in Hencoded_lengths_equal by lia.
      exact Hencoded_lengths_equal.
Qed.
