From Stdlib Require Import Utf8.

(** Первые доказательства *)

Check 7.
Check tt.
Print unit.

Module FirstProofs.

Inductive bool := true | false.

(** Упражнение 1. Определите тип из трёх элементов. *)

Definition negb (b : bool) : bool :=
  match b with
  | true  => false
  | false => true
  end.

Definition andb (b1 b2 : bool) : bool :=
  match b1 with
  | true  => b2
  | false => false
  end.

Local Notation "b1 && b2" := (andb b1 b2).

Compute (negb false).
Compute (true && false).

(** Упражнение 2. Какой тип у функций negb и andb?
    Упражнение 3. Определите функцию orb. Задайте для неё нотацию ||. *)

Lemma negb_involutive : ∀ b, negb (negb b) = b.
Proof.
  intros b. destruct b.
  - simpl. reflexivity.
  - simpl. reflexivity.
Qed.

(** Упражнение 4. Докажите коммутативность orb. *)

(** Индукция *)

Inductive nat :=
| O
| S (n : nat).

Local Notation "0" := O.
Local Notation "1" := (S O).
Local Notation "2" := (S (S O)).
Local Notation "3" := (S (S (S O))).

Fixpoint add (n m : nat) : nat :=
  match n with
  | O   => m
  | S n => S (add n m)
  end.

Local Notation "m + n" := (add m n).

Lemma add_0_l : ∀ n, 0 + n = n.
Proof.
  intros n. simpl. reflexivity.
Qed.

Lemma add_0_r : ∀ n, n + 0 = n.
Proof.
  intros n. induction n as [| n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma add_0_r' : ∀ n, n + 0 = n.
Proof.
  intros n. induction n as [| n IH].
  - reflexivity.
  - simpl. apply f_equal. apply IH.
Qed.

Search (?x = ?y → ?f ?x = ?f ?y).

(** Упражнение 5. Докажите ассоциативность сложения:
    ∀ m n o : nat, m + (n + o) = (m + n) + o. *)

(** Ответы к упражнениям 1–5 *)

Inductive T3 := x1 | x2 | x3.

Check negb.
(* negb : bool → bool *)
Check andb.
(* andb : bool → bool → bool *)

Definition orb (b1 b2 : bool) : bool :=
  match b1 with
  | true  => true
  | false => b2
  end.

Notation "b1 || b2" := (orb b1 b2).

Lemma orb_comm : ∀ b1 b2, b1 || b2 = b2 || b1.
Proof.
  intros b1 b2. destruct b1.
  - destruct b2.
    + reflexivity.
    + reflexivity.
  - destruct b2.
    + reflexivity.
    + reflexivity.
Qed.

Lemma add_assoc' : ∀ m n o : nat, m + (n + o) = (m + n) + o.
Proof.
  intros m n o. induction m as [| m IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End FirstProofs.

From Stdlib Require Import Arith FunInd Lia List Recdef ZArith.
Import ListNotations.
Local Open Scope nat_scope.

(** Сигма-типы *)

Section Words.
  Local Open Scope Z_scope.

  Definition modulus : Z := 2 ^ 512.
  Definition V512 := {x : Z | -1 < x < modulus}.
  Definition unsigned (w : V512) : Z := proj1_sig w.

  Check @exist.

  Definition pack_word (z : Z) (Hz : 0 <= z < modulus) : V512.
  Proof.
    refine (exist _ z _).
    lia.
  Defined.

  Example read_packed_word (z : Z) (Hz : 0 <= z < modulus) :
    unsigned (pack_word z Hz) = z.
  Proof. reflexivity. Qed.

  (** Упражнение 6. Извлеките границы из произвольного слова. *)
  Lemma word_bounds (w : V512) : -1 < unsigned w < modulus.
  Proof.
    destruct w as [z Hz].
    exact Hz.
  Qed.

  Definition repr (z : Z) : V512.
  Proof.
    refine (pack_word (z mod modulus) _).
    apply Z.mod_pos_bound. easy.
  Defined.

  Compute (unsigned (repr (modulus + 3))).

  Lemma unsigned_repr (z : Z) :
    0 <= z < modulus → unsigned (repr z) = z.
  Proof.
    intro Hz.
    change (z mod modulus = z).
    apply Z.mod_small. exact Hz.
  Qed.

  (** Упражнение 7. Прочитайте значение следующего слова при условии,
      что прибавление единицы укладывается в диапазон. *)
  Lemma next_word_value (w : V512) :
    unsigned w + 1 < modulus →
    unsigned (repr (unsigned w + 1)) = unsigned w + 1.
  Proof.
    intro H.
    apply unsigned_repr.
    assert (Hw : -1 < unsigned w < modulus) by apply word_bounds.
    lia.
  Qed.
End Words.

(** * Рекурсия по длине и функциональная индукция *)

(** Разбиваем список на последовательные блоки по k элементов.
    Последний блок может быть короче. *)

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

  Check chunks_equation.
  Check chunks_ind.

  Lemma concat_chunks (xs : list A) : concat (chunks xs) = xs.
  Proof.
    functional induction (chunks xs) as [xs Hnil | xs x tail Hcons IH].
    - reflexivity.
    - simpl. rewrite IH. apply firstn_skipn.
  Qed.

  (** Упражнение 8. Докажите, что длина каждого блока не превосходит k. *)
  Lemma chunks_bounded (xs : list A) :
    Forall (fun block => length block <= k) (chunks xs).
  Proof.
    functional induction (chunks xs) as [xs Hnil | xs x tail Hcons IH].
    - constructor.
    - constructor.
      + apply firstn_le_length.
      + exact IH.
  Qed.
End Blocks.

Compute (chunks 3 (Nat.lt_0_succ 2) [1; 2; 3; 4; 5]).
(* = [[1; 2; 3]; [4; 5]] : list (list nat) *)
