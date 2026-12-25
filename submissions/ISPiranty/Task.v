Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith.
From Stdlib Require Import FunInd Recdef.

Import ListNotations.
Open Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

Definition H512_stage3 (M : list bool) (h N Sig : V512) : V512 :=
  let m :=
    toV (M ++ [true] ++ (repeat false (511 - length M))) in
  let h := g N (h, m) in
  let N := (N ⊞ (of_nat (length M))) in
  let Sig := Sig ⊞ m in
  let h := g zero (h, N) in
  let h := g zero (h, Sig) in
  h.


Function H512_stage2 (M : list bool) (h N Sig : V512) {measure length M}
  : V512 :=
  if (length M <? 512)%nat then
    H512_stage3 M h N Sig
  else
    let m := toV (firstn 512 M) in
    let M' := skipn 512 M in
    let h := g N (h, m) in
    let N := (N ⊞ of_nat 512) in
    let Sig := Sig ⊞ m in
    let M := M' in
    H512_stage2 M h N Sig.
Proof.
  intros M h N Sig Hlen.
  apply Nat.ltb_ge in Hlen.
  rewrite length_skipn.
  lia.
Defined.

Definition H512_stage1 (M : list bool) : V512 :=
  let h := repr 0 in
  let N := repr 0 in
  let Sig := repr 0 in
  H512_stage2 M h N Sig.

Definition H512 (M : list bool) : V512 := H512_stage1 M.

Fixpoint hex_to_bits (width : nat) (x : Z) : list bool :=
  match width with
  | O => []
  | S width' => Z.testbit x 0 :: hex_to_bits width' (Z.shiftr x 1)
  end.

Definition test1_input : Z := 0x323130393837363534333231303938373635343332313039383736353433323130393837363534333231303938373635343332313039383736353433323130.
Definition test1_ans : Z := 0x486f64c1917879417fef082b3381a4e211c324f074654c38823a7b76f830ad00fa1fbae42b1285c0352f227524bc9ab16254288dd6863dccd5b9f54a1ad0541b.
Definition test1_input_list : list bool := hex_to_bits 504 test1_input.
Definition test1_output : Z := unsigned (H512 test1_input_list).
Theorem test1: test1_output = test1_ans.
Proof.
  vm_compute.
  reflexivity.
Qed.

(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

Search (Z.lxor ?x ?x = 0).
Search (Z.lxor ?x 0 = ?x).
Search (Z.lxor _ (Z.lxor _ _) = _).

Lemma unsigned_eq (x y : V512) :
  unsigned x = unsigned y -> x = y.
Proof.
Admitted.

Lemma xor_self (x : V512) :
  x ⊕ x = zero.
Proof.
  apply unsigned_eq.
  rewrite unsigned_xor.
  apply Z.lxor_nilpotent.
Qed.

Lemma xor_zero_l (x : V512) :
  zero ⊕ x = x.
Proof.
  apply unsigned_eq.
  rewrite unsigned_xor.
  apply Z.lxor_0_l.
Qed.

Lemma xor_zero_r (x : V512) :
  x ⊕ zero = x.
Proof.
  apply unsigned_eq.
  rewrite unsigned_xor.
  apply Z.lxor_0_r.
Qed.

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  set (m := repr 1).
  set (K := LPS zero).
  set (h := E K zero ⊕ E K m ⊕ m).

  exists zero, h, (zero, zero), (h, m).
  split.
  - intro Heq.
    apply (f_equal
      (fun p : V512 * (V512 * V512) => snd (snd p))) in Heq.
    simpl in Heq.
    discriminate Heq.
  - unfold g.
    rewrite xor_zero_l, xor_self, !xor_zero_r.
    unfold h.
Admitted.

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

Definition find_collision (M₁ M₂ : list bool) :
  V512 * (V512 * V512) * (V512 * V512).
Admitted.

(** **  Задание 3

     Докажите корректность фукции `find_collision`.
     Это даёт доказательство условной устойчивости к коллизиям функции `H512`:
     если `g` устойчива к коллизиям, то и `H512` тоже. *)

Theorem H512_collision_res : ∀ M₁ M₂ : list bool,
  Z.of_nat (length M₁) < modulus →
  Z.of_nat (length M₂) < modulus →
  collision H512 M₁ M₂ →
  let '(N, s₁, s₂) := find_collision M₁ M₂ in
  collision (g N) s₁ s₂.
Proof.
Admitted.
