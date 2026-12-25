Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith.

Import ListNotations.
Open Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

Definition H512_Step3 (M : list bool) (h N Sigma : V512) : V512 :=
  let size := length M in
  let padded := M ++ [true] in
  let m := toV padded in
  let h1 := g N (h, m) in
  let N1 := N ⊞ of_nat size in
  let Sigma1 := Sigma ⊞ m in
  let h2 := g zero (h1, N1) in
  g zero (h2, Sigma1).

Fixpoint H512_Step2 (blocks : nat) (M : list bool) (h N Sigma : V512) : V512 :=
  match blocks with
  | O => H512_Step3 M h N Sigma
  | S k =>
      let block := firstn 512 M in
      let M' := skipn 512 M in
      let m := toV block in
      let h1 := g N (h, m) in
      let N1 := N ⊞ of_nat 512 in
      let Sigma1 := Sigma ⊞ m in
      H512_Step2 k M' h1 N1 Sigma1
  end.

Definition H512 (M : list bool) : V512 :=
  let IV := zero in
  let h := IV in
  let N := zero in
  let Sigma := zero in
  let blocks := Nat.div (length M) 512 in
  H512_Step2 blocks M h N Sigma.

(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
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
