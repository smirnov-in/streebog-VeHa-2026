Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith.

Import ListNotations.
Open Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

(** * Реализация процедуры вычисления хэш-кода по ГОСТ Р 34.11—2012

    Файл реализует этапы 1–3 п. 8 стандарта на основе библиотеки
    [Streebog.v] (функция сжатия [g] и вспомогательные преобразования).

    Принята во внимание поправка к ГОСТ Р 34.11—2012 (ИУС № 6, 2018 г.),
    опубликованная на стр. 1 документа (лист «Поправка»):
      пункт 8.3, шаг 3.4:
        напечатано:  Σ := Vec512(Int512(Σ) ⊞ Int512(|m|));
        должно быть: Σ := Vec512(Int512(Σ) ⊞ Int512(m)).
    То есть в шаге 3.4 к сумме Σ прибавляется само значение блока m
    (дополненного фрагмента сообщения), а не его длина |m|. В реализации
    это отражено в определении [stage3] (строка «Σ := Σ ⊞ m»).

    Сообщения представляются списками бит в little-endian порядке:
    голова списка — бит с номером 0, т.е. крайний правый бит двоичной
    строки стандарта. При таком соглашении функции [toZ] и [toV] из
    [Streebog.v] совпадают с отображением Int512 стандарта.

    Этап 2 обрабатывает полные 512-битные блоки, начиная с крайнего
    левого. В little-endian списке крайний левый блок строки занимает
    последние 512 элементов, а очередной обрабатываемый блок —
    [firstn 512 M].

    Реализация проверена контрольными примерами приложения А стандарта:
    H512(M1), H256(M1), H512(M2), H256(M2). *)

(** ** Этап 1 (п. 8.1): инициализационные векторы (п. 5.1) *)

(** IV для функции с длиной хэш-кода 512 бит: [0^512]. *)
Definition IV512 : V512 := zero.

(** IV для функции с длиной хэш-кода 256 бит: [(00000001)^64].
    Число 0x0101…01 из 64 байт равно (2^512 − 1) / 255. *)
Definition IV256 : V512 := repr ((2 ^ 512 - 1) / 255).

(** ** Этап 3 (п. 8.3): дополнение и финальные преобразования

    [r] — остаток сообщения, длина которого строго меньше 512 бит. *)

Definition stage3 (r : list bool) (h N Sigma : V512) : V512 :=
  (* 3.1: m := 0^(511-|r|) || 1 || r.
     В числовом представлении: младшие |r| бит — биты сообщения [r],
     бит с номером |r| равен 1, остальные биты — нули. *)
  let m := repr (toZ r + 2 ^ Z.of_nat (length r)) in
  (* 3.2: h := g_N(h, m) *)
  let h := g N (h, m) in
  (* 3.3: N := Vec512(Int512(N) ⊞ |r|) *)
  let N := add N (of_nat (length r)) in
  (* 3.4 (с поправкой ИУС № 6 2018 г.):
     Σ := Vec512(Int512(Σ) ⊞ Int512(m)) — прибавляется значение m,
     а не длина |m|, как было ошибочно напечатано в исходном издании. *)
  let Sigma := add Sigma m in
  (* 3.5–3.6: h := g_0(h, N), затем h := g_0(h, Σ) *)
  g zero (g zero (h, N), Sigma).

(** ** Этап 2 (п. 8.2): обработка полных 512-битных блоков

    Аргумент [fuel] обеспечивает структурную рекурсию; при вызове он
    равен длине сообщения, а значит не меньше длины текущего остатка.
    Поэтому в ветви [O] остаток пуст, а условие ветви [S] проверяет
    шаг 2.1 стандарта: переход к этапу 3 при |M| < 512. *)

Fixpoint stage2 (fuel : nat) (M : list bool) (h N Sigma : V512) : V512 :=
  match fuel with
  | O => stage3 M h N Sigma
  | S fuel' =>
      if Nat.ltb (length M) 512 then
        stage3 M h N Sigma
      else
        (* 2.2: M = M' || m, где m — последние 512 бит строки,
           т.е. первые 512 элементов little-endian списка *)
        let m := firstn 512 M in
        stage2 fuel' (skipn 512 M)
          (* 2.3: h := g_N(h, m) *)
          (g N (h, toV m))
          (* 2.4: N := Vec512(Int512(N) ⊞ |m|), где |m| = 512 *)
          (add N (of_nat 512))
          (* 2.5: Σ := Vec512(Int512(Σ) ⊞ Int512(m)) *)
          (add Sigma (toV m))
  end.

(** ** Процедура вычисления хэш-кода (п. 8, этапы 1–3)

    Реализует функцию хэширования с длиной хэш-кода 512 бит.
    Совместима с заданием 1 из [Task.v]. *)

Definition H512 (M : list bool) : V512 :=
  (* Этап 1: h := IV; N := 0^512; Σ := 0^512 *)
  stage2 (length M) M IV512 zero zero.


(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

From Stdlib Require Import ProofIrrelevance.

Section XorAlgebra.

Lemma unsigned_inj : ∀ x y : V512, unsigned x = unsigned y → x = y.
Proof.
  intros [x Hx] [y Hy] H. simpl in H. subst y.
  f_equal. apply proof_irrelevance.
Qed.

Lemma unsigned_zero : unsigned zero = 0.
Proof.
  unfold zero, repr, unsigned. simpl.
  apply Z.mod_0_l. unfold modulus. lia.
Qed.

Lemma unsigned_of_nat_1 : unsigned (of_nat 1) = 1.
Proof.
  unfold of_nat, repr, unsigned. simpl.
  rewrite Z.mod_small. reflexivity.
  split. lia.
  unfold modulus. vm_compute. reflexivity.
Qed.

Lemma xor_comm : ∀ x y : V512, x ⊕ y = y ⊕ x.
Proof.
  intros x y. apply unsigned_inj.
  rewrite !unsigned_xor, Z.lxor_comm. reflexivity.
Qed.

Lemma xor_assoc : ∀ x y z : V512, (x ⊕ y) ⊕ z = x ⊕ (y ⊕ z).
Proof.
  intros x y z. apply unsigned_inj.
  rewrite !unsigned_xor, Z.lxor_assoc. reflexivity.
Qed.

Lemma xor_zero_r : ∀ x : V512, x ⊕ zero = x.
Proof.
  intros x. apply unsigned_inj.
  rewrite unsigned_xor, unsigned_zero, Z.lxor_0_r. reflexivity.
Qed.

Lemma xor_zero_l : ∀ x : V512, zero ⊕ x = x.
Proof.
  intros x. rewrite xor_comm. apply xor_zero_r.
Qed.

Lemma xor_self : ∀ x : V512, x ⊕ x = zero.
Proof.
  intros x. apply unsigned_inj.
  rewrite unsigned_xor, Z.lxor_nilpotent, <- unsigned_zero. reflexivity.
Qed.

Lemma xor_alg : ∀ a b o : V512,
  (b ⊕ ((a ⊕ b) ⊕ o)) ⊕ o = a.
Proof.
  intros a b o.
  rewrite (xor_assoc b ((a ⊕ b) ⊕ o) o).
  rewrite (xor_assoc (a ⊕ b) o o).
  rewrite xor_self, xor_zero_r.
  rewrite (xor_comm a b).
  rewrite <- (xor_assoc b b a).
  rewrite xor_self, xor_zero_l.
  reflexivity.
Qed.

End XorAlgebra.

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  pose (e0 := E (L (P (SS zero))) zero).
  pose (e1 := E (L (P (SS zero))) (of_nat 1)).
  pose (d := (e0 ⊕ e1) ⊕ of_nat 1).
  exists zero, d, (zero, zero), (d, of_nat 1).
  split.
  - intro H.
    assert (Hs : (zero, zero) = (d, of_nat 1)).
    { apply (f_equal snd) in H. exact H. }
    assert (H1 : zero = of_nat 1).
    { apply (f_equal (fun p : V512 * V512 => snd p)) in Hs.
      exact Hs. }
    apply (f_equal unsigned) in H1.
    rewrite unsigned_zero, unsigned_of_nat_1 in H1.
    discriminate H1.
  - change (g zero (zero, zero) = g d (d, of_nat 1)).
    unfold g.
    fold e0 e1 d.
    rewrite (xor_self zero), (xor_self d).
    rewrite (xor_zero_r (E (L (P (SS zero))) zero ⊕ zero)).
    rewrite (xor_zero_r (E (L (P (SS zero))) zero)).
    change (e0 = e1 ⊕ d ⊕ of_nat 1).
    unfold d.
    symmetry. apply xor_alg.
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

Definition veq (x y : V512) : bool := Z.eqb (unsigned x) (unsigned y).

Definition peq (p q : V512 * V512) : bool :=
  veq (fst p) (fst q) && veq (snd p) (snd q).

Definition pad (r : list bool) : V512 :=
  repr (toZ r + 2 ^ Z.of_nat (length r)).

Definition final_inputs (r : list bool) (h N Sigma : V512)
  : list (V512 * (V512 * V512)) :=
  let m := pad r in
  let hA := g N (h, m) in
  let N1 := add N (of_nat (length r)) in
  let S1 := add Sigma m in
  let hB := g zero (hA, N1) in
  (N, (h, m)) :: (zero, (hA, N1)) :: (zero, (hB, S1)) :: nil.

Fixpoint g_inputs (fuel : nat) (M : list bool) (h N Sigma : V512)
  : list (V512 * (V512 * V512)) :=
  match fuel with
  | O => final_inputs M h N Sigma
  | S fuel' =>
      if Nat.ltb (length M) 512 then final_inputs M h N Sigma
      else
        let m := toV (firstn 512 M) in
        (N, (h, m)) ::
          g_inputs fuel' (skipn 512 M) (g N (h, m))
            (add N (of_nat 512)) (add Sigma m)
  end.

Fixpoint find_aux (l1 l2 : list (V512 * (V512 * V512)))
  : option (V512 * (V512 * V512) * (V512 * V512)) :=
  match l1, l2 with
  | [], _ | _, [] => None
  | (N1, s1) :: t1, (N2, s2) :: t2 =>
      if veq N1 N2 && negb (peq s1 s2) && veq (g N1 s1) (g N2 s2)
      then Some (N1, s1, s2)
      else find_aux t1 t2
  end.

Definition find_collision (M₁ M₂ : list bool) :
  V512 * (V512 * V512) * (V512 * V512) :=
  let l1 := rev (g_inputs (length M₁) M₁ IV512 zero zero) in
  let l2 := rev (g_inputs (length M₂) M₂ IV512 zero zero) in
  match find_aux l1 l2 with
  | Some r => r
  | None => (zero, (zero, zero), (zero, zero))
  end.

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
