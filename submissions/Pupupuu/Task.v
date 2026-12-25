Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith.
From Stdlib Require Import Eqdep_dec.
Import ListNotations.
Open Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

(** Этап 1: h := IV, N := 0^512, Σ := 0^512 *)
Definition stage_1 (IV : V512) : V512 * V512 * V512 :=
  let h := IV in
  let N := zero in
  let Σ := zero in
  (h, N, Σ).

(** Этап 2: обработка полных 512-битных блоков *)
Fixpoint stage_2 (k: nat) (h N Σ : V512) (M : list bool) : V512 * V512 * V512 * list bool :=
  match k with
  | O => (h, N, Σ, M)
  | S k' =>
      let m := toV (firstn 512 M) in (* toZ внутри toV читает list bool в little-endian *)
      let h := g N (h, m) in
      let N := add N (of_nat 512%nat) in
      let Σ := add Σ m in
      let M := skipn 512 M in (* помним про little-endian *)
      stage_2 k' h N Σ M
  end.

Definition padding (M : list bool) : list bool :=
  M ++ true :: repeat false (511 - length M)%nat.

(** Этап 3: дополнение последнего блока *)
Definition stage_3 (h N Σ : V512) (M : list bool) : V512 :=
  let m := toV (padding M) in
  let h := g N (h, m) in
  let N := add N (of_nat (length M)) in
  let Σ := add Σ m in
  let h := g zero (h, N) in
  g zero (h, Σ).

Definition IV512 : V512 := zero.

Definition H512 (M : list bool) : V512 :=
  let '(h, N, Σ) := stage_1 IV512 in
  let k := Nat.div (length M) 512 in
  let '(h, N, Σ, M') := stage_2 k h N Σ M in
  stage_3 h N Σ M'.



(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

Lemma unsigned_zero : unsigned zero = 0.
Proof. apply unsigned_repr. split; [lia | easy]. Qed.

Lemma unsigned_one : unsigned (repr 1) = 1.
Proof. apply unsigned_repr. split; [lia | easy]. Qed.

(* Search Z.lxor. *)
(* Search (Z.lxor ?x ?x). *)
(* Check Z.lxor_assoc. *)

(** Алгоритм решения:
    Разбираем функцию g(N, (h, m)) = E(LPS(h ⊕ N), m) ⊕ h ⊕ m и прикидываем:
     - смотрим, где в g используются аргументы h, N, m (используемые в сигнатуре теоремы)
     - подставляем самые простые случаи (0 и 1) в переменные и прикидываем что должно стоять слева и справа, чтобы g N₁ s₁ = g N₂ s₂
     - для упрощения функции, берем m = 0, чтобы убрать ⊕ в конце формулы и зафиксировать m внутри E. тогда в E(LPS(x), 0) мы можем не смотреть, просто взять это за функцию f: g(N, (h, 0)) = f(h ⊕ N) ⊕ h. работаем теперь с ней
     - придумываем вход слева:
         - подставляем N1, h1, m1 = 0, тогда на выходе f1(0)
     - подбираем вход справа, чтобы выход тоже стал f2(0):
         - другое число кроме 0, самое простое - 1. т.е. нужно h2 ⊕ N2 = 1, тогда g2 = f2(1) ⊕ h2
         - чтобы g2 стало равно f(0), подбираем h₂ так, чтобы f(1) сократилось по xor: h₂ = f(0) ⊕ f(1)
         - подбираем N₂, чтобы выполнялось  условие h₂ ⊕ N₂ = 1: N₂ = h₂ ⊕ 1.
*)
(* N - счетчик обработанных бит, s - пара (h, m) - (промежуточный хэш, блок сообщения) *)
Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  set (f := λ x : V512, E(LPS x) zero).
  set (h₂ := f zero ⊕ f (repr 1)).
  set (N₂ := h₂ ⊕ (repr 1)).
  exists zero, N₂, (zero, zero), (h₂, zero).
  split.
  - (* Разные входы: (zero, (zero, zero)) ≠ (N₂, (h₂, zero)) *)
    intro Hzzz.
    assert (H1 : zero = N₂) by exact (f_equal fst Hzzz).
    assert (H2 : zero = h₂) by exact (f_equal (λ p, fst (snd p)) Hzzz).
    apply (f_equal unsigned) in H1.
    unfold N₂ in H1.
    rewrite <- H2, unsigned_xor, unsigned_zero, unsigned_one in H1.
    discriminate H1.
  - (* Выходы равны: g zero (zero, zero) = g N₂ (h₂, zero) *)
    unfold g.
    change (f (zero ⊕ zero) ⊕ zero ⊕ zero = f (h₂ ⊕ N₂) ⊕ h₂ ⊕ zero).
    clearbody f. (* чтобы при rewrite не разворачивать все раунды внутри f*)
    assert (H0 : zero ⊕ zero = zero).
    {
      unfold xor.
      rewrite unsigned_zero.
      rewrite Z.lxor_0_l.
      reflexivity.
    }
    rewrite H0.
    assert (H1 : h₂ ⊕ N₂ = repr 1).
    {
      unfold xor.
      apply (f_equal repr).
      unfold N₂.
      rewrite unsigned_xor.
      rewrite unsigned_one.
      rewrite <- Z.lxor_assoc.
      rewrite (Z.lxor_nilpotent (unsigned h₂)). 
      rewrite Z.lxor_0_l.
      reflexivity.
    }
    rewrite H1.
    apply (f_equal repr).
    unfold h₂.
    rewrite !Z.lxor_0_r.
    rewrite !unsigned_xor.
    rewrite unsigned_zero.
    rewrite !Z.lxor_0_r.
    rewrite (Z.lxor_comm (unsigned (f zero)) (unsigned (f (repr 1)))).
    rewrite <- Z.lxor_assoc.
    rewrite (Z.lxor_nilpotent (unsigned (f (repr 1)))).
    rewrite Z.lxor_0_l.
    reflexivity.
Qed.

(** В задании 2а значения `N₁` и `N₂` могут различаться. Поэтому полученная
    пара является коллизией отображения `(N, s) ↦ g N s`, но не обязательно
    коллизией какой-либо функции `g N` с фиксированным значением `N`.

    Для редукции в следующем задании требуется найти одно значение `N`
    и различные `s₁`, `s₂`, для которых `g N s₁ = g N s₂`,
    то есть выполняется `collision (g N) s₁ s₂` 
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

Definition Call : Type := (V512 * V512).

Definition stage_3_calls (h N Σ : V512) (M : list bool): Call * Call * Call :=
  let m := toV (padding M) in
  let h' := g N (h, m) in
  let N' := add N (of_nat (length M)) in
  let Σ' := add Σ m in
  let h'' := g zero (h', N') in
  ((h'', Σ'), (h', N'), (h, m)).

Definition V512_eqb (x y : V512) : bool :=
  Z.eqb (unsigned x) (unsigned y).

(* Сравнение 2х пар (h, m) *)
Definition pair_eqb (s₁ s₂ : V512 * V512) : bool :=
  let '(h₁, m₁) := s₁ in
  let '(h₂, m₂) := s₂ in
  andb (V512_eqb h₁ h₂) (V512_eqb m₁ m₂).

(* Поиск коллизий среди блоков в stage_2 *)
Fixpoint find_collision_in_stage_2 (k : nat) (h₁ h₂ N : V512) (M₁ M₂ : list bool) : V512 * (V512 * V512) * (V512 * V512) :=
  match k with 
  | O    => (N, (h₁, zero), (h₂, zero)) (* сюда не дойдем при настоящей коллизии *)
  | S k' => 
      let m₁ := toV (firstn 512%nat M₁) in
      let m₂ := toV (firstn 512%nat M₂) in
      let h₁' := g N (h₁, m₁) in
      let h₂' := g N (h₂, m₂) in
      if andb (negb (pair_eqb (h₁, m₁) (h₂, m₂))) (V512_eqb h₁' h₂') then
        (N, (h₁, m₁), (h₂, m₂))
      else
        let N' := add N (of_nat 512%nat) in
        find_collision_in_stage_2 k' h₁' h₂' N' (skipn 512%nat M₁) (skipn 512%nat M₂)
  end.

(** Идея решения: Т.к. внутри H512 результат строится цепочкой вызовов функции сжатия g, где-то по дороге разные данные должны были 
схлопнуться в одинаковый выход. Функция find_collision проверяет вызовы g с конца к началу и возвращает первый шаг, где выходы уже совпали, а входы были разными. *)
(** Алгоритм поиска коллизии `g N` по коллизии `H512 M₁ = H512 M₂` (при `M₁ ≠ M₂`):

    1. Если длины сообщений различаются (`length M₁ ≠ length M₂`), проходить по
       блокам `stage_2` не нужно: в конце `stage_3` итоговые счётчики длин
       `N₁` и `N₂` различны (при `length M < 2^512`). Коллизия гарантированно
       возникает на одном из двух последних вызовов `g zero` в `stage_3`:
       - либо на вызове `h_N := g zero (h, N)` (входы различны, т.к. `N₁ ≠ N₂`,
         а выходы совпали),
       - либо на финальном вызове `g zero (h_N, Σ)` (если `h_N1 ≠ h_N2`, то
         входы различны, а выходы равны по условию `H512 M₁ = H512 M₂`).

    2. Если длины сообщений совпадают (`length M₁ = length M₂`), то число полных
       блоков `k` и значения счётчика `N` на каждом шаге `stage_2` и в первом
       вызове `stage_3` у обоих сообщений одинаковы. Мы проходим по всем вызовам
       `g` в `stage_2` и `stage_3` (удобнее с конца к началу, отталкиваясь от
       равенства `H512 M₁ = H512 M₂`) и ищем шаг, на котором входы `(h, m)`
       различаются, а выходы `g N` совпадают. Поскольку `M₁ ≠ M₂`, а финальные
       хэши равны, такой шаг обязательно найдётся. *)
       
Definition find_collision (M₁ M₂ : list bool) : V512 * (V512 * V512) * (V512 * V512) := 
  (* Прогоняем этапы stage_1, stage_2, stage_3 для каждого сообщения*)
  let run_stages_1_2 M :=
    let '(h0, N0', Σ0) := stage_1 IV512 in
    let k := Nat.div (length M) 512%nat in
    stage_2 k h0 N0' Σ0 M in
  let '(h₁, N₁, Σ₁, M₁') := run_stages_1_2 M₁ in
  let '(h₂, N₂, Σ₂, M₂') := run_stages_1_2 M₂ in

  (* Шаги stage_3 *)
  let '(call₁_3, call₁_2, call₁_1) := stage_3_calls h₁ N₁ Σ₁ M₁' in
  let '(call₂_3, call₂_2, call₂_1) := stage_3_calls h₂ N₂ Σ₂ M₂' in

  (* Проверяем вызовы g с конца к началу *)
  (* TODO можно еще в combine переписать*)
  if negb (pair_eqb call₁_3 call₂_3) then
    (zero, call₁_3, call₂_3)
  else if negb (pair_eqb call₁_2 call₂_2) then
    (zero, call₁_2, call₂_2)
  else if negb (pair_eqb call₁_1 call₂_1) then
    (N₁, call₁_1, call₂_1)
  else
    let k := Nat.div (length M₁) 512%nat in
    find_collision_in_stage_2 k IV512 IV512 zero M₁ M₂.



(** **  Задание 3

     Докажите корректность фукции `find_collision`.
     Это даёт доказательство условной устойчивости к коллизиям функции `H512`:
     если `g` устойчива к коллизиям, то и `H512` тоже. *)

(* Search Nat.div. *)
(* Search Nat.modulo. *)


(* Вспомогательные леммы *)
Module H512_lemmas.

  Lemma V512_eq : ∀ x y : V512, unsigned x = unsigned y → x = y.
  Proof.
    intros [x [Hx1 Hx2]] [y [Hy1 Hy2]] H; simpl in H; subst.
    f_equal; f_equal; apply eq_proofs_unicity; intros [] []; auto; right; discriminate.
  Qed.

  Lemma add_of_nat : ∀ a b : nat, add (of_nat a) (of_nat b) = of_nat (a + b)%nat.
  Proof.
    intros a b. apply V512_eq. unfold add, of_nat.
    assert (H : forall z, unsigned (repr z) = z mod modulus) by reflexivity.
    rewrite !H, <- Z.add_mod, Nat2Z.inj_add; [reflexivity | discriminate].
  Qed.

  Definition n_blocks (M : list bool) : nat := (length M / 512)%nat.

  Lemma stage_2_eq : ∀ k h l Σ M, ∃ h' Σ',
      stage_2 k h (of_nat l) Σ M =
      (h', of_nat (l + 512 * k)%nat, Σ', skipn (512 * k)%nat M).
  Proof.
    induction k as [| k' IH]; intros h l Σ M; cbn [stage_2].
    - exists h, Σ. rewrite Nat.mul_0_r, Nat.add_0_r. reflexivity.
    - rewrite add_of_nat.
      destruct (IH (g (of_nat l) (h, toV (firstn 512%nat M)))
                   (l + 512)%nat
                   (add Σ (toV (firstn 512%nat M)))
                   (skipn 512%nat M)) as [h' [Σ' H]].
      exists h', Σ'. rewrite H, skipn_skipn. f_equal.
      + f_equal. f_equal. f_equal. lia.
      + f_equal. lia.
  Qed.

  Lemma total_len_V512 : ∀ M : list bool,
    add (of_nat (512 * (length M / 512))%nat) 
      (of_nat (length (skipn (512 * (length M / 512))%nat M))) = of_nat (length M).
  Proof.
    intro M.
    rewrite add_of_nat, length_skipn.
    f_equal.
    assert (H512 : (512 ≠ 0)%nat) by lia.
    assert (H := Nat.div_mod (length M) 512 H512).
    lia.
  Qed.

  Lemma V512_eqb_true : ∀ x y : V512, V512_eqb x y = true ↔ x = y.
  Proof.
    intros x y.
    unfold V512_eqb.
    rewrite Z.eqb_eq.
    split.
    - intro H. apply V512_eq. exact H.
    - intro H. rewrite H. reflexivity.
  Qed.

  Lemma pair_eqb_true : ∀ (h₁ m₁ h₂ m₂ : V512),
    pair_eqb (h₁, m₁) (h₂, m₂) = true ↔ h₁ = h₂ ∧ m₁ = m₂.
  Proof.
    intros h₁ m₁ h₂ m₂.
    unfold pair_eqb.
    rewrite andb_true_iff, !V512_eqb_true.
    reflexivity.
  Qed.

  Lemma pair_eqb_false : ∀ s₁ s₂ : V512 * V512,
    pair_eqb s₁ s₂ = false → s₁ ≠ s₂.
  Proof.
    intros [h₁ m₁] [h₂ m₂] Hf Heq.
    injection Heq as Hh Hm.
    subst.
    assert (Ht : pair_eqb (h₂, m₂) (h₂, m₂) = true).
    { apply pair_eqb_true. split; reflexivity. }
    rewrite Hf in Ht.
    discriminate.
  Qed.

  Lemma of_nat_inj : ∀ a b : nat,
    Z.of_nat a < modulus → 
    Z.of_nat b < modulus → 
      of_nat a = of_nat b → a = b.
  Proof.
    intros a b Ha Hb Heq.
    apply (f_equal unsigned) in Heq. unfold of_nat in Heq.
    rewrite !unsigned_repr in Heq by lia. lia.
  Qed.

  Lemma repeat_false_true_inj : ∀ n₁ n₂ l₁ l₂,
    repeat false n₁ ++ true :: l₁ = repeat false n₂ ++ true :: l₂ → l₁ = l₂.
  Proof.
    induction n₁ as [| n₁' IH]; destruct n₂ as [| n₂']; intros l₁ l₂ H; cbn [repeat app] in H.
    - injection H as H. exact H.
    - discriminate H.
    - discriminate H.
    - injection H as H. eapply IH. exact H.
  Qed.

  (* Если дополненные блоки равны, то равны исходные концы сообщений *)
  (* написал агент по сигнатуре *)
  Lemma padding_inj : ∀ M₁ M₂, padding M₁ = padding M₂ → M₁ = M₂.
  Proof.
    intros M₁ M₂ H.
    unfold padding in H.
    apply (f_equal (@rev bool)) in H.
    rewrite !rev_app_distr in H.
    simpl in H.
    rewrite !rev_repeat in H.
    rewrite <- !app_assoc in H.
    simpl in H.
    apply repeat_false_true_inj in H.
    apply (f_equal (@rev bool)) in H.
    rewrite !rev_involutive in H.
    exact H.
  Qed.

  (* написал агент по сигнатуре *)
  Lemma toZ_inj : ∀ bs₁ bs₂ : list bool,
    length bs₁ = length bs₂ →
    toZ bs₁ = toZ bs₂ →
    bs₁ = bs₂.
  Proof.
    induction bs₁ as [| b₁ bs₁ IH]; intros [| b₂ bs₂] Hlen Hval.
    - reflexivity.
    - discriminate Hlen.
    - discriminate Hlen.
    - cbn [length] in Hlen.
      cbn [toZ] in Hval.
      assert (Hb : b₁ = b₂).
      {
        destruct b₁, b₂; cbn [Z.b2z] in Hval.
        - reflexivity.
        - exfalso. lia.
        - exfalso. lia.
        - reflexivity.
      }
      subst b₂.
      f_equal.
      apply IH; lia.
  Qed.


  (* разные 512-битные списки не склеиваются в одно слово*)
  Lemma toV_inj : ∀ bs₁ bs₂ : list bool,
    length bs₁ = 512%nat →
    length bs₂ = 512%nat →
    toV bs₁ = toV bs₂ →
    bs₁ = bs₂.
  Proof.
    intros bs₁ bs₂ Hlen1 Hlen2 Heq.
    apply toZ_inj.
    - lia.
    - apply (f_equal unsigned) in Heq.
      unfold toV in Heq.
      assert (Hb1 : toZ bs₁ < modulus).
      {
        assert (H : (length bs₁ <= 512)%nat) by lia.
        apply toZ_bound in H.
        rewrite two_power_nat_equiv in H.
        exact H.
      }
      assert (Hb2 : toZ bs₂ < modulus).
      {
        assert (H : (length bs₂ <= 512)%nat) by lia.
        apply toZ_bound in H.
        rewrite two_power_nat_equiv in H.
        exact H.
      }
      assert (Hn1 := toZ_nonneg bs₁).
      assert (Hn2 := toZ_nonneg bs₂).
      rewrite unsigned_repr in Heq by lia.
      rewrite unsigned_repr in Heq by lia.
      exact Heq.
  Qed.

  Lemma padding_length : ∀ M : list bool,
    (length M < 512)%nat → length (padding M) = 512%nat.
  Proof.
    intros M Hlt.
    unfold padding.
    rewrite length_app.
    cbn [length].
    rewrite repeat_length.
    lia.
  Qed.

  (* длина хвоста меньше 512 бит*)
  Lemma m_length_lt : ∀ M : list bool,
    (length (skipn (512 * (length M / 512))%nat M) < 512)%nat.
  Proof.
    intro M. rewrite length_skipn.
    assert (Hdm := Nat.div_mod (length M) 512 ltac:(lia)).
    assert (Hmod := Nat.mod_upper_bound (length M) 512 ltac:(lia)). lia.
  Qed.

  Lemma firstn_add : ∀ {A : Type} (a b : nat) (l : list A),
    firstn (a + b)%nat l = firstn a l ++ firstn b (skipn a l).
  Proof.
    induction a as [| a' IH]; intros b l; simpl.
    - reflexivity.
    - destruct l as [| x xs]; simpl.
      + destruct b; reflexivity.
      + f_equal. apply IH.
  Qed.

  (* написал агент *)
  Lemma find_collision_in_stage_2_correct : ∀ k h₁ h₂ N Σ₁ Σ₂ M₁ M₂,
    (512 * k <= length M₁)%nat →
    (512 * k <= length M₂)%nat →
    fst (fst (fst (stage_2 k h₁ N Σ₁ M₁))) = fst (fst (fst (stage_2 k h₂ N Σ₂ M₂))) →
    (h₁ ≠ h₂ ∨ firstn (512 * k)%nat M₁ ≠ firstn (512 * k)%nat M₂) →
    let '(N', s₁, s₂) := find_collision_in_stage_2 k h₁ h₂ N M₁ M₂ in
    collision (g N') s₁ s₂.
  Proof.
    induction k as [| k' IH]; intros h₁ h₂ N Σ₁ Σ₂ M₁ M₂ Hlen1 Hlen2 Hfin Hdiff.
    - (* k = 0: противоречие, т.к. h₁ = h₂ и префиксы длины 0 равны *)
      cbn [stage_2 fst] in Hfin.
      rewrite Nat.mul_0_r in Hdiff.
      cbn [firstn] in Hdiff.
      destruct Hdiff as [Hh | Hm]; contradiction.
    - (* k = S k' *)
      cbn [stage_2] in Hfin.
      cbn [find_collision_in_stage_2].
      set (m₁ := toV (firstn 512%nat M₁)) in *.
      set (m₂ := toV (firstn 512%nat M₂)) in *.
      set (h₁' := g N (h₁, m₁)) in *.
      set (h₂' := g N (h₂, m₂)) in *.
      destruct (pair_eqb (h₁, m₁) (h₂, m₂)) eqn:Epair.
      + (* Входы (h₁, m₁) и (h₂, m₂) совпали — различие должно быть в следующих блоках *)
        cbn [negb andb].
        apply pair_eqb_true in Epair as [Hh Hm].
        apply (IH h₁' h₂' (add N (of_nat 512%nat))
                  (add Σ₁ m₁) (add Σ₂ m₂)
                  (skipn 512%nat M₁) (skipn 512%nat M₂)).
        * rewrite length_skipn. lia.
        * rewrite length_skipn. lia.
        * exact Hfin.
        * right.
          intro Htail.
          destruct Hdiff as [Hne_h | Hne_pref].
          -- apply Hne_h. exact Hh.
          -- apply Hne_pref.
             replace (512 * S k')%nat with (512 + 512 * k')%nat by lia.
             rewrite !firstn_add.
             f_equal.
             ++ apply toV_inj.
                ** rewrite length_firstn. lia.
                ** rewrite length_firstn. lia.
                ** exact Hm.
             ++ exact Htail.
      + (* Входы (h₁, m₁) и (h₂, m₂) различны *)
        cbn [negb andb].
        destruct (V512_eqb h₁' h₂') eqn:Eh'.
        * (* Выходы совпали — коллизия найдена на текущем шаге *)
          split.
          -- apply pair_eqb_false. exact Epair.
          -- apply V512_eqb_true. exact Eh'.
        * (* Выходы тоже различны — передаём h₁' ≠ h₂' на следующий шаг *)
          apply (IH h₁' h₂' (add N (of_nat 512%nat))
                    (add Σ₁ m₁) (add Σ₂ m₂)
                    (skipn 512%nat M₁) (skipn 512%nat M₂)).
          -- rewrite length_skipn. lia.
          -- rewrite length_skipn. lia.
          -- exact Hfin.
          -- left.
             intro Heq.
             apply V512_eqb_true in Heq.
             rewrite Eh' in Heq.
             discriminate.
  Qed.


End H512_lemmas.

Import H512_lemmas.

(* Идем от конца stage'ей  в начало *)
Theorem H512_collision_res : ∀ M₁ M₂ : list bool,
  Z.of_nat (length M₁) < modulus →
  Z.of_nat (length M₂) < modulus →
  collision H512 M₁ M₂ →
  let '(N, s₁, s₂) := find_collision M₁ M₂ in
  collision (g N) s₁ s₂.
Proof.
  intros M₁ M₂ Hlmod1 Hlmod2 [Hne Hhash].
  unfold H512, stage_1 in Hhash.
  unfold find_collision, stage_1.
  cbv beta zeta iota in Hhash |- *.
  
  destruct (stage_2_eq (length M₁ / 512)%nat IV512 0%nat zero M₁) as [h₁ [Σ₁ Hs1]].
  destruct (stage_2_eq (length M₂ / 512)%nat IV512 0%nat zero M₂) as [h₂ [Σ₂ Hs2]].
  cbn [Nat.add] in Hs1, Hs2.
  change (of_nat 0%nat) with zero in Hs1, Hs2.
  rewrite Hs1, Hs2 in Hhash |- *.

  unfold stage_3 in Hhash.
  unfold stage_3_calls.
  cbv zeta iota in Hhash |- *.
  rewrite !total_len_V512 in Hhash |- *.

  (* короткие имена для читаемых целей *) (* https://share.gemini.google/ghe64SRVug0l *)
  set (M₁' := skipn (512 * (length M₁ / 512))%nat M₁) in *.
  set (M₂' := skipn (512 * (length M₂ / 512))%nat M₂) in *.
  set (m₁ := toV (padding M₁')) in *.
  set (m₂ := toV (padding M₂')) in *.
  set (h₁' := g (of_nat (512 * (length M₁ / 512))%nat) (h₁, m₁)) in *.
  set (h₂' := g (of_nat (512 * (length M₂ / 512))%nat) (h₂, m₂)) in *.
  set (h₁'' := g zero (h₁', of_nat (length M₁))) in *.
  set (h₂'' := g zero (h₂', of_nat (length M₂))) in *.

  (* Проверяем 3-ий вызов stage_3*)
  destruct (pair_eqb _ _) eqn:E3.
  - (* true: входы 3-го вызова совпали, идем дальше *)
    cbn [negb].
    apply pair_eqb_true in E3 as [Hh'' HΣ']. (* https://share.gemini.google/lFBKVPpVft8E *)

    (* Проверяем 2-й вызов stage_3 *)
    destruct (pair_eqb (h₁', of_nat (length M₁)) (h₂', of_nat (length M₂))) eqn:E2.
    + cbn [negb].
      apply pair_eqb_true in E2 as [Hh' HN'].
      assert (Hlen_eq : length M₁ = length M₂).
      { apply of_nat_inj; assumption. }

      (* Проверяем 1-й вызов stage_3 *)  
      destruct (pair_eqb (h₁, m₁) (h₂, m₂)) eqn:E1.
      ++ cbn [negb].
        apply pair_eqb_true in E1 as [Hh Hm].

        (* Все 3 вызова совпали => хвосты равны, ищем в stage_2 *)
        assert (HM_eq : M₁' = M₂').
        {
          apply padding_inj, toV_inj.
          - apply padding_length, m_length_lt.
          - apply padding_length, m_length_lt.
          - exact Hm.
        }
        (* Далее дописал агент *)
        apply (find_collision_in_stage_2_correct (length M₁ / 512)%nat IV512 IV512 zero zero zero M₁ M₂).
        -- assert (H := Nat.div_mod (length M₁) 512 ltac:(lia)). lia.
        -- rewrite Hlen_eq. assert (H := Nat.div_mod (length M₂) 512 ltac:(lia)). lia.
        -- rewrite Hs1, Hlen_eq, Hs2. cbn [fst]. exact Hh.
        -- right. intro Hpref. apply Hne.
           rewrite <- (firstn_skipn (512 * (length M₁ / 512))%nat M₁).
           rewrite <- (firstn_skipn (512 * (length M₂ / 512))%nat M₂).
           unfold M₁', M₂' in HM_eq.
           rewrite HM_eq, <- Hlen_eq, Hpref. reflexivity.
      ++ (* 1-й вызов stage_3 дал разные входы при одинаковых выходах h₁' = h₂' *)
        cbn [negb]. split.
        -- apply pair_eqb_false. exact E1.
        -- unfold h₁', h₂' in Hh'. rewrite <- Hlen_eq in Hh'. exact Hh'.
    + (* 2-й вызов stage_3 дал разные входы при одинаковых выходах h₁'' = h₂'' *)
      cbn [negb]. split.
      * apply pair_eqb_false. exact E2.
      * exact Hh''.
  - (* 3-й вызов stage_3 дал разные входы при одинаковом итоговом хэше *)
    cbn [negb]. split.
    + apply pair_eqb_false. exact E3.
    + exact Hhash.
Qed.
      

