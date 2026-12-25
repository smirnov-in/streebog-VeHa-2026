Require Export Streebog.
From Stdlib Require Import Bool Eqdep_dec Lia List Utf8 ZArith.

Import ListNotations.
Open Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

(** Этап 2. `k` — число оставшихся полных блоков. В `toZ` младшие биты
    идут первыми, поэтому при `M = M' || m` блок `m` стоит в начале списка. *)
Fixpoint stage2 (k : nat) (N h Σ : V512) (M : list bool) :
    V512 * V512 * V512 * list bool :=
  match k with
  | O   => (N, h, Σ, M)
  | S k =>
    let m := toV (firstn 512 M) in
    let h := g N (h, m) in
    let N := N ⊞ of_nat 512 in
    let Σ := Σ ⊞ m in
    stage2 k N h Σ (skipn 512 M)
  end.

(** Шаги 3.1, 3.2 и 3.4. Старшие нули подразумеваются в `toV`. *)
Definition last_block (s : V512 * V512 * V512 * list bool) : V512 * V512 :=
  let '(N, h, Σ, M) := s in
  let m := toV (M ++ [true]) in
  (g N (h, m), Σ ⊞ m).

(** На шаге 3.3 значение `N` — длина исходного сообщения по модулю 2^512. *)
Definition state (M : list bool) : V512 * V512 * V512 :=
  let s := last_block (stage2 (length M / 512)%nat zero zero zero M) in
  (fst s, of_nat (length M), snd s).

(** Шаги 3.5–3.6. *)
Definition H512 (M : list bool) : V512 :=
  let '(h, N, Σ) := state M in
  let h := g zero (h, N) in
  g zero (h, Σ).

(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

Lemma feed_forward : ∀ a b : V512, a ⊕ (a ⊕ b) ⊕ b = zero.
Proof.
  intros.
  unfold xor at 1.
  rewrite !unsigned_xor, <- Z.lxor_assoc, Z.lxor_nilpotent.
  now rewrite Z.lxor_0_l, Z.lxor_nilpotent.
Qed.

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  (* Если `N = h`, ключ шифра постоянен. Выбираем `h` так, чтобы
     результат сжатия равнялся нулю для любого блока `m`. *)
  set (h := λ m : V512, E (LPS zero) m ⊕ m).
  assert (H : ∀ m : V512, h m ⊕ h m = zero)
    by (intro; unfold xor; now rewrite Z.lxor_nilpotent).
  assert (∀ m : V512, g (h m) (h m, m) = zero)
    by (intro m; unfold g; rewrite (H m); exact (feed_forward _ _)).
  exists (h zero), (h (repr 1)), (h zero, zero), (h (repr 1), repr 1).
  split.
  - now clearbody h.
  - congruence.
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
  destruct (Z.eq_dec (unsigned x) (unsigned y)) as [Heq|].
  2: now right; congruence.
  left; apply eq_sig_hprop, Heq.
  intros ? [] [].
  f_equal; apply UIP_dec; decide equality.
Defined.

Definition pair_eq_dec (x y : V512 * V512) : {x = y} + {x ≠ y}.
Proof.
  decide equality; apply word_eq_dec.
Defined.

Definition collision_dec (n : V512) (s t : V512 * V512) :
    {collision (g n) s t} + {¬ collision (g n) s t}.
Proof.
  unfold collision.
  destruct (pair_eq_dec s t), (word_eq_dec (g n s) (g n t)); tauto.
Defined.

(** При равной длине сообщений счётчики совпадают на каждом шаге.
    Проходим обе цепочки до первого сжатия, которое переводит разные
    входы в одно состояние. *)
Fixpoint find_chain (k : nat) (N h₁ h₂ : V512) (M₁ M₂ : list bool) :
    V512 * (V512 * V512) * (V512 * V512) :=
  match k with
  | O   => (N, (h₁, toV (M₁ ++ [true])), (h₂, toV (M₂ ++ [true])))
  | S k =>
    let s := (h₁, toV (firstn 512 M₁)) in
    let t := (h₂, toV (firstn 512 M₂)) in
    if collision_dec N s t
      then (N, s, t)
      else find_chain k (N ⊞ of_nat 512) (g N s) (g N t)
             (skipn 512 M₁) (skipn 512 M₂)
  end.

(** Сначала сравниваем входы двух завершающих сжатий, начиная с последнего.
    Если обе пары совпали, то совпали длины по модулю `modulus` и состояния
    после обработки блоков. При ограничениях теоремы равны и сами длины. *)
Definition find_collision (M₁ M₂ : list bool) :
    V512 * (V512 * V512) * (V512 * V512) :=
  let '(h₁, N₁, Σ₁) := state M₁ in
  let '(h₂, N₂, Σ₂) := state M₂ in
  let l₁ := (h₁, N₁) in
  let l₂ := (h₂, N₂) in
  let s₁ := (g zero l₁, Σ₁) in
  let s₂ := (g zero l₂, Σ₂) in
  if pair_eq_dec s₁ s₂
    then
      if pair_eq_dec l₁ l₂
        then find_chain (length M₁ / 512)%nat zero zero zero M₁ M₂
        else (zero, l₁, l₂)
    else (zero, s₁, s₂).

(** **  Задание 3

     Докажите корректность фукции `find_collision`.
     Это даёт доказательство условной устойчивости к коллизиям функции `H512`:
     если `g` устойчива к коллизиям, то и `H512` тоже. *)

Lemma toZ_inj_same_length : ∀ a b : list bool,
  length a = length b → toZ a = toZ b → a = b.
Proof.
  induction a as [|x ? IH]; intros [|y] [=] Hval.
  1: easy.
  unfold toZ in Hval; fold toZ in Hval.
  destruct x, y; unfold Z.b2z in Hval.
  2,3: lia.
  all: f_equal; apply IH; lia.
Qed.

Lemma toV_inj_block : ∀ a b : list bool,
  length a = length b → (length a <= 512)%nat → toV a = toV b → a = b.
Proof.
  intros *?? [= Hval].
  rewrite !Z.mod_small in Hval.
  1: now apply toZ_inj_same_length.
  all: split.
  1,3: apply toZ_nonneg.
  all: apply (toZ_bound _ 512); lia.
Qed.

Lemma find_chain_correct :
  ∀ (k : nat) (N h₁ h₂ : V512) (M₁ M₂ : list bool) (Σ₁ Σ₂ : V512),
  length M₁ = length M₂ →
  (length M₁ < 512 * S k)%nat →
  (h₁, M₁) ≠ (h₂, M₂) →
  fst (last_block (stage2 k N h₁ Σ₁ M₁)) =
  fst (last_block (stage2 k N h₂ Σ₂ M₂)) →
  let '(n, s, t) := find_chain k N h₁ h₂ M₁ M₂ in
  collision (g n) s t.
Proof.
  induction k as [|? IH]; intros *?? Hdiff Heq.
  - split.
    2: exact Heq.
    intros [-> Hm%toV_inj_block]%pair_equal_spec.
    1: apply app_inv_tail in Hm; congruence.
    all: rewrite !length_app; simpl; lia.
  - unfold find_chain; fold find_chain.
    destruct collision_dec as [|Hnone].
    1: easy.
    eapply IH.
    4: exact Heq.
    1,2: rewrite !length_skipn; lia.
    intros [Hstate Htail]%pair_equal_spec.
    apply Hnone; split.
    2: exact Hstate.
    intros [-> Hm%toV_inj_block]%pair_equal_spec.
    2,3: rewrite !length_firstn; lia.
    now rewrite <- (firstn_skipn 512 _), Hm, Htail, firstn_skipn in Hdiff.
Qed.

Theorem H512_collision_res : ∀ M₁ M₂ : list bool,
  Z.of_nat (length M₁) < modulus →
  Z.of_nat (length M₂) < modulus →
  collision H512 M₁ M₂ →
  let '(N, s₁, s₂) := find_collision M₁ M₂ in
  collision (g N) s₁ s₂.
Proof.
  unfold H512, find_collision, state.
  intros *?? [H].
  destruct pair_eq_dec as [[? _]%pair_equal_spec|].
  2: now split.
  destruct pair_eq_dec as [[= Heq Hlen]|].
  2: now split.
  rewrite !Z.mod_small, Nat2Z.inj_iff in Hlen by lia.
  eapply find_chain_correct.
  - easy.
  - now apply Nat.mul_succ_div_gt.
  - congruence.
  - rewrite <- Hlen in Heq; exact Heq. 
Qed.
