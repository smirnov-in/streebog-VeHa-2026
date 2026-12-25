Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith Logic.Eqdep_dec ZArith.ZArith_dec.

Import ListNotations.
Open Scope Z_scope.

(** Вспомогательные факты про V512 и битовые списки. *)

Lemma comparison_eq_dec : ∀ x y : comparison, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Lemma Zlt_pi : ∀ x y : Z, ∀ p q : x < y, p = q.
Proof.
  intros x y p q.
  change (Z.compare x y = Lt) in p, q.
  apply (UIP_dec comparison_eq_dec).
Qed.

Lemma V512_pred_pi : ∀ z : Z, ∀ p q : -1 < z < modulus, p = q.
Proof.
  intros z [p1 p2] [q1 q2].
  rewrite (Zlt_pi _ _ p1 q1), (Zlt_pi _ _ p2 q2).
  reflexivity.
Qed.

Lemma unsigned_inj : ∀ x y : V512, unsigned x = unsigned y → x = y.
Proof.
  intros [a Ha] [b Hb] Heq. simpl in Heq. subst b.
  f_equal. apply V512_pred_pi.
Qed.

Lemma V512_eq_dec : ∀ x y : V512, {x = y} + {x <> y}.
Proof.
  intros x y.
  destruct (Z.eq_dec (unsigned x) (unsigned y)) as [H|H].
  - left. apply unsigned_inj. exact H.
  - right. intro Heq. apply H. now rewrite Heq.
Defined.

Lemma pair_eq_dec : ∀ x y : V512 * V512, {x = y} + {x <> y}.
Proof.
  intros [a b] [c d].
  destruct (V512_eq_dec a c) as [->|Hac].
  - destruct (V512_eq_dec b d) as [->|Hbd].
    + left. reflexivity.
    + right. intro H. inversion H. contradiction.
  - right. intro H. inversion H. contradiction.
Defined.

(** ** Задание 1. Хеширование
    В toZ голова списка задаёт младший бит. Поэтому очередной блок
    берём с начала списка, а маркер дополнения ставим после остатка. *)

Definition pad (M : list bool) : list bool :=
  M ++ true :: repeat false (511 - length M).

Lemma pad_length : ∀ M, (length M < 512)%nat → length (pad M) = 512%nat.
Proof.
  intros M HM. unfold pad.
  rewrite length_app, length_cons, repeat_length.
  lia.
Qed.

Fixpoint consume (fuel : nat) (h N EPS : V512) (M : list bool)
  : V512 * V512 * V512 * list bool :=
  match fuel, Nat.leb 512 (length M) with
  | S fuel', true =>
      let m := toV (firstn 512 M) in
      consume fuel' (g N (h, m)) (N ⊞ of_nat 512) (EPS ⊞ m) (skipn 512 M)
  | _, _ => (h, N, EPS, M)
  end.

Definition H512 (M : list bool) : V512 :=
  let '(h, N, EPS, R) := consume (length M) zero zero zero M in
  let m := toV (pad R) in
  let h := g N (h, m) in
  let N := N ⊞ of_nat (length R) in
  let EPS := EPS ⊞ m in
  let h := g zero (h, N) in
  g zero (h, EPS).

(** ** Задание 2а *)

(** Поиск прообраза на отрезке [cur, last]. *)

Fixpoint find_pre_fuel (fuel : nat) (f : Z → Z) (target cur last : Z) : option Z :=
  match fuel with
  | O => None
  | S fuel' =>
      match Z_le_dec cur last with
      | left _ =>
          match Z.eq_dec (f cur) target with
          | left _ => Some cur
          | right _ => find_pre_fuel fuel' f target (cur + 1) last
          end
      | right _ => None
      end
  end.

Definition find_pre (f : Z → Z) (target cur last : Z) : option Z :=
  find_pre_fuel (Z.to_nat (last - cur + 1)) f target cur last.

Lemma find_pre_fuel_some : ∀ fuel f target cur last i,
  find_pre_fuel fuel f target cur last = Some i →
  cur <= i <= last ∧ f i = target.
Proof.
  induction fuel as [| fuel IH]; intros f target cur last i H; simpl in H.
  - discriminate.
  - destruct (Z_le_dec cur last) as [Hle|Hgt].
    + destruct (Z.eq_dec (f cur) target) as [Heq|Hne].
      * inversion H; subst. split; [lia|congruence].
      * apply IH in H. lia.
    + discriminate.
Qed.

Lemma find_pre_some : ∀ f target cur last i,
  find_pre f target cur last = Some i →
  cur <= i <= last ∧ f i = target.
Proof.
  intros. eapply find_pre_fuel_some. exact H.
Qed.

Lemma find_pre_fuel_none : ∀ fuel f target cur last,
  (Z.to_nat (last - cur + 1) <= fuel)%nat →
  find_pre_fuel fuel f target cur last = None →
  ∀ i, cur <= i <= last → f i <> target.
Proof.
  induction fuel as [| fuel IH]; intros f target cur last Hfuel Hnone i Hi.
  - simpl in Hnone. lia.
  - simpl in Hnone.
    destruct (Z_le_dec cur last) as [Hle|Hgt].
    + destruct (Z.eq_dec (f cur) target) as [Heq|Hne].
      * discriminate.
      * destruct (Z.eq_dec i cur) as [->|Hneq].
        -- congruence.
        -- apply (IH f target (cur + 1) last); [lia|exact Hnone|lia].
    + lia.
Qed.

Lemma find_pre_none : ∀ f target cur last,
  find_pre f target cur last = None →
  ∀ i, cur <= i <= last → f i <> target.
Proof.
  intros f target cur last Hnone i Hi.
  eapply find_pre_fuel_none; [|exact Hnone|exact Hi].
  lia.
Qed.

(** Принцип Дирихле для целочисленных интервалов.
    Если последнее значение уникально, удаляем его из диапазона
    и сдвигаем все большие значения на единицу вниз. *)
Lemma pigeon_Z : ∀ n (f : Z → Z),
  0 <= n →
  (∀ i, 0 <= i <= n → 0 <= f i < n) →
  ∃ i j, 0 <= i <= n ∧ 0 <= j <= n ∧ i <> j ∧ f i = f j.
Proof.
  cut (∀ n, 0 <= n → ∀ f,
    (∀ i, 0 <= i <= n → 0 <= f i < n) →
    ∃ i j, 0 <= i <= n ∧ 0 <= j <= n ∧ i <> j ∧ f i = f j).
  { intros H n f Hn Hf. exact (H n Hn f Hf). }
  apply (natlike_ind (fun n => ∀ f,
    (∀ i, 0 <= i <= n → 0 <= f i < n) →
    ∃ i j, 0 <= i <= n ∧ 0 <= j <= n ∧ i <> j ∧ f i = f j)).
  - intros f Hf.
    specialize (Hf 0 ltac:(lia)). lia.
  - intros n Hn IH.
    change (Z.succ n) with (n + 1).
    intros f Hf.
    destruct (find_pre f (f (n + 1)) 0 n) as [i|] eqn:Hfind.
    + apply find_pre_some in Hfind.
      destruct Hfind as [Hi Hfnd].
      exists i, (n + 1).
      split; [lia|].
      split; [lia|].
      split; [lia|exact Hfnd].
    + set (k := f (n + 1)).
      assert (Hk : 0 <= k <= n).
      { unfold k. specialize (Hf (n + 1) ltac:(lia)). lia. }
      set (f' := fun i => if Z_lt_dec (f i) k then f i else f i - 1).
      assert (Hf' : ∀ i, 0 <= i <= n → 0 <= f' i < n).
      { intros i Hi.
        unfold f'.
        specialize (Hf i ltac:(lia)).
        assert (Hne : f i <> k).
        { apply (find_pre_none f k 0 n); [exact Hfind|lia]. }
        destruct (Z_lt_dec (f i) k); lia. }
      destruct (IH f' Hf') as [i [j [Hi [Hj [Hneq Heq]]]]].
      exists i, j. repeat split; try lia.
      unfold f' in Heq.
      assert (Hnei : f i <> k) by (apply (find_pre_none f k 0 n); [exact Hfind|lia]).
      assert (Hnej : f j <> k) by (apply (find_pre_none f k 0 n); [exact Hfind|lia]).
      destruct (Z_lt_dec (f i) k) as [Hi'|Hi'];
      destruct (Z_lt_dec (f j) k) as [Hj'|Hj']; lia.
Qed.

Definition enum_g (i : Z) : V512 :=
  if Z_lt_dec i modulus then g zero (zero, repr i)
  else g (repr 1) (zero, zero).

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  destruct (pigeon_Z modulus (fun i => unsigned (enum_g i))) as [i [j Hij]].
  - apply Z.lt_le_incl, modulus_pos.
  - intros k Hk. pose proof (unsigned_range (enum_g k)). lia.
  - destruct Hij as [Hi [Hj [Hneq Heq]]].
    unfold enum_g in Heq.
    destruct (Z_lt_dec i modulus) as [Hi'|Hi'];
    destruct (Z_lt_dec j modulus) as [Hj'|Hj'].
    + exists zero, zero, (zero, repr i), (zero, repr j).
      split.
      * intros H. inversion H.
        apply Hneq.
        assert (HiEq : repr i = repr j) by congruence.
        apply (f_equal unsigned) in HiEq.
        rewrite unsigned_repr in HiEq by lia.
        rewrite unsigned_repr in HiEq by lia.
        exact HiEq.
      * apply unsigned_inj in Heq. exact Heq.
    + exists zero, (repr 1), (zero, repr i), (zero, zero).
      split.
      * intros H. inversion H.
      * apply unsigned_inj in Heq. exact Heq.
    + exists (repr 1), zero, (zero, zero), (zero, repr j).
      split.
      * intros H. inversion H.
      * apply unsigned_inj in Heq. exact Heq.
    + lia.
Qed.

#[local] Opaque g.

(** ** Задание 2б. Редукция
    toV_inj_512 обосновывает сравнение полных блоков.
    body_length и initial_spec связывают счётчик с длиной сообщения.
    Условие на длину в задании 3 исключает переполнение счётчика. *)

Lemma toZ_inj : ∀ xs ys, length xs = length ys → toZ xs = toZ ys → xs = ys.
Proof.
  induction xs as [| b xs IH]; intros ys Hlen Hto.
  - destruct ys; [reflexivity|discriminate].
  - destruct ys as [| b' ys]; [discriminate|].
    simpl in Hlen. injection Hlen as Hlen.
    assert (Hb : b = b').
    { destruct b, b'; try reflexivity.
      - exfalso.
        change (toZ (true :: xs)) with (1 + 2 * toZ xs) in Hto.
        change (toZ (false :: ys)) with (0 + 2 * toZ ys) in Hto.
        apply (f_equal (fun z => z mod 2)) in Hto.
        replace (2 * toZ xs) with (toZ xs * 2) in Hto by lia.
        replace (2 * toZ ys) with (toZ ys * 2) in Hto by lia.
        rewrite Z.mod_add in Hto by lia.
        rewrite Z.mod_add in Hto by lia.
        discriminate.
      - exfalso.
        change (toZ (false :: xs)) with (0 + 2 * toZ xs) in Hto.
        change (toZ (true :: ys)) with (1 + 2 * toZ ys) in Hto.
        apply (f_equal (fun z => z mod 2)) in Hto.
        replace (2 * toZ xs) with (toZ xs * 2) in Hto by lia.
        replace (2 * toZ ys) with (toZ ys * 2) in Hto by lia.
        rewrite Z.mod_add in Hto by lia.
        rewrite Z.mod_add in Hto by lia.
        discriminate. }
    subst b'. apply f_equal. apply IH; [exact Hlen|].
    change (toZ (b :: xs)) with (Z.b2z b + 2 * toZ xs) in Hto.
    change (toZ (b :: ys)) with (Z.b2z b + 2 * toZ ys) in Hto.
    lia.
Qed.

Lemma two_power_512 : two_power_nat 512 = modulus.
Proof.
  rewrite two_power_nat_equiv. unfold modulus. reflexivity.
Qed.

Lemma toZ_lt_modulus_512 : ∀ bs,
  length bs = 512%nat → toZ bs < modulus.
Proof.
  intros bs Hlen.
  rewrite <- two_power_512.
  apply toZ_bound. lia.
Qed.

Lemma toV_inj_512 : ∀ xs ys,
  length xs = 512%nat → length ys = 512%nat → toV xs = toV ys → xs = ys.
Proof.
  intros xs ys Hx Hy Heq.
  apply toZ_inj; [lia|].
  apply (f_equal unsigned) in Heq.
  unfold toV in Heq.
  rewrite unsigned_repr in Heq.
  2: { split; [apply toZ_nonneg|]. apply toZ_lt_modulus_512. exact Hx. }
  rewrite unsigned_repr in Heq.
  2: { split; [apply toZ_nonneg|]. apply toZ_lt_modulus_512. exact Hy. }
  exact Heq.
Qed.

Lemma of_nat_unsigned : ∀ n,
  Z.of_nat n < modulus → unsigned (of_nat n) = Z.of_nat n.
Proof.
  intros n Hn. unfold of_nat. apply unsigned_repr. lia.
Qed.

Lemma of_nat_inj : ∀ n m,
  Z.of_nat n < modulus → Z.of_nat m < modulus →
  of_nat n = of_nat m → n = m.
Proof.
  intros n m Hn Hm Heq.
  apply (f_equal unsigned) in Heq.
  rewrite of_nat_unsigned in Heq by lia.
  rewrite of_nat_unsigned in Heq by lia.
  lia.
Qed.

Lemma add_of_nat : ∀ n m,
  Z.of_nat (n + m) < modulus →
  of_nat n ⊞ of_nat m = of_nat (n + m).
Proof.
  intros n m Hnm.
  rewrite Nat2Z.inj_add in Hnm.
  assert (Hn : Z.of_nat n < modulus) by lia.
  assert (Hm : Z.of_nat m < modulus) by lia.
  apply unsigned_inj.
  unfold add.
  rewrite unsigned_repr.
  - rewrite of_nat_unsigned by lia.
    rewrite of_nat_unsigned by lia.
    rewrite of_nat_unsigned.
    + rewrite Nat2Z.inj_add. reflexivity.
    + rewrite Nat2Z.inj_add. lia.
  - rewrite of_nat_unsigned by lia.
    rewrite of_nat_unsigned by lia.
    rewrite <- Nat2Z.inj_add. lia.
Qed.

(** Состояние после блока с дополнением, до двух вызовов с N = 0. *)
Definition body (fuel : nat) (h N E : V512) (M : list bool) :=
  let '(a,b,c,r) := consume fuel h N E M in
  let m := toV (pad r) in
  (g b (a,m), b ⊞ of_nat (length r), c ⊞ m).

Lemma body_length : ∀ fuel h E M n,
  Z.of_nat (n + length M) < modulus →
  snd (fst (body fuel h (of_nat n) E M)) = of_nat (n + length M).
Proof.
  induction fuel as [|f IH]; intros h E M n H; unfold body;
    cbn [consume].
  - now apply add_of_nat.
  - destruct (Nat.leb 512 (length M)) eqn:B.
    + apply Nat.leb_le in B.
      rewrite add_of_nat by lia.
      replace (n + length M)%nat with (n + 512 + length (skipn 512 M))%nat
        by (rewrite length_skipn; lia).
      apply IH. rewrite length_skipn. lia.
    + now apply add_of_nat.
Qed.

Definition initial (M : list bool) := body (length M) zero zero zero M.

Lemma initial_spec : ∀ M a b e,
  Z.of_nat (length M) < modulus →
  initial M = (a,b,e) →
  b = of_nat (length M) ∧ H512 M = g zero (g zero (a,b),e).
Proof.
  intros M a b e H T. split.
  - pose proof (body_length (length M) zero zero M 0 H) as L.
    change (snd (fst (initial M)) = of_nat (length M)) in L.
    now rewrite T in L.
  - unfold initial, body in T. unfold H512.
    destruct (consume (length M) zero zero zero M) as [[[x y] z] r].
    injection T as A B C. now subst a b e.
Qed.

(** При равной длине счётчики на соответствующих шагах совпадают.
    Продолжаем, пока разные входы не дадут одно состояние. *)
Definition witness := (V512 * (V512 * V512) * (V512 * V512))%type.
Definition valid (w : witness) :=
  let '(n,x,y) := w in collision (g n) x y.

Fixpoint walk (fuel : nat) (N h k : V512) (M L : list bool) : witness :=
  match fuel, Nat.leb 512 (length M) with
  | S f, true =>
      let x := (h, toV (firstn 512 M)) in
      let y := (k, toV (firstn 512 L)) in
      let next := fun _ : unit =>
        walk f (N ⊞ of_nat 512) (g N x) (g N y) (skipn 512 M) (skipn 512 L) in
      if pair_eq_dec x y then next tt
      else if V512_eq_dec (g N x) (g N y) then (N,x,y) else next tt
  | _, _ => (N,(h,toV (pad M)),(k,toV (pad L)))
  end.

Lemma pad_equal_length : ∀ M L, length M = length L →
  (length M < 512)%nat → toV (pad M) = toV (pad L) → M = L.
Proof.
  intros M L H B T.
  apply toV_inj_512 in T; [|apply pad_length; lia|apply pad_length; lia].
  unfold pad in T. rewrite H in T. now apply app_inv_tail in T.
Qed.

Lemma walk_correct : ∀ fuel N h k E F M L,
  length M = length L → (length M <= fuel)%nat →
  fst (fst (body fuel h N E M)) = fst (fst (body fuel k N F L)) →
  h = k ∧ M = L ∨ valid (walk fuel N h k M L).
Proof.
  induction fuel as [|f IH]; intros N h k E F M L Len Bound Out.
  - unfold body in Out. cbn [consume fst] in Out.
    destruct (pair_eq_dec (h,toV (pad M)) (k,toV (pad L))) as [Eq|Ne].
    + left. split; [exact (f_equal fst Eq)|].
      apply pad_equal_length; [assumption|lia|exact (f_equal snd Eq)].
    + right. exact (conj Ne Out).
  - unfold body in Out. cbn [consume] in Out.
    cbn [walk]. rewrite <- Len in Out.
    destruct (Nat.leb 512 (length M)) eqn:B.
    + apply Nat.leb_le in B.
      set (x := (h,toV (firstn 512 M))) in *.
      set (y := (k,toV (firstn 512 L))) in *.
      pose proof (IH (N ⊞ of_nat 512) (g N x) (g N y)
        (E ⊞ snd x) (F ⊞ snd y) (skipn 512 M) (skipn 512 L)
        ltac:(rewrite !length_skipn; lia) ltac:(rewrite length_skipn; lia) Out) as Rec.
      destruct (pair_eq_dec x y) as [Eq|Ne].
      * destruct Rec as [[_ Tail]|Ok]; [left|now right].
        assert (Blocks : toV (firstn 512 M) = toV (firstn 512 L))
          by exact (f_equal snd Eq).
        apply toV_inj_512 in Blocks; [|apply firstn_length_le; lia|apply firstn_length_le; lia].
        split; [exact (f_equal fst Eq)|].
        rewrite <- (firstn_skipn 512 M), <- (firstn_skipn 512 L).
        now rewrite Blocks, Tail.
      * destruct (V512_eq_dec (g N x) (g N y)) as [Same|Diff].
        -- right. exact (conj Ne Same).
        -- destruct Rec as [[Same _]|Ok]; [contradiction|now right].
    + apply Nat.leb_gt in B.
      destruct (pair_eq_dec (h,toV (pad M)) (k,toV (pad L))) as [Eq|Ne].
      * left. split; [exact (f_equal fst Eq)|].
        apply pad_equal_length; [assumption|lia|exact (f_equal snd Eq)].
      * right. exact (conj Ne Out).
Qed.

Definition find_collision (M₁ M₂ : list bool) :
  V512 * (V512 * V512) * (V512 * V512) :=
  let '(a,b,e) := initial M₁ in
  let '(c,d,f) := initial M₂ in
  let x := (g zero (a,b),e) in
  let y := (g zero (c,d),f) in
  if pair_eq_dec x y then
    if pair_eq_dec (a,b) (c,d) then walk (length M₁) zero zero zero M₁ M₂
    else (zero,(a,b),(c,d))
  else (zero,x,y).

(** ** Задание 3. Корректность редукции
    Сначала проверяем два завершающих вызова. Если их входы совпали,
    из равенства счётчиков получаем равенство длин и применяем walk_correct. *)
Theorem H512_collision_res : ∀ M₁ M₂ : list bool,
  Z.of_nat (length M₁) < modulus →
  Z.of_nat (length M₂) < modulus →
  collision H512 M₁ M₂ →
  let '(N, s₁, s₂) := find_collision M₁ M₂ in
  collision (g N) s₁ s₂.
Proof.
  intros M L HM HL [Ne Out].
  change (valid (find_collision M L)).
  unfold find_collision.
  destruct (initial M) as [[a b] e] eqn:T.
  destruct (initial L) as [[c d] f] eqn:U.
  destruct (initial_spec _ _ _ _ HM T) as [B X].
  destruct (initial_spec _ _ _ _ HL U) as [D Y].
  rewrite X,Y in Out.
  destruct (pair_eq_dec (g zero (a,b),e) (g zero (c,d),f)) as [Eq|Diff].
  - assert (G : g zero (a,b) = g zero (c,d)) by exact (f_equal fst Eq).
    destruct (pair_eq_dec (a,b) (c,d)) as [Same|Diff].
    + injection Same as A C.
      assert (Len : length M = length L) by (apply of_nat_inj; congruence).
      assert (Body : fst (fst (initial M)) = fst (fst (initial L)))
        by (rewrite T,U; exact A).
      unfold initial in Body. rewrite <- Len in Body.
      destruct (walk_correct _ _ _ _ _ _ _ _ Len (Nat.le_refl _) Body)
        as [[_ Equal]|Ok]; [contradiction|exact Ok].
    + exact (conj Diff G).
  - exact (conj Diff Out).
Qed.
