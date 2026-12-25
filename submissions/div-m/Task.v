Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith.

Import ListNotations.
Open Scope Z_scope.

Compute (Nat.div 512 8).
(** **  Задание 1
    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

Fixpoint Step2 (h N Sum : V512) (M : list bool) (steps : nat) : (V512 * V512 * V512 * (list bool)) :=
  match steps with
  | O => (h, N, Sum, M)
  | S i =>
    let m := toV (firstn 512 M) in
    let h := g N (h, m) in
    let N := N ⊞ of_nat 512 in
    let Sum := Sum ⊞ m in
    Step2 h N Sum (skipn 512 M) i
  end.

Definition H512 (M : list bool) : V512 :=
  let '(h, N, Sum, M) :=
  Step2 zero zero zero M (Nat.div (length M) 512) in
  let m := toV (M ++ [true] ++ (repeat false (511 - length M))) in
  let h := g N (h, m) in
  let N := N ⊞ of_nat (length M) in
  let Sum := Sum ⊞ m in
  let h := g zero (h, N) in
  let h := g zero (h, Sum) in
  h.

(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  pose (f := E (L (P (SS zero)))).
  pose (h := fun m => f m ⊕ m).
  (* При N = h m аргумент LPS равен нулю для любого блока m. *)
  assert (Hxor : ∀ x : V512, x ⊕ x = zero).
  { intro x. unfold xor. rewrite Z.lxor_nilpotent. reflexivity. }
  assert (Hcancel : ∀ x m : V512, (x ⊕ (x ⊕ m)) ⊕ m = zero).
  { intros x m. unfold xor at 1.
    rewrite !unsigned_xor, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
    now rewrite Z.lxor_nilpotent. }
  assert (Hzero : ∀ m, g (h m) (h m, m) = zero).
  { intro m. unfold g. rewrite (Hxor (h m)). exact (Hcancel (f m) m). }
  exists (h zero), (h (repr 1)), (h zero, zero), (h (repr 1), repr 1).
  split.
  - intro Heq.
    pose proof (f_equal (fun p => unsigned (snd (snd p))) Heq) as H01.
    change (0 = 1) in H01. discriminate.
  - transitivity zero; [apply Hzero | symmetry; apply Hzero].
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

Local Definition word_eqb (x y : V512) : bool :=
  Z.eqb (unsigned x) (unsigned y).

Local Fixpoint Step2_parallel_find (h1 h2 N1 N2 Sum1 Sum2 : V512) (M1 M2 : list bool) (steps : nat) :
((V512 * (V512 * V512) * (V512 * V512)) +
 ((V512 * V512 * V512 * list bool) * (V512 * V512 * V512 * list bool)))%type :=
  match steps with
  | O => inr ((h1, N1, Sum1, M1), (h2, N2, Sum2, M2))
  | S i =>
    let m1 := toV (firstn 512 M1) in
    let m2 := toV (firstn 512 M2) in
    let h1' := g N1 (h1, m1) in
    let h2' := g N2 (h2, m2) in
    (* если нашли коллизию, возвращаемся из 2 этапа с парой для коллизии *)
    if (word_eqb h1' h2' && negb (word_eqb m1 m2 && word_eqb h1 h2) && word_eqb N1 N2)%bool then 
      inl (N1, (h1, m1), (h2, m2))
    else (* иначе продолжаем синхронный поиск *)
    let N1 := N1 ⊞ of_nat 512 in
    let N2 := N2 ⊞ of_nat 512 in
    let Sum1 := Sum1 ⊞ m1 in
    let Sum2 := Sum2 ⊞ m2 in
    Step2_parallel_find h1' h2' N1 N2 Sum1 Sum2 (skipn 512 M1) (skipn 512 M2) i
  end.

Definition find_collision (M1 M2 : list bool) :
  V512 * (V512 * V512) * (V512 * V512) :=
  (* так как последняя операция в хэш функции - применение функции сжатия g 0, то
  коллизия хэш функции означает g 0 h1 Sum1 = g 0 h2 Sum2, а значит существует коллизия функции g 0 
  для различных пар (h1 Sum1) и (h2 Sum2); если они различны, для нахождения такой пары достаточно 
  запустить хэш функцию без последнего шага
  1) если Sum1 != Sum2 (разные суммы числовых значений всех блоков), то пары автоматически различны
  2) Sum1 == Sum2 => h1 и h2 получаются той же функцией g 0 но вместо Sumi - Ni (Ni - длина Mi)
  3) N1 != N2 => нашли пару; N1 == N2 => M1 и M2 одинаковы по длине =>
  количество шагов на 2 этапе, а также N на каждом шаге 2 этапа для 1 и для 2 строк равны, а значит
  так как хэш функция получена последовательным применением функции g, то 
  на каждом шаге 2 этапа, если запустить синхронно для M1 и M2, получим
  h1_i = g N_i (h1_{i-1}, m1_i) и h2_i = g N_i (h2_{i-1}, m2_i); если на каком-то шаге получим
  h1_i = h2_i, то мы нашли коллизию, если же на каждом шаге h1_i != h2_i (в том числе на 3 этапе, кроме 
  последнего применения), то получим коллизию на 3 этапе, так как Sum1 == Sum2 и N1 == N2,
  а значит g 0 h1 Sum1 = g 0 h2 Sum2, причем h1 != h2.
  Это гарантирует, что если мы синхронно запустим хэш функцию для M1 и M2, то на каком-то шаге
  получим коллизию функции g с одинаковым N и различными парами (h1_i, m1_i) и (h2_i, m2_i).
  *)
  let steps1 := (Nat.div (length M1) 512) in
  let steps2 := (Nat.div (length M2) 512) in
  (* если количество шагов для 2 этапа разное, то длины строк заведомо разная *)
  if negb (Nat.eqb steps1 steps2) then
    let '(h1, N1, Sum1, M1) := Step2 zero zero zero M1 steps1 in
    let '(h2, N2, Sum2, M2) := Step2 zero zero zero M2 steps2 in
    let m1 := toV (M1 ++ [true] ++ (repeat false (511 - length M1))) in
    let m2 := toV (M2 ++ [true] ++ (repeat false (511 - length M2))) in
    let h1 := g N1 (h1, m1) in
    let h2 := g N2 (h2, m2) in
    let N1 := N1 ⊞ of_nat (length M1) in
    let N2 := N2 ⊞ of_nat (length M2) in
    let Sum1 := Sum1 ⊞ m1 in
    let Sum2 := Sum2 ⊞ m2 in
    let h1' := g zero (h1, N1) in
    let h2' := g zero (h2, N2) in
    if negb (word_eqb Sum1 Sum2 && word_eqb h1' h2')%bool then
      (zero, (h1', Sum1), (h2', Sum2))
    else (zero, (h1, N1), (h2, N2))
  else
    match Step2_parallel_find zero zero zero zero zero zero M1 M2 steps1 with
    | inl result => result
    | inr ((h1, N1, Sum1, M1), (h2, N2, Sum2, M2)) =>
      let m1 := toV (M1 ++ [true] ++ (repeat false (511 - length M1))) in
      let m2 := toV (M2 ++ [true] ++ (repeat false (511 - length M2))) in
      let next1 := g N1 (h1, m1) in
      let next2 := g N2 (h2, m2) in
      if (word_eqb next1 next2 && negb (word_eqb m1 m2 && word_eqb h1 h2) && word_eqb N1 N2)%bool then 
        (N1, (h1, m1), (h2, m2))
      else
        let N1 := N1 ⊞ of_nat (length M1) in
        let N2 := N2 ⊞ of_nat (length M2) in
        let Sum1 := Sum1 ⊞ m1 in
        let Sum2 := Sum2 ⊞ m2 in
        let h1' := g zero (next1, N1) in
        let h2' := g zero (next2, N2) in
        if negb (word_eqb Sum1 Sum2 && word_eqb h1' h2')%bool then
          (zero, (h1', Sum1), (h2', Sum2))
        else (zero, (next1, N1), (next2, N2))
    end.



(** **  Задание 3

     Докажите корректность фукции `find_collision`.
     Это даёт доказательство условной устойчивости к коллизиям функции `H512`:
     если `g` устойчива к коллизиям, то и `H512` тоже. *)

From Stdlib Require Import Logic.Eqdep_dec.

(* В V512 свидетельства границ состоят из равенств типа comparison. *)
Local Lemma word_eqb_eq x y : word_eqb x y = true ↔ x = y.
Proof.
  unfold word_eqb. rewrite Z.eqb_eq. split.
  - destruct x as [x [a b]], y as [y [c d]].
    cbn [unsigned proj1_sig]. intros ->.
    assert (a = c) by (apply UIP_dec; decide equality).
    assert (b = d) by (apply UIP_dec; decide equality).
    now subst.
  - now intros ->.
Qed.

(* Для списков одинаковой длины значение однозначно задаёт все биты. *)
Local Lemma toZ_injective xs ys :
  length xs = length ys → toZ xs = toZ ys → xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] Hlen Heq;
    try discriminate; [reflexivity|].
  injection Hlen as Hlen.
  change (Z.b2z x + 2 * toZ xs = Z.b2z y + 2 * toZ ys) in Heq.
  destruct x, y; cbn [Z.b2z] in Heq; try lia;
    f_equal; apply IH; lia.
Qed.

Local Lemma decode_bits xs :
  (length xs <= 512)%nat → unsigned (toV xs) = toZ xs.
Proof.
  intro H. apply unsigned_repr. split; [apply toZ_nonneg|].
  pose proof (toZ_bound xs 512 H) as Hb.
  rewrite two_power_nat_equiv in Hb. exact Hb.
Qed.

Local Lemma block_injective xs ys :
  length xs = length ys → (length xs <= 512)%nat →
  toV xs = toV ys → xs = ys.
Proof.
  intros Hl Hb He. apply toZ_injective; [assumption|].
  rewrite <- (decode_bits xs Hb), <- (decode_bits ys ltac:(lia)), He.
  reflexivity.
Qed.

Local Definition padded (r : list bool) :=
  toV (r ++ [true] ++ repeat false (511 - length r)).

Local Lemma padded_injective x y :
  length x = length y → (length x < 512)%nat →
  padded x = padded y → x = y.
Proof.
  intros Hl Hb He. unfold padded in He. rewrite Hl in He.
  apply block_injective in He.
  - now apply app_inv_tail in He.
  - now rewrite !length_app, Hl.
  - rewrite !length_app, repeat_length. cbn [length]. lia.
Qed.

(* Счётчик вместе с длиной остатка хранит полную длину сообщения. *)
Local Lemma advance N k :
  unsigned N + Z.of_nat k < modulus →
  unsigned (N ⊞ of_nat k) = unsigned N + Z.of_nat k.
Proof.
  intro H. pose proof (unsigned_range N).
  unfold add, of_nat. rewrite (unsigned_repr (Z.of_nat k)) by lia.
  apply unsigned_repr. lia.
Qed.

Local Lemma Step2_count k h N sum M :
  (512 * k <= length M)%nat →
  unsigned N + Z.of_nat (length M) < modulus →
  let '(h', N', sum', R) := Step2 h N sum M k in
  length M = (512 * k + length R)%nat ∧
  unsigned (N' ⊞ of_nat (length R)) = unsigned N + Z.of_nat (length M).
Proof.
  revert h N sum M. induction k as [|k IH]; intros h N sum M Hk Hbound.
  - cbn [Step2]. split; [reflexivity|now apply advance].
  - assert (Hlen : (length (skipn 512 M) + 512 = length M)%nat).
    { rewrite length_skipn. lia. }
    assert (Hinc : unsigned (N ⊞ of_nat 512) = unsigned N + Z.of_nat 512).
    { apply advance. lia. }
    pose (m := toV (firstn 512 M)).
    specialize (IH (g N (h,m)) (N ⊞ of_nat 512) (sum ⊞ m) (skipn 512 M)
      ltac:(lia) ltac:(lia)).
    cbn [Step2]. fold m.
    destruct (Step2 _ _ _ _ k) as [[[h' N'] sum'] R].
    destruct IH as [Hsize Hcount]. split; lia.
Qed.

Local Lemma Step2_length M h N sum R :
  Z.of_nat (length M) < modulus →
  Step2 zero zero zero M (length M / 512) = (h,N,sum,R) →
  (length R < 512)%nat ∧
  length M = (512 * (length M / 512) + length R)%nat ∧
  unsigned (N ⊞ of_nat (length R)) = Z.of_nat (length M).
Proof.
  intros Hb Hrun.
  pose proof (Nat.div_mod_eq (length M) 512) as Hdiv.
  pose proof (Nat.mod_upper_bound (length M) 512 ltac:(discriminate)) as Hmod.
  assert (Hz : unsigned zero = 0) by reflexivity.
  pose proof (Step2_count (length M / 512) zero zero zero M
    ltac:(lia) ltac:(lia)) as H.
  rewrite Hrun in H. destruct H as [Hl Hn]. repeat split; lia.
Qed.

Local Definition valid_result (r : V512 * (V512 * V512) * (V512 * V512)) :=
  let '(N,s1,s2) := r in collision (g N) s1 s2.

Local Definition hit N h1 m1 h2 m2 :=
  (word_eqb (g N (h1,m1)) (g N (h2,m2)) &&
   negb (word_eqb m1 m2 && word_eqb h1 h2) && word_eqb N N)%bool.

Local Lemma hit_spec N h1 m1 h2 m2 :
  hit N h1 m1 h2 m2 = true ↔ collision (g N) (h1,m1) (h2,m2).
Proof.
  unfold hit, collision.
  rewrite !andb_true_iff, negb_true_iff, <- not_true_iff_false,
    andb_true_iff, !word_eqb_eq.
  split.
  - intros [[He Hne] _]. split; [|exact He].
    intros Hpair. apply Hne. now inversion Hpair.
  - intros [Hne He]. repeat split; try assumption.
    intros [-> ->]. now apply Hne.
Qed.

(* Если проверка пропустила шаг, равные выходы означают равные входы. *)
Local Lemma missed_hit N h1 m1 h2 m2 :
  hit N h1 m1 h2 m2 = false →
  g N (h1,m1) = g N (h2,m2) → h1 = h2 ∧ m1 = m2.
Proof.
  intros Hmiss He.
  destruct (word_eqb m1 m2 && word_eqb h1 h2)%bool eqn:Ht.
  - rewrite andb_true_iff, !word_eqb_eq in Ht. tauto.
  - unfold hit in Hmiss. rewrite Ht, He in Hmiss.
    unfold word_eqb in Hmiss. rewrite !Z.eqb_refl in Hmiss. discriminate.
Qed.

(* В ветке inr оба состояния совпадают с результатами обычного Step2.
   Если совпали выходные хэши и остатки, можно восстановить входы цикла. *)
Local Lemma parallel_spec k h1 h2 N s1 s2 x y :
  match Step2_parallel_find h1 h2 N N s1 s2 x y k with
  | inl result => valid_result result
  | inr (a,b) =>
      let '(ha,na,sa,ra) := a in
      let '(hb,nb,sb,rb) := b in
      Step2 h1 N s1 x k = a ∧ Step2 h2 N s2 y k = b ∧ na = nb ∧
      (length x = length y → ha = hb → ra = rb → h1 = h2 ∧ x = y)
  end.
Proof.
  revert h1 h2 N s1 s2 x y.
  induction k as [|k IH]; intros h1 h2 N s1 s2 x y.
  - cbn [Step2_parallel_find Step2]. intuition.
  - pose (m1 := toV (firstn 512 x)).
    pose (m2 := toV (firstn 512 y)).
    cbn [Step2_parallel_find Step2]. fold m1 m2. fold (hit N h1 m1 h2 m2).
    destruct (hit N h1 m1 h2 m2) eqn:Ht.
    + exact (proj1 (hit_spec _ _ _ _ _) Ht).
    + specialize (IH (g N (h1,m1)) (g N (h2,m2)) (N ⊞ of_nat 512)
        (s1 ⊞ m1) (s2 ⊞ m2) (skipn 512 x) (skipn 512 y)).
      destruct (Step2_parallel_find _ _ _ _ _ _ _ _ k)
        as [result | [[[[ha na] sa] ra] [[[hb nb] sb] rb]]].
      * exact IH.
      * destruct IH as [Ha [Hb [Hn Hback]]].
        split; [exact Ha|]. split; [exact Hb|]. split; [exact Hn|].
        intros Hl He Hr.
        destruct (Hback ltac:(now rewrite !length_skipn, Hl) He Hr) as [Hg Htail].
        destruct (missed_hit _ _ _ _ _ Ht Hg) as [Hh Hm].
        split; [exact Hh|].
        unfold m1, m2 in Hm. apply block_injective in Hm.
        -- rewrite <- (firstn_skipn 512 x), <- (firstn_skipn 512 y).
           now rewrite Hm, Htail.
        -- now rewrite !length_firstn, Hl.
        -- rewrite length_firstn. lia.
Qed.

(* Если входы последнего вызова равны, то равны хэши после сжатия
   с длиной. Различие входов этого сжатия доказывается в каждой ветке. *)
Local Lemma final_calls h1 h2 n1 n2 s1 s2 :
  g zero (g zero (h1,n1),s1) = g zero (g zero (h2,n2),s2) →
  (h1 = h2 → n1 = n2 → False) →
  valid_result
    (if negb (word_eqb s1 s2 && word_eqb (g zero (h1,n1)) (g zero (h2,n2)))%bool
     then (zero, (g zero (h1,n1),s1), (g zero (h2,n2),s2))
     else (zero, (h1,n1), (h2,n2))).
Proof.
  intros He Hdistinct.
  destruct (word_eqb s1 s2 && word_eqb (g zero (h1,n1)) (g zero (h2,n2)))%bool
    eqn:Hlast.
  - rewrite andb_true_iff, !word_eqb_eq in Hlast.
    split; [|exact (proj2 Hlast)].
    intro Hp. injection Hp as Hh Hn. exact (Hdistinct Hh Hn).
  - split; [|exact He].
    intro Hp.
    apply not_true_iff_false in Hlast. apply Hlast.
    rewrite andb_true_iff, !word_eqb_eq. split; [exact (f_equal snd Hp)|exact (f_equal fst Hp)].
Qed.

Theorem H512_collision_res : ∀ M₁ M₂ : list bool,
  Z.of_nat (length M₁) < modulus →
  Z.of_nat (length M₂) < modulus →
  collision H512 M₁ M₂ →
  let '(N, s₁, s₂) := find_collision M₁ M₂ in
  collision (g N) s₁ s₂.
Proof.
  intros x y Hx Hy [Hdiff He].
  unfold H512 in He.
  change (valid_result (find_collision x y)).
  unfold find_collision.
  destruct (Nat.eqb (length x / 512) (length y / 512)) eqn:Hsteps.
  - (* Одинаковое число полных блоков. *)
    apply Nat.eqb_eq in Hsteps.
    pose proof (parallel_spec (length x / 512) zero zero zero zero zero x y) as Hsearch.
    destruct (Step2_parallel_find zero zero zero zero zero zero x y (length x / 512))
      as [result | [[[[h1 n1] s1] r1] [[[h2 n2] s2] r2]]].
    + (* inl. Коллизия найдена на полном блоке. *)
      exact Hsearch.
    + (* inr. Оба прохода закончились, осталось проверить дополнение. *)
      destruct Hsearch as [Ha [Hb [Hn Hback]]]. subst n2.
      rewrite Hsteps in Hb. rewrite Ha, Hb in He.
      destruct (Step2_length _ _ _ _ _ Hx Ha) as [Hr1 [Hl1 Hc1]].
      destruct (Step2_length _ _ _ _ _ Hy Hb) as [Hr2 [Hl2 Hc2]].
      change (negb true) with false. cbv beta iota zeta.
      fold (padded r1) (padded r2) in He |- *.
      fold (hit n1 h1 (padded r1) h2 (padded r2)).
      destruct (hit n1 h1 (padded r1) h2 (padded r2)) eqn:Hpad.
      * exact (proj1 (hit_spec _ _ _ _ _) Hpad).
      * apply final_calls; [exact He|].
        (* Если совпали ещё и входы сжатия с длиной, восстанавливаем
           равенство остатков, а затем и всех полных блоков. *)
        intros Hsame Hcount.
        rewrite Hcount, Hc2 in Hc1.
        assert (Hl : length x = length y) by lia.
        assert (Hr : length r1 = length r2) by lia.
        destruct (missed_hit _ _ _ _ _ Hpad Hsame) as [Hhash Hm].
        pose proof (padded_injective _ _ Hr Hr1 Hm) as Hrest.
        exact (Hdiff (proj2 (Hback Hl Hhash Hrest))).
  - (* При разном числе блоков итоговые счётчики различны. *)
    apply Nat.eqb_neq in Hsteps.
    destruct (Step2 zero zero zero x (length x / 512)) as [[[h1 n1] s1] r1] eqn:Ha.
    destruct (Step2 zero zero zero y (length y / 512)) as [[[h2 n2] s2] r2] eqn:Hb.
    destruct (Step2_length _ _ _ _ _ Hx Ha) as [_ [_ Hc1]].
    destruct (Step2_length _ _ _ _ _ Hy Hb) as [_ [_ Hc2]].
    apply final_calls; [exact He|].
    intros _ Hcount. rewrite Hcount, Hc2 in Hc1.
    apply Hsteps. now rewrite (Nat2Z.inj _ _ Hc1).
Qed.
