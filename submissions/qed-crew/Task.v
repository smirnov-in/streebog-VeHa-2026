Require Export Streebog.
Module S := Streebog.
Import Streebog (V512).
From mathcomp Require Import all_ssreflect fintype.
From Stdlib Require Import Lia Program.Wf Arith.Wf_nat NArith.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

Definition pad (M : seq bool) : seq bool :=
  M ++ [:: true] ++ nseq (511 - size M) false.

Definition const512 : V512 := S.repr 512.

Program Fixpoint H512' (M : seq bool) (h N epsilon : V512) {measure (size M)} : seq (V512 * (V512 * V512)) :=
  let m := take 512 M in
  match ltn (size m) 512 with
  | true =>
      let m1 := S.toV (pad m) in
      let h1 := S.g N (h, m1) in
      let N1 := S.add N (S.repr (N.of_nat (size m))) in
      let epsilon1 := S.add epsilon m1 in
      let h2 := S.g S.zero (h1, N1) in
      [:: (N, (h, m1)); (S.zero, (h1, N1)); (S.zero, (h2, epsilon1)) ]
  | false =>
      let M' := drop 512 M in
      let m1 := S.toV m in
      (N, (h, m1)) :: H512' M' (S.g N (h, m1)) (S.add N const512) (S.add epsilon m1)
  end.
Next Obligation.
  apply/ltP. rewrite size_drop ltn_subrL. apply/andP. constructor. by [].
  clear H512'.
  case: M Heq_anonymous=> [|b bs] //=.
Qed.

Definition H512 (M : seq bool) : V512 :=
  let: (n, (h, m)) := last (S.zero, (S.zero, S.zero)) (H512' M S.zero S.zero S.zero) in
  S.g n (h, m).

(** ** Задание 2а
    Покажите, что функция сжатия `g` имеет коллизии. *)

Definition gcomp (ps : V512 * (V512 * V512)) : V512 := let: (N, s) := ps in S.g N s.

Lemma collision' {T : finType} (f : (T * (T * T)) -> T) : ltn 1 #|T| -> exists x, exists2 y, x != y & f x = f y.
Proof.
  move=> H.
  apply/injectivePn. apply/injectiveP=> /(leq_card _).
  rewrite !card_prod -{4}[#|T|]muln1 leq_pmul2l. by exact: (ltnW H).
  by rewrite leqNgt (ltn_mul H H).
Qed.

Lemma N_lt_ltn (x y : N) (H : N.lt x y) :
  ltn (N.to_nat x) (N.to_nat y).
Proof. by apply/ltP; lia. Qed.

Theorem g_collision : exists (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) <> (N₂, s₂) /\ S.g N₁ s₁ = S.g N₂ s₂.
Proof.
  have gt1 : ltn 1 #|{: V512}|.
  - rewrite card_V512 /modulus_nat.
    by move: (@N_lt_ltn 1%N modulus (N.gt_lt _ _ modulus_gt1)).
  move: (collision' gcomp gt1)=> [[N1 s1] [[N2 s2] H1] H2].
  exists N1. exists N2. exists s1. exists s2.
  by constructor ; first by apply/eqP.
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
    Она должна превращать коллизию `M₁`, `M₂` функции `H512`
    в коллизию функции сжатия `g`.
    Здесь `find_collision M₁ M₂ = (N, s₁, s₂)`,
    где `s₁`, `s₂` — коллизия функции `g N`. *)

Fixpoint find_collision' (xs ys : seq (V512 * (V512 * V512))) : (V512 * (V512 * V512) * (V512 * V512)) :=
  match xs, ys with
  | (n1, s1) :: xs', (n2, s2) :: ys' =>
      if (n1 == n2) && (collision (g n1) s1 s2) then (n1, s1, s2) else find_collision' xs' ys'
  | _, _ => (S.zero, (S.zero, S.zero), (S.zero, S.zero))
  end.

Definition find_collision (M1 M2 : list bool) :
  V512 * (V512 * V512) * (V512 * V512) :=
  find_collision' (rev (H512' M1 S.zero S.zero S.zero)) (rev (H512' M2 S.zero S.zero S.zero)).

(** **  Задание 3

     Докажите корректность функции `find_collision`.
     Это даёт доказательство условной устойчивости к коллизиям функции `H512`:
     если `g` устойчива к коллизиям, то и `H512` тоже. *)

Fixpoint has_collision
    (xs ys : seq (V512 * (V512 * V512))) : bool :=
  match xs, ys with
  | (n1, s1) :: xs', (n2, s2) :: ys' => ((n1 == n2) && collision (g n1) s1 s2) || has_collision xs' ys'
  | _, _ => false
  end.

Lemma find_collision'_correct xs ys :
  has_collision xs ys ->
  let: (n, s1, s2) := find_collision' xs ys in
  collision (g n) s1 s2.
Proof.
  elim: xs ys => [| [n1 s1] xs IH] [| [n2 s2] ys] //=.
  case E: ((n1 == n2) && collision (g n1) s1 s2) => /=.
  move=> _. by move/andP: E=> [_ H].
  - exact: IH ys.
Qed.

Lemma H512'_unfold M h n e :
  H512' M h n e =
  if (size M < 512)%nat then
    let x := S.toV (pad M) in
    let u := S.g n (h, x) in
    let len := S.add n (S.repr (N.of_nat (size M))) in
    [:: (n, (h, x));
        (S.zero, (u, len));
        (S.zero, (S.g S.zero (u, len), S.add e x))]
  else
    let x := S.toV (take 512 M) in
    (n, (h,x)) ::
      H512' (drop 512 M) (S.g n (h,x))
            (S.add n const512) (S.add e x).
Proof.
  rewrite {1}/H512' /H512'_func Wf.Fix_eq /=; last first.
  - case: (ltnP (size M) 512) => [short | big].
    + by rewrite (take_oversize (ltnW short)) short.
    + by rewrite (size_takel big) ltnn.
  - move=> [m [h' [n' e']]] f1 f2 Ef /=.
    move: (_ m : false = (size (take 512 m) < 512)%nat -> (size (drop 512 m) < size m)%coq_nat).
    by case: (size (take 512 m) < 512)%nat => //= dec; rewrite Ef.
Qed.

Lemma final_step M h (k : N) e :
  let: L := S.repr (k + N.of_nat (size M)) in
  exists u v t, rev (H512' M h (S.repr k) e) = (S.zero, (S.g S.zero (u, L), v)) :: (S.zero, (u, L)) :: t.
Proof.
  move: {1}(size M) (erefl (size M)) => r.
  elim/ltn_ind: r M h k e=> r IH M h k e sz.
  move: sz IH=> ->. rewrite H512'_unfold=> IH.
  case: ltnP=> [_ | big] /=.
  - rewrite S.add_repr. set x := S.toV (pad M). by exists (S.g (S.repr k) (h, x)), (S.add e x), [:: (S.repr k, (h, x))].
  - have pos : (0 < size M)%nat by apply: leq_trans big.
    have smaller : (size (drop 512 M) < size M)%nat by rewrite size_drop ltn_subrL pos.
    have total := congr1 N.of_nat (subnKC big).
    rewrite /addn Nat2N.inj_add in total.
    set x := S.toV (take 512 M).
    have [u [v [t H]]] := IH _ smaller (drop 512 M) (S.g (S.repr k) (h, x)) (k + 512) (S.add e x) erefl.
    rewrite /const512 add_repr rev_cons H size_drop -total N.add_assoc.
    by exists u, v, (rcons t (S.repr k, (h, x))).
Qed.

Lemma recover_pad_size s : (size s < 512)%nat -> size (pad s) = 512.
Proof.
  by rewrite ltnS /pad size_cat /= size_nseq addnS => small ; rewrite subnKC.
Qed.

Lemma peel {n h1 h2 m1 m2 xs ys} :
  S.g n (h1, m1) = S.g n (h2, m2) ->
  ~~ has_collision ((n, (h1, m1)) :: xs) ((n, (h2, m2)) :: ys) ->
  h1 = h2 /\ m1 = m2 /\ ~~ has_collision xs ys.
Proof.
  move=> E; cbn [has_collision].
  rewrite eqxx andTb /collision E eqxx andbT negb_or negbK.
  by move/andP=> [/eqP [-> ->] ->].
Qed.

Local Arguments has_collision _ _ : simpl never.

Lemma intermediate_steps M1 M2 h1 h2 n e1 e2 xs ys :
  size M1 = size M2 ->
  let t1 := rev (H512' M1 h1 n e1) ++ xs in
  let t2 := rev (H512' M2 h2 n e2) ++ ys in
  let: (n1, s1) := head (S.zero, (S.zero, S.zero)) t1 in
  let: (n2, s2) := head (S.zero, (S.zero, S.zero)) t2 in
  S.g n1 s1 = S.g n2 s2 ->
  ~~ has_collision t1 t2 ->
  h1 = h2 /\ M1 = M2 /\ ~~ has_collision xs ys.
Proof.
  move: {1}(size M1) (erefl (size M1)) => r.
  elim/ltn_ind: r M1 M2 h1 h2 n e1 e2 xs ys => r IH M1 M2 h1 h2 n e1 e2 xs ys sz H1.
  rewrite sz in IH. rewrite (H512'_unfold M1) (H512'_unfold M2) -H1.
  case: (ltnP (size M1) 512) => [short | big] /=.
  - move=> E nc.
    have [E1 [_ nc1]] := peel E nc.
    have [E2 [_ nc2]] := peel E1 nc1.
    have [eh [eb rest]] := peel E2 nc2.
    have short2 : (size M2 < 512)%nat by rewrite -H1.
    have ep := @S.equal_chunks _ _ (recover_pad_size short) (recover_pad_size short2) eb.
    move/eqP: ep; rewrite /pad (@eqseq_cat _ M1 M2 _ _ H1).
    move/andP=> [/eqP em _].
    exact: (conj eh (conj em rest)).
  - rewrite !rev_cons !cat_rcons.
    have pos : (0 < size M1)%nat by apply: leq_trans big.
    have smaller : (size (drop 512 M1) < size M1)%nat by rewrite size_drop ltn_subrL pos.
    have tails : size (drop 512 M1) = size (drop 512 M2) by rewrite !size_drop H1.
    set a := S.toV (take 512 M1).
    set b := S.toV (take 512 M2).
    move: (IH _ smaller (drop 512 M1) (drop 512 M2) (S.g n (h1,a)) (S.g n (h2,b)) (S.add n const512) (S.add e1 a) (S.add e2 b) ((n,(h1, a)) :: xs) ((n,(h2, b)) :: ys) erefl tails) => /=.
    case: (head _ _) => [n1 s1].
    case: (head _ _) => [n2 s2] ih E nc.
    have [E1 [eqTail rest]] := ih E nc.
    have [eh [eb nc']] := peel E1 rest.
    constructor=> //= ; constructor=> //=.
    rewrite -[M1](cat_take_drop 512) -[M2](cat_take_drop 512).
    have big2 : (512 <= size M2)%nat by rewrite -H1.
    rewrite (S.equal_chunks _ _ (size_takel big) (size_takel big2) eb).
    by rewrite eqTail.
Qed.

Theorem H512_collision_res (M1 M2 : list bool) :
  ltn (length M1) modulus_nat ->
  ltn (length M2) modulus_nat ->
  collision H512 M1 M2 ->
  let: (N, s1, s2) := find_collision M1 M2 in
  collision (g N) s1 s2.
Proof.
  move=> b1 b2 /andP [H1 /eqP H2]. rewrite /find_collision; apply: find_collision'_correct.
  apply/negP=> /negP H3.
  move: (final_step M1 S.zero 0 S.zero)=> [u1 [v1 [t1 F1]]].
  move: (final_step M2 S.zero 0 S.zero)=> [u2 [v2 [t2 F2]]].
  move: H2. rewrite /H512 !S.last_eq_head_rev F1 F2 /= => H2.
  rewrite F1 F2 in H3.
  have [H4 [_ rest]] := peel H2 H3.
  have [_ [H5 _]] := peel H4 rest.
  have H6 := S.eq_length b1 b2 H5.
  have eqM1M2 : M1 = M2 ; last by move/eqP: H1=> /(_ eqM1M2).
  move: (intermediate_steps S.zero S.zero S.zero S.zero S.zero [::] [::] H6).
  rewrite !cats0 F1 F2 /=. move=> /(_ H2 H3). case=> _. by case.
Qed.
