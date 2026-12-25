Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith.
From Stdlib Require Import Logic.ProofIrrelevance.

Import ListNotations.
Open Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

Fixpoint H512_blocks
  (fuel : nat)
  (M : list bool)
  (h N Sigma : V512)
  : list bool * V512 * V512 * V512 :=
  match fuel with
  | O => (M, h, N, Sigma)
  | S fuel' =>
      if Nat.leb 512 (length M) then
        let block := toV (firstn 512 M) in
        H512_blocks fuel' (skipn 512 M)
          (g N (h, block))
          (N ⊞ of_nat 512)
          (Sigma ⊞ block)
      else
        (M, h, N, Sigma)
  end.

Definition H512 (M : list bool) : V512 :=
  let '(rem, h, N, Sigma) :=
    H512_blocks (length M) M zero zero zero in
  let padded :=
    toV (rem ++ [true] ++ repeat false (511 - length rem)) in
  let h := g N (h, padded) in
  let N := N ⊞ of_nat (length rem) in
  let Sigma := Sigma ⊞ padded in
  let h := g zero (h, N) in
  g zero (h, Sigma).

(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  assert (V512_ext : forall x y : V512,
      unsigned x = unsigned y -> x = y).
  {
    intros [x Hx] [y Hy] H.
    simpl in H.
    subst y.
    f_equal.
    apply proof_irrelevance.
  }

  assert (Hzero : unsigned zero = 0).
  {
    unfold zero.
    apply unsigned_repr.
    pose proof modulus_pos.
    lia.
  }

  assert (Hxor0 : forall x : V512, x ⊕ zero = x).
  {
    intro x.
    apply V512_ext.
    rewrite unsigned_xor, Hzero, Z.lxor_0_r.
    reflexivity.
  }

  assert (Hxor0l : forall x : V512, zero ⊕ x = x).
  {
    intro x.
    apply V512_ext.
    rewrite unsigned_xor, Hzero, Z.lxor_0_l.
    reflexivity.
  }

  assert (Hxorx : forall x : V512, x ⊕ x = zero).
  {
    intro x.
    apply V512_ext.
    rewrite unsigned_xor, Z.lxor_nilpotent, Hzero.
    reflexivity.
  }

  assert (Hxor_assoc : forall x y z : V512,
      x ⊕ (y ⊕ z) = (x ⊕ y) ⊕ z).
  {
    intros x y z.
    apply V512_ext.
    rewrite !unsigned_xor, Z.lxor_assoc.
    reflexivity.
  }

  assert (Hxor_cancel : forall x y : V512,
      x ⊕ (x ⊕ y) = y).
  {
    intros x y.
    rewrite Hxor_assoc, Hxorx, Hxor0l.
    reflexivity.
  }

  assert (Hxor_left_inj : forall a b c : V512,
      a ⊕ b = a ⊕ c -> b = c).
  {
    intros a b c Hab.
    assert (H : a ⊕ (a ⊕ b) = a ⊕ (a ⊕ c)).
    {
      rewrite Hab.
      reflexivity.
    }
    rewrite (Hxor_cancel a b) in H.
    rewrite (Hxor_cancel a c) in H.
    exact H.
  }

  assert (H01 : zero <> of_nat 1).
  {
    intro H.
    apply (f_equal unsigned) in H.
    unfold zero, of_nat in H.
    change (unsigned (repr 0) = unsigned (repr 1)) in H.
    assert (B0 : 0 <= 0 < modulus).
    {
      split.
      - lia.
      - exact modulus_pos.
    }
    assert (B1 : 0 <= 1 < modulus).
    {
      split.
      - lia.
      - unfold modulus.
        apply Z.pow_gt_1; lia.
    }
    rewrite (unsigned_repr 0 B0) in H.
    rewrite (unsigned_repr 1 B1) in H.
    discriminate.
  }

  pose (x1 := zero).
  pose (x2 := of_nat 1).
  pose (h1 := E (LPS x1) zero).
  pose (h2 := E (LPS x2) zero).
  pose (N1 := h1 ⊕ x1).
  pose (N2 := h2 ⊕ x2).

  assert (Hout : forall z : V512,
      (z ⊕ z) ⊕ zero = zero).
  {
    intro z.
    rewrite Hxorx, Hxor0.
    reflexivity.
  }

  exists N1, N2, (h1, zero), (h2, zero).
  split.
  - intro Hpair.
    assert (HN : N1 = N2).
    {
      exact (f_equal (@fst V512 (V512 * V512)) Hpair).
    }
    assert (Hs : (h1, zero) = (h2, zero)).
    {
      exact (f_equal (@snd V512 (V512 * V512)) Hpair).
    }
    assert (Hh : h1 = h2).
    {
      exact (f_equal (@fst V512 V512) Hs).
    }
    change (h1 ⊕ x1 = h2 ⊕ x2) in HN.
    rewrite <- Hh in HN.
    apply H01.
    exact (Hxor_left_inj h1 x1 x2 HN).
  - unfold g.
    change
      (E (LPS (h1 ⊕ (h1 ⊕ x1))) zero ⊕ h1 ⊕ zero
       =
       E (LPS (h2 ⊕ (h2 ⊕ x2))) zero ⊕ h2 ⊕ zero).
    rewrite (Hxor_cancel h1 x1).
    rewrite (Hxor_cancel h2 x2).
    unfold h1, h2.
    rewrite (Hout (E (LPS x1) zero)).
    rewrite (Hout (E (LPS x2) zero)).
    reflexivity.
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

Definition V512_eqb (x y : V512) : bool :=
  Z.eqb (unsigned x) (unsigned y).

Definition state_eqb (s1 s2 : (V512 * V512)%type) : bool :=
  V512_eqb (fst s1) (fst s2) &&
  V512_eqb (snd s1) (snd s2).


Lemma V512_extensional : forall x y : V512,
  unsigned x = unsigned y -> x = y.
Proof.
  intros [x Hx] [y Hy] H.
  simpl in H.
  subst y.
  f_equal.
  apply proof_irrelevance.
Qed.

Lemma V512_eqb_spec : forall x y : V512,
  V512_eqb x y = true <-> x = y.
Proof.
  intros x y.
  unfold V512_eqb.
  rewrite Z.eqb_eq.
  split.
  - apply V512_extensional.
  - intro H.
    subst y.
    reflexivity.
Qed.

Lemma state_eqb_spec : forall s1 s2 : (V512 * V512)%type,
  state_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [h1 m1] [h2 m2].
  unfold state_eqb.
  simpl.
  rewrite andb_true_iff.
  rewrite !V512_eqb_spec.
  split.
  - intros [Hh Hm].
    subst h2.
    subst m2.
    reflexivity.
  - intro H.
    inversion H.
    split; reflexivity.
Qed.

Definition compression_step : Type :=
  (V512 * (V512 * V512) * V512)%type.

Definition is_compression_collision
  (x y : compression_step) : bool :=
  let '(N1, s1, out1) := x in
  let '(N2, s2, out2) := y in
  V512_eqb N1 N2 &&
  V512_eqb out1 out2 &&
  negb (state_eqb s1 s2).

Fixpoint find_match
  (x : compression_step)
  (trace : list compression_step)
  : option (V512 * (V512 * V512) * (V512 * V512))%type :=
  match trace with
  | [] => None
  | y :: ys =>
      if is_compression_collision x y then
        let '(N, s1, _) := x in
        let '(_, s2, _) := y in
        Some (N, s1, s2)
      else
        find_match x ys
  end.

Fixpoint find_match_all
  (trace1 trace2 : list compression_step)
  : option (V512 * (V512 * V512) * (V512 * V512))%type :=
  match trace1 with
  | [] => None
  | x :: xs =>
      match find_match x trace2 with
      | Some result => Some result
      | None => find_match_all xs trace2
      end
  end.


Definition compression_step_valid (x : compression_step) : Prop :=
  let '(N, s, out) := x in
  out = g N s.

Lemma is_compression_collision_spec :
  forall x y : compression_step,
    is_compression_collision x y = true ->
    let '(N1, s1, out1) := x in
    let '(N2, s2, out2) := y in
    N1 = N2 /\ out1 = out2 /\ s1 <> s2.
Proof.
  intros [[N1 s1] out1] [[N2 s2] out2] H.
  unfold is_compression_collision in H.
  simpl in H.
  apply andb_true_iff in H as [H Hneq].
  apply andb_true_iff in H as [HN Hout].
  apply V512_eqb_spec in HN.
  apply V512_eqb_spec in Hout.
  apply negb_true_iff in Hneq.
  simpl.
  split.
  - exact HN.
  - split.
    + exact Hout.
    + intro Heq.
      subst s2.
      assert (Hs : state_eqb s1 s1 = true).
      {
        apply (proj2 (state_eqb_spec s1 s1)).
        reflexivity.
      }
      rewrite Hs in Hneq.
      discriminate.
Qed.


Lemma find_match_correct :
  forall x trace N s1 s2,
    compression_step_valid x ->
    Forall compression_step_valid trace ->
    find_match x trace = Some (N, s1, s2) ->
    collision (g N) s1 s2.
Proof.
  intros x trace.
  induction trace as [| y ys IH].
  - intros N s1 s2 Hx Htrace Hfind.
    simpl in Hfind.
    discriminate.
  - intros N s1 s2 Hx Htrace Hfind.
    inversion Htrace as [| y' ys' Hy Hys]; subst.
    simpl in Hfind.
 destruct (is_compression_collision x y) eqn:Hxy.
    + inversion Hfind; subst.
      destruct x as [[Nx sx] ox].
      destruct y as [[Ny sy] oy].

      cbn [is_compression_collision] in Hxy.
      apply andb_true_iff in Hxy as [H Hneq].
      apply andb_true_iff in H as [HN Hout].

      apply V512_eqb_spec in HN.
      apply V512_eqb_spec in Hout.
      apply negb_true_iff in Hneq.

      unfold compression_step_valid in Hx, Hy.
      cbn in Hx, Hy.

      assert (Hstate : sx <> sy).
      {
        intro Heq.
        assert (Hbool : state_eqb sx sy = true).
        {
          apply (proj2 (state_eqb_spec sx sy)).
          exact Heq.
        }
        rewrite Hbool in Hneq.
        discriminate.
      }

      subst Ny.
      injection Hfind as HN0 Hs10 Hs20.
      subst N s1 s2.

      unfold collision.
      split.
      * exact Hstate.
      * transitivity ox.
        -- symmetry. exact Hx.
        -- transitivity oy.
           ++ exact Hout.
           ++ exact Hy.
    + eapply IH.
      * exact Hx.
      * exact Hys.
      * exact Hfind.
Qed.

Lemma find_match_all_correct :
  forall trace1 trace2 N s1 s2,
    Forall compression_step_valid trace1 ->
    Forall compression_step_valid trace2 ->
    find_match_all trace1 trace2 = Some (N, s1, s2) ->
    collision (g N) s1 s2.
Proof.
  intros trace1.
  induction trace1 as [| x xs IH].
  - intros trace2 N s1 s2 Htrace1 Htrace2 Hfind.
    simpl in Hfind.
    discriminate.
  - intros trace2 N s1 s2 Htrace1 Htrace2 Hfind.
    inversion Htrace1 as [| x' xs' Hx Hxs]; subst.
    simpl in Hfind.
    destruct (find_match x trace2) as [r |] eqn:Hr.
    + injection Hfind as Hresult.
      subst r.
      eapply find_match_correct.
      * exact Hx.
      * exact Htrace2.
      * exact Hr.
    + eapply IH.
      * exact Hxs.
      * exact Htrace2.
      * exact Hfind.
Qed.


Lemma is_compression_collision_complete :
  forall x y : compression_step,
    let '(N1, s1, out1) := x in
    let '(N2, s2, out2) := y in
    N1 = N2 ->
    out1 = out2 ->
    s1 <> s2 ->
    is_compression_collision x y = true.
Proof.
  intros [[N1 s1] out1] [[N2 s2] out2].
  simpl.
  intros HN Hout Hneq.
  unfold is_compression_collision.
  simpl.
  apply andb_true_iff.
  split.
  - apply andb_true_iff.
    split.
    + apply (proj2 (V512_eqb_spec N1 N2)).
      exact HN.
    + apply (proj2 (V512_eqb_spec out1 out2)).
      exact Hout.
  - apply negb_true_iff.
    destruct (state_eqb s1 s2) eqn:Hs.
    + apply state_eqb_spec in Hs.
      contradiction.
    + reflexivity.
Qed.

Lemma find_match_complete :
  forall x y trace,
    In y trace ->
    is_compression_collision x y = true ->
    exists result,
      find_match x trace = Some result.
Proof.
  intros x y trace Hin Hxy.
  induction trace as [| z zs IH].
  - contradiction.
  - simpl in Hin.
    destruct Hin as [Heq | Hin].
    + subst z.
      destruct x as [[N s1] out1].
      destruct y as [[N' s2] out2].
      cbn [find_match is_compression_collision] in *.
      rewrite Hxy.
      exists (N, s1, s2).
      reflexivity.
    + cbn [find_match].
      destruct (is_compression_collision x z) eqn:Hz.
      * destruct x as [[N s1] out1].
        destruct z as [[N' s2] out2].
        cbn in *.
        exists (N, s1, s2).
        reflexivity.
      * apply IH.
        -- exact Hin.
Qed.

Lemma find_match_all_complete :
  forall x y trace1 trace2,
    In x trace1 ->
    In y trace2 ->
    is_compression_collision x y = true ->
    exists result,
      find_match_all trace1 trace2 = Some result.
Proof.
  intros x y trace1.
  induction trace1 as [| z zs IH].
  - intros trace2 Hin1 Hin2 Hcoll.
    contradiction.
  - intros trace2 Hin1 Hin2 Hcoll.
    simpl in Hin1.
    simpl.
    destruct Hin1 as [Heq | Hin1].
    + subst z.
      destruct (find_match x trace2) as [result |] eqn:Hfind.
      * exists result.
        reflexivity.
      * exfalso.
        destruct (find_match_complete x y trace2 Hin2 Hcoll)
          as [r Hr].
        rewrite Hfind in Hr.
        discriminate.
    + destruct (find_match z trace2) as [result |] eqn:Hfind.
      * exists result.
        reflexivity.
      * apply IH.
        -- exact Hin1.
        -- exact Hin2.
        -- exact Hcoll.
Qed.

Fixpoint H512_blocks_with_trace
  (fuel : nat)
  (M : list bool)
  (h N Sigma : V512)
  : (list bool * V512 * V512 * V512) * list compression_step :=
  match fuel with
  | O => ((M, h, N, Sigma), [])
  | S fuel' =>
      if Nat.leb 512 (length M) then
        let block := toV (firstn 512 M) in
        let out := g N (h, block) in
        let '(result, trace) :=
          H512_blocks_with_trace fuel' (skipn 512 M)
            out
            (N ⊞ of_nat 512)
            (Sigma ⊞ block) in
        (result, (N, (h, block), out) :: trace)
      else
        ((M, h, N, Sigma), [])
  end.

Definition H512_with_trace (M : list bool)
  : V512 * list compression_step :=
  let '((((rem, h), N), Sigma), trace) :=
    H512_blocks_with_trace (length M) M zero zero zero in
  let padded :=
    toV (rem ++ [true] ++ repeat false (511 - length rem)) in
  let h1 := g N (h, padded) in
  let N1 := N ⊞ of_nat (length rem) in
  let Sigma1 := Sigma ⊞ padded in
  let h2 := g zero (h1, N1) in
  let out := g zero (h2, Sigma1) in
  (out,
    trace ++
      [ (N, (h, padded), h1);
        (zero, (h1, N1), h2);
        (zero, (h2, Sigma1), out) ]).

Lemma H512_blocks_with_trace_correct :
  forall fuel M h N Sigma,
    fst (H512_blocks_with_trace fuel M h N Sigma) =
    H512_blocks fuel M h N Sigma.
Proof.
  induction fuel as [| fuel IH].
  - intros M h N Sigma.
    reflexivity.
  - intros M h N Sigma.
    cbn [H512_blocks_with_trace].
    destruct (Nat.leb 512 (length M)) eqn:Hlen.
    + remember (toV (firstn 512 M)) as block.
      remember (g N (h, block)) as out.
      destruct (H512_blocks_with_trace fuel
        (skipn 512 M)
        out
        (N ⊞ of_nat 512)
        (Sigma ⊞ block)) as [result trace] eqn:Hrec.
      cbn [fst].
      pose proof
        (IH (skipn 512 M) out
          (N ⊞ of_nat 512)
          (Sigma ⊞ block)) as Hproj.
      rewrite Hrec in Hproj.
      cbn [fst] in Hproj.
      cbn [H512_blocks].
      rewrite <- Heqblock.
      rewrite <- Heqout.
      rewrite Hlen.
      exact Hproj.
    + unfold H512_blocks_with_trace, H512_blocks.
      rewrite Hlen.
      reflexivity.
Qed.


Lemma H512_with_trace_correct :
  forall M,
    fst (H512_with_trace M) = H512 M.
Proof.
  intro M.
  unfold H512_with_trace.
  destruct (H512_blocks_with_trace
    (length M) M zero zero zero) as [state trace] eqn:Ht.
  destruct state as [triple sigma].
  destruct triple as [[rem h] n].
  
  cbn [fst].

  pose proof
    (H512_blocks_with_trace_correct
      (length M) M zero zero zero) as Hproj.
  
  rewrite Ht in Hproj.
  cbn [fst] in Hproj.

  unfold H512.
  rewrite <- Hproj.
  reflexivity.
Qed.

Lemma H512_blocks_with_trace_valid :
  forall fuel M h N Sigma,
    Forall compression_step_valid
      (snd (H512_blocks_with_trace fuel M h N Sigma)).
Proof.
  induction fuel as [| fuel IH].
  - intros M h N Sigma.
    simpl.
    constructor.
  - intros M h N Sigma.
    cbn [H512_blocks_with_trace].
    destruct (Nat.leb 512 (length M)) eqn:Hlen.
    + destruct (H512_blocks_with_trace fuel
        (skipn 512 M)
        (g N (h, toV (firstn 512 M)))
        (N ⊞ of_nat 512)
        (Sigma ⊞ toV (firstn 512 M)))
        as [result trace] eqn:Hrec.
      simpl.
      constructor.
      * unfold compression_step_valid.
        simpl.
        reflexivity.
      * specialize (IH
          (skipn 512 M)
          (g N (h, toV (firstn 512 M)))
          (N ⊞ of_nat 512)
          (Sigma ⊞ toV (firstn 512 M))).
        rewrite Hrec in IH.
        simpl in IH.
        exact IH.
    + simpl.
      constructor.
Qed.

Lemma H512_with_trace_valid :
  forall M,
    Forall compression_step_valid
      (snd (H512_with_trace M)).
Proof.
  intro M.
  unfold H512_with_trace.
  destruct (H512_blocks_with_trace
    (length M) M zero zero zero) as [state trace] eqn:Ht.
  destruct state as [[[rem h] n] sigma].
  cbn [snd].
  apply Forall_app.
  split.
  - pose proof
      (H512_blocks_with_trace_valid
        (length M) M zero zero zero) as Hvalid.
    rewrite Ht in Hvalid.
    cbn [snd] in Hvalid.
    exact Hvalid.
  - constructor.
    + unfold compression_step_valid.
      reflexivity.
    + constructor.
      * unfold compression_step_valid.
        reflexivity.
      * constructor.
        -- unfold compression_step_valid.
           reflexivity.
        -- constructor.
Qed.
(** Поиск по трассам H512 корректен:
    если он возвращает результат, этот результат является
    коллизией функции сжатия с фиксированным счётчиком. *)

Lemma H512_trace_search_correct :
  forall M₁ M₂ N s₁ s₂,
    find_match_all
      (snd (H512_with_trace M₁))
      (snd (H512_with_trace M₂)) =
      Some (N, s₁, s₂) ->
    collision (g N) s₁ s₂.
Proof.
  intros M₁ M₂ N s₁ s₂ Hfind.
  eapply (@find_match_all_correct
    (snd (H512_with_trace M₁))
    (snd (H512_with_trace M₂))
    N s₁ s₂).
  - apply H512_with_trace_valid.
  - apply H512_with_trace_valid.
  - exact Hfind.
Qed.


Definition find_collision (M₁ M₂ : list bool) :
  V512 * (V512 * V512) * (V512 * V512) :=
  let trace1 := snd (H512_with_trace M₁) in
  let trace2 := snd (H512_with_trace M₂) in
  match find_match_all trace1 trace2 with
  | Some result => result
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
