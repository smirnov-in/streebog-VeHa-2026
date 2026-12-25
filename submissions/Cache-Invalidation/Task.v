Require Export Streebog.
From Stdlib Require Import Bool Lia List Utf8 ZArith.

Import ListNotations.
Open Scope Z_scope.

(** **  Задание 1

    Определите функцию хэширования `H512` в соответсвии с ГОСТом.
    Функция сжатия `g` уже реализована в файле `Streebog.v`. *)

Record H512_block : Type := mkH512_block {
  m : V512;
  l : nat
}.

Definition pad (m : list bool) : V512
  := toV (m ++ [true]).

Fixpoint split_blocks' (k : nat) (M : list bool) : list H512_block
  := match k with
     | O => [ {| m := pad M ; l := length M |} ]
     | S k => {| m := toV (firstn 512 M) ; l := 512 |} :: split_blocks' k (skipn 512 M)
     end.

Definition split_blocks (M : list bool) : list H512_block
  := split_blocks' (Nat.div (length M) 512) M.

Record H512_state : Type := mkH512_state {
  h : V512;
  N : V512;
  Sigma : V512;
}.

Definition H512_initial : H512_state
  := {|
    h := repr 0;
    N := repr 0;
    Sigma := repr 0;
  |}.

(* Один раунд второго этапа шифра*)
Definition H512_round (st : H512_state) (blk : H512_block) : H512_state
  := {|
    h     := g (N st) (h st, m blk);
    N     := N st ⊞ of_nat (l blk);
    Sigma := Sigma st ⊞ m blk;
  |}.

(* Финализация *)
Definition H512_finalize (st : H512_state) : V512
  := g (repr 0) (g (repr 0) (h st, N st), Sigma st).

Fixpoint H512_rounds (st : H512_state) (M : list H512_block) : H512_state
  := match M with
    | []          => st
    | m :: M      => H512_rounds (H512_round st m) M
    end.

Definition H512' (M : list H512_block) : V512
  := H512_finalize (H512_rounds H512_initial M).

Definition H512 (M : list bool) : V512
  := H512' (split_blocks M).

(** *** Контрольные примеры из приложения А ГОСТ Р 34.11-2012 *)

Definition Zbits (n : nat) (x : Z) : list bool
  := map (λ i : nat, Z.testbit x (Z.of_nat i)) (seq 0 n).

(* Пример 1: |M1| = 504 *)
Definition GOST_M1 : list bool
  := Zbits 504 0x323130393837363534333231303938373635343332313039383736353433323130393837363534333231303938373635343332313039383736353433323130.

Example H512_GOST_example_1 :
  unsigned (H512 GOST_M1)
  = 0x486f64c1917879417fef082b3381a4e211c324f074654c38823a7b76f830ad00fa1fbae42b1285c0352f227524bc9ab16254288dd6863dccd5b9f54a1ad0541b.
Proof. vm_compute. reflexivity. Qed.

(* Пример 2: |M2| = 576 *)
Definition GOST_M2 : list bool
  := Zbits 576 0xfbe2e5f0eee3c820fbeafaebef20fffbf0e1e0f0f520e0ed20e8ece0ebe5f0f2f120fff0eeec20f120faf2fee5e2202ce8f6f3ede220e8e6eee1e8f0f2d1202ce8f0f2e5e220e5d1.

Example H512_GOST_example_2 :
  unsigned (H512 GOST_M2)
  = 0x28fbc9bada033b1460642bdcddb90c3fb3e56c497ccd0f62b8a2ad4935e85f037613966de4ee00531ae60f3b5a47f8dae06915d5f2f194996fcabf2622e6881e.
Proof. vm_compute. reflexivity. Qed.

(** ** Задание 2а

    Покажите, что функция сжатия `g` имеет коллизии. *)

(*
Возьмем одинаковые N и h
g N (h, m) = E (LPS (h ⊕ N)) m ⊕ h ⊕ m
[K = h ⊕ N. тогда N = h ⊕ K]
E (LPS K) m ⊕ h ⊕ m

Возьмем K1 = 0, m1 = 0, K2 = 1, m2 = 0, h1 = 0. Тогда:
*)

Definition K1 : V512
  := repr 0.

Definition m1 : V512
  := repr 0.

Definition h1 : V512
  := repr 0.

Definition K2 : V512
  := repr 1.

Definition m2 : V512
  := repr 1.

(* Можете заменить константу настоящим определением,
   но тогда придется подождать. *)
Definition R1 : V512
  (* := Eval vm_compute in E (LPS K1) m1. *)
(* Compute (unsigned R1). *)
  := repr 2202617178688475405708134994840697914388347162124490727752206151905964526229696714084000173225323207613529637375577210128289622488482207870929613655372980.

(* Можете заменить константу настоящим определением,
   но тогда придется подождать. *)
Definition R2 : V512
  (* := Eval vm_compute in E (LPS K2) m2. *)
(* Compute (unsigned R2). *)
  := repr 7658472904867309063571217052635109255379801510905613595857305293529362418199099426065724044636076888638418328348863520120710390549386502509784080181981730.

(* Пусть выше найденные результаты --- R1 и R2. Тогда:
  h2 = R1 ⊕ R2 ⊕ m1 ⊕ m2 ⊕ h1
*)
Definition h2 : V512
  := R1
  ⊕  R2
  ⊕  m1
  ⊕  m2
  ⊕  h1.
(* Остается вычислить N1 и N2
   N1 = K1 ⊕ h1 = 0 ⊕ 0 = 0
   N2 = K2 ⊕ h2 --- вычислим ниже
*)

Definition N1 : V512
  := K1 ⊕ h1.

Definition N2 : V512
  := K2 ⊕ h2.

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  exists N1. exists N2.
  exists (h1, m1). exists (h2, m2).
  split.
  - intro H.
    apply (f_equal snd) in H.
    apply (f_equal snd) in H.
    discriminate H.
  - (* За редукцию и vm_compute спасибо Claude. *)
    (* Сам я пробовал только vm_compute, с ним проверка
       занимала более 5 минут на моей машине. *)
    cbv beta iota delta [g xor]; apply (f_equal repr).
    vm_compute. reflexivity.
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

(* Откуда вообще могут быть коллизии? Пусть два хеша совпали.

  Тогда коллизия могла возникнуть в одном из двух вызовов функции
  сжатия при финализации вычисления хеша. Если это не так, то в начале
  финализации входные состояния уже были одинаковыми.
  Из этого следует, что N1 = N2 = N, т.е. длина сообщений одинакова,
  и что, начиная с какого-то шага, состояния хеш-функции совпадают. При
  этом h1 и h2 вычисляются применением функции g, поэтому из их
  совпадения можно получить коллизию функции сжатия.

  Искать коллизию будем так: проверим, не возникла ли коллизия при финализации.
  Если да, то вернём её. Иначе найдём последний блок, до обработки которого
  состояния различались, и восстановим коллизию из него.

  Если же такового не нашлось, это значит, что M1=M2, т.е. сообщения совпадают.
*)

Lemma V512_unsigned_eq : forall (x y : V512), unsigned x = unsigned y -> x = y.
Proof.
  intros x y H. destruct x as [x Hx]. destruct y as [y Hy]. simpl in H.
  subst y.
  (* Доказательства `a < b` — это доказательства равенства
     `(a ?= b) = Lt`, а равенство на `comparison` разрешимо,
     поэтому такие доказательства единственны (UIP). *)
  assert (Hirrel : forall (a b : Z) (p q : a < b), p = q).
  { intros a b p q. apply Eqdep_dec.UIP_dec. decide equality. }
  destruct Hx as [Hx1 Hx2]; destruct Hy as [Hy1 Hy2].
  rewrite (Hirrel _ _ Hx1 Hy1), (Hirrel _ _ Hx2 Hy2). reflexivity.
Qed.

Definition V512_dec_eq : forall (x y : V512), (x = y) + (not (x = y)).
Proof.
  intros x y. destruct x as [x Hx]; destruct y as [y Hy].
  destruct (Z.eq_dec x y).
  - left. apply V512_unsigned_eq. simpl. exact e.
  - right. intros H. apply n. injection H. intros Heq. exact Heq.
Defined.

Definition V512_pair_dec_eq : forall (x y : V512 * V512), (x = y) + (not (x = y)).
Proof.
  intros x y. destruct x as [x1 x2]. destruct y as [y1 y2].
  destruct (V512_dec_eq x1 y1); destruct (V512_dec_eq x2 y2);
  subst; try (right; congruence). left; congruence.
Defined.

Definition H512_state_dec_eq : forall (st1 st2 : H512_state), (st1 = st2) + (not (st1 = st2)).
Proof.
  intros st1 st2. destruct st1 as [h1 N1 Sigma1]. destruct st2 as [h2 N2 Sigma2].
  destruct (V512_dec_eq h1 h2); destruct (V512_dec_eq N1 N2); destruct (V512_dec_eq Sigma1 Sigma2);
  subst; try (right; congruence). left; congruence.
Defined.

Definition try_collision_final (st1 st2 : H512_state) : option (V512 * (V512 * V512) * (V512 * V512))
  := let inner1 := g (repr 0) (h st1, N st1) in
     let inner2 := g (repr 0) (h st2, N st2) in
     match V512_pair_dec_eq (inner1, Sigma st1) (inner2, Sigma st2) with
     | inr _ => Some (repr 0, (inner1, Sigma st1), (inner2, Sigma st2))
     | inl _ =>
        match V512_pair_dec_eq (h st1, N st1) (h st2, N st2) with
        | inr _ => Some (repr 0, (h st1, N st1), (h st2, N st2))
        | inl _ => None
        end
      end.

Fixpoint try_find_block (st1 st2 : H512_state) (M1 M2 : list H512_block) : option (V512 * (V512 * V512) * (V512 * V512))
  := match M1 , M2 with
     | m1 :: M1' , m2 :: M2' =>
       match try_find_block (H512_round st1 m1) (H512_round st2 m2) M1' M2' with
       | Some c => Some c
       | None   =>
          match V512_pair_dec_eq (h st1, m m1) (h st2, m m2) with
          | inl _ => None
          | inr _ => Some (N st1, (h st1, m m1), (h st2, m m2))
          end
        end
     | _ , _ => None
     end.

Definition find_collision' (M1 M2 : list H512_block) : option (V512 * (V512 * V512) * (V512 * V512))
  := let fin_st1 := H512_rounds H512_initial M1 in
     let fin_st2 := H512_rounds H512_initial M2 in
         match try_collision_final fin_st1 fin_st2 with
         | Some c => Some c
         | None => try_find_block H512_initial H512_initial M1 M2
         end.

Definition find_collision (M₁ M₂ : list bool) :
  V512 * (V512 * V512) * (V512 * V512)
  := match find_collision' (split_blocks M₁) (split_blocks M₂) with
     | Some c => c
     | None => (repr 0, (repr 0, repr 0), (repr 0, repr 0))
     end.

(** **  Задание 3

     Докажите корректность фукции `find_collision`.
     Это даёт доказательство условной устойчивости к коллизиям функции `H512`:
     если `g` устойчива к коллизиям, то и `H512` тоже. *)

Definition equal_length (M1 M2 : list H512_block) : Prop
  := Forall2 (fun b1 b2 => l b1 = l b2) M1 M2.

Lemma add_cancel_right (x y z : V512) : x ⊞ y = z ⊞ y -> x = z.
Proof.
  intros Heq. destruct x as [x Hx]. destruct y as [y Hy]. destruct z as [z Hz].
  unfold "⊞" in Heq. simpl in Heq.
  apply V512_unsigned_eq. simpl.
  apply (f_equal unsigned) in Heq. simpl in Heq.
  apply (f_equal (fun t => (t - y) mod modulus)) in Heq.
  rewrite Zminus_mod_idemp_l in Heq. rewrite Zminus_mod_idemp_l in Heq.
  rewrite Z.add_simpl_r in Heq. rewrite Z.add_simpl_r in Heq.
  rewrite Z.mod_small in Heq. 2:{ lia. }
  rewrite Z.mod_small in Heq. 2:{ lia. }
  exact Heq.
Qed.

Opaque V512_pair_dec_eq.

(* Либо коллизия, либо состояние и данные совпадают *)
Lemma try_find_block_spec : forall M1 M2 st1 st2,
  equal_length M1 M2 ->
  N st1 = N st2 ->
  H512_rounds st1 M1 = H512_rounds st2 M2 ->
  match try_find_block st1 st2 M1 M2 with
  | Some (N', s1, s2) => collision (g N') s1 s2
  | None => st1 = st2 /\ M1 = M2
  end.
Proof.
  induction M1 as [|m1 M1 IH]; intros; inversion H; subst; simpl in *.
  - easy.
  - rename l' into M2; rename y into m2.
    assert (HN_round : N (H512_round st1 m1) = N (H512_round st2 m2)).
    1:{ simpl. congruence. }
    specialize (IH M2 _ _ H6 HN_round H1).
    destruct (try_find_block (H512_round st1 m1) (H512_round st2 m2) M1 M2); try easy.

    destruct IH as [IH1 IH2].
    destruct (V512_pair_dec_eq (h st1, m m1) (h st2, m m2)).
    + inversion e. split.
      * destruct st1, st2. simpl in *. subst.
        unfold H512_round in IH1; apply (f_equal Sigma) in IH1; simpl in IH1.
        rewrite H5 in IH1. apply add_cancel_right in IH1. rewrite IH1. reflexivity.
      * rewrite IH2. destruct m1. destruct m2. simpl in H4, H5. rewrite H4. rewrite H5. reflexivity.
    + unfold collision. split.
      * exact n.
      * unfold H512_round in IH1. apply (f_equal h) in IH1. simpl in IH1.
        rewrite <- H0 in IH1. exact IH1.
Qed.

Lemma H512_state_extensional_eq (st1 st2 : H512_state) :
  h st1 = h st2 -> N st1 = N st2 -> Sigma st1 = Sigma st2 -> st1 = st2.
Proof.
  intros Hh HN HSigma.
  destruct st1; destruct st2; simpl in *.
  subst. reflexivity.
Qed.

Lemma try_collision_final_spec : forall st1 st2,
  H512_finalize st1 = H512_finalize st2 ->
  match try_collision_final st1 st2 with
  | Some (N', s1, s2) => collision (g N') s1 s2
  | None => st1 = st2
  end.
Proof.
  intros st1 st2 Heq.
  unfold try_collision_final.
  destruct (V512_pair_dec_eq).
  - destruct V512_pair_dec_eq.
    + simpl. apply H512_state_extensional_eq;
      inversion e; inversion e0; reflexivity.
    + unfold collision. split.
      * exact n.
      * apply (f_equal fst) in e; unfold fst in e. exact e.
  - unfold collision. split.
    + exact n.
    + exact Heq.
Qed.

Lemma find_collision'_spec : forall M1 M2,
  H512' M1 = H512' M2 ->
  (N (H512_rounds H512_initial M1) = N (H512_rounds H512_initial M2) -> equal_length M1 M2) ->
  match find_collision' M1 M2 with
  | Some (N', s1, s2) => collision (g N') s1 s2
  | None => M1 = M2
  end.
Proof.
  intros M1 M2 Hc Hl. unfold find_collision'.
  unfold H512' in Hc.
  remember (H512_rounds H512_initial M1) as st1.
  remember (H512_rounds H512_initial M2) as st2.
  apply try_collision_final_spec in Hc.
  destruct (try_collision_final st1 st2).
  - exact Hc.
  - destruct st1 as [h1 N1 Sigma1] eqn:Hst1; destruct st2 as [h2 N2 Sigma2] eqn:Hst2.
    pose (try_find_block_spec M1 M2 H512_initial H512_initial) as Hspec.
    injection Hc; intros Hh HN HSigma.
    rewrite <-Heqst1 in Hspec; rewrite <-Heqst2 in Hspec.
    simpl in Hl. specialize (Hl HN).
    specialize (Hspec Hl eq_refl Hc).
    destruct (try_find_block H512_initial H512_initial M1 M2).
    + exact Hspec.
    + destruct Hspec as [_ Hspec]. exact Hspec.
Qed.

(** *** Вспомогательные факты о 512-битных словах *)

Lemma unsigned_repr_mod : ∀ x : Z, unsigned (repr x) = x mod modulus.
Proof. reflexivity. Qed.

Lemma modulus_two_power : modulus = two_power_nat 512.
Proof. unfold modulus. rewrite two_power_nat_equiv. reflexivity. Qed.

Lemma toZ_range : ∀ bs : list bool,
  (length bs <= 512)%nat → 0 <= toZ bs < modulus.
Proof.
  intros bs Hlen. split.
  - apply toZ_nonneg.
  - rewrite modulus_two_power. apply toZ_bound. exact Hlen.
Qed.

(** `toZ` инъективна на списках одинаковой длины. *)
Lemma toZ_injective : ∀ bs1 bs2 : list bool,
  length bs1 = length bs2 → toZ bs1 = toZ bs2 → bs1 = bs2.
Proof.
  induction bs1 as [| b1 bs1 IH]; intros [| b2 bs2] Hlen Hz;
    cbn [length toZ] in Hlen, Hz; try discriminate.
  - reflexivity.
  - assert (Hnn1 := toZ_nonneg bs1); assert (Hnn2 := toZ_nonneg bs2).
    assert (Hb : b1 = b2 ∧ toZ bs1 = toZ bs2).
    { destruct b1; destruct b2; cbn [Z.b2z] in Hz;
      solve [ split; [reflexivity | lia] | exfalso; lia ]. }
    destruct Hb as [-> Hz']. f_equal. apply IH.
    + lia.
    + exact Hz'.
Qed.

(** Поэтому и `toV` инъективна на коротких списках одинаковой длины.
    Равенство блоков удобно брать в виде равенства их числовых значений:
    именно такие равенства выдаёт `injection`. *)
Lemma toV_injective : ∀ bs1 bs2 : list bool,
  (length bs1 <= 512)%nat → (length bs2 <= 512)%nat →
  length bs1 = length bs2 →
  unsigned (toV bs1) = unsigned (toV bs2) → bs1 = bs2.
Proof.
  intros bs1 bs2 H1 H2 Hlen Hv.
  apply toZ_injective.
  - exact Hlen.
  - unfold toV in Hv.
    rewrite !unsigned_repr in Hv by (apply toZ_range; assumption).
    exact Hv.
Qed.

(** *** Суммарная длина блоков *)

Fixpoint total_length (M : list H512_block) : nat
  := match M with
     | []     => O
     | b :: M => (l b + total_length M)%nat
     end.

(** Значение `N` после всех раундов --- это сумма длин блоков по модулю. *)
Lemma N_rounds : ∀ (M : list H512_block) (st : H512_state),
  unsigned (N (H512_rounds st M))
  = (unsigned (N st) + Z.of_nat (total_length M)) mod modulus.
Proof.
  induction M as [| b M IH]; intros st; cbn [H512_rounds total_length].
  - rewrite Z.add_0_r, Z.mod_small by apply unsigned_range. reflexivity.
  - rewrite IH. cbn [N H512_round]. unfold add, of_nat.
    rewrite !unsigned_repr_mod.
    rewrite Zplus_mod_idemp_r, Zplus_mod_idemp_l, Nat2Z.inj_add.
    f_equal. lia.
Qed.

Lemma total_length_split_blocks' : ∀ (k : nat) (M : list bool),
  (512 * k <= length M)%nat → total_length (split_blocks' k M) = length M.
Proof.
  induction k as [| k IH]; intros M Hk; cbn [split_blocks' total_length l].
  - apply Nat.add_0_r.
  - rewrite IH, length_skipn.
    + lia.
    + rewrite length_skipn. lia.
Qed.

Lemma total_length_split_blocks : ∀ M : list bool,
  total_length (split_blocks M) = length M.
Proof.
  intro M. apply total_length_split_blocks', Nat.Div0.mul_div_le.
Qed.

(** *** Задание: равенство длин *)

Lemma split_blocks'_equal_length : ∀ (k : nat) (M1 M2 : list bool),
  length M1 = length M2 → equal_length (split_blocks' k M1) (split_blocks' k M2).
Proof.
  unfold equal_length.
  induction k as [| k IH]; intros M1 M2 Hlen; cbn [split_blocks'].
  - constructor.
    + exact Hlen.
    + constructor.
  - constructor.
    + reflexivity.
    + apply IH. rewrite !length_skipn. lia.
Qed.

Lemma split_blocks_equal_length : forall M1 M2,
  Z.of_nat (length M1) < modulus ->
  Z.of_nat (length M2) < modulus ->
  N (H512_rounds H512_initial (split_blocks M1)) = N (H512_rounds H512_initial (split_blocks M2)) ->
  equal_length (split_blocks M1) (split_blocks M2).
Proof.
  intros M1 M2 Hm1 Hm2 HN.
  assert (Hlen : length M1 = length M2).
  { apply (f_equal unsigned) in HN.
    rewrite !N_rounds, !total_length_split_blocks in HN.
    cbn [N H512_initial] in HN. rewrite !unsigned_repr_mod in HN.
    rewrite Zmod_0_l, !Z.add_0_l in HN.
    rewrite !Z.mod_small in HN by lia.
    apply Nat2Z.inj. exact HN. }
  unfold split_blocks. rewrite <- Hlen.
  apply split_blocks'_equal_length. exact Hlen.
Qed.

(** *** Задание: инъективность *)

Lemma split_blocks'_injective : ∀ (k : nat) (M1 M2 : list bool),
  length M1 = length M2 →
  (512 * k <= length M1 < 512 * k + 512)%nat →
  split_blocks' k M1 = split_blocks' k M2 → M1 = M2.
Proof.
  induction k as [| k IH]; intros M1 M2 Hlen Hk Heq; cbn [split_blocks'] in Heq.
  - injection Heq as Hm _.
    assert (Happ : M1 ++ [true] = M2 ++ [true]).
    { apply toV_injective.
      - rewrite length_app. cbn [length]. lia.
      - rewrite length_app. cbn [length]. lia.
      - rewrite !length_app. cbn [length]. lia.
      - exact Hm. }
    apply app_inv_tail in Happ. exact Happ.
  - injection Heq as Hm Htl.
    assert (Hskip : skipn 512 M1 = skipn 512 M2).
    { apply IH.
      - rewrite !length_skipn. lia.
      - rewrite length_skipn. lia.
      - exact Htl. }
    assert (Hfirst : firstn 512 M1 = firstn 512 M2).
    { apply toV_injective.
      - rewrite length_firstn. lia.
      - rewrite length_firstn. lia.
      - rewrite !length_firstn. lia.
      - exact Hm. }
    rewrite <- (firstn_skipn 512 M1), <- (firstn_skipn 512 M2).
    rewrite Hfirst, Hskip. reflexivity.
Qed.

Lemma split_blocks_injective : forall M1 M2,
  split_blocks M1 = split_blocks M2 -> M1 = M2.
Proof.
  intros M1 M2 Heq.
  assert (Hlen : length M1 = length M2).
  { rewrite <- !total_length_split_blocks. rewrite Heq. reflexivity. }
  unfold split_blocks in Heq. rewrite <- Hlen in Heq.
  apply (split_blocks'_injective (Nat.div (length M1) 512) M1 M2 Hlen).
  - split.
    + apply Nat.Div0.mul_div_le.
    + assert (H := Nat.Div0.div_mod (length M1) 512).
      assert (H2 := Nat.mod_upper_bound (length M1) 512 ltac:(lia)).
      lia.
  - exact Heq.
Qed.

Theorem H512_collision_res : ∀ M₁ M₂ : list bool,
  Z.of_nat (length M₁) < modulus →
  Z.of_nat (length M₂) < modulus →
  collision H512 M₁ M₂ →
  let '(N, s₁, s₂) := find_collision M₁ M₂ in
  collision (g N) s₁ s₂.
Proof.
  intros M1 M2 Hm1 Hm2 Hc.
  unfold collision in Hc. destruct Hc as [Hneq Hc].
  unfold H512 in Hc.
  pose (find_collision'_spec _ _ Hc) as Hcoll.
  specialize (Hcoll (split_blocks_equal_length M1 M2 Hm1 Hm2)).
  unfold find_collision. destruct (find_collision' (split_blocks M1) (split_blocks M2)).
  - exact Hcoll.
  - apply split_blocks_injective in Hcoll. contradiction.
Qed.
