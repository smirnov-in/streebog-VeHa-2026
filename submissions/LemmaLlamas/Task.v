Require Export Streebog.
From Stdlib Require Import Bool Lia List Logic.Eqdep_dec Utf8 ZArith.

Import ListNotations.
Open Scope Z_scope.

Fixpoint parts (k fuel : nat) (xs : list bool) : list V512 :=
  match fuel, xs with
  | S t, _ :: _ => toV (firstn k xs) :: parts k t (skipn k xs)
  | _, _ => []
  end.

Definition blocks (M : list bool) : list V512 :=
  let xs := M ++ [true] in parts 512 (length xs) xs.

Fixpoint run (bs : list V512) (N h : V512) : V512 :=
  match bs with
  | [] => h
  | m :: ms => run ms (N ⊞ repr 512) (g N (h, m))
  end.

Definition length_input (M : list bool) : V512 * V512 :=
  (run (blocks M) zero zero, of_nat (length M)).

Definition final_input (M : list bool) : V512 * V512 :=
  (g zero (length_input M), fold_left add (blocks M) zero).

Definition H512 (M : list bool) : V512 := g zero (final_input M).

Lemma word_ext (x y : V512) : unsigned x = unsigned y → x = y.
Proof.
  destruct x as [x [xlo xhi]], y as [y [ylo yhi]].
  cbn [unsigned proj1_sig]. intros ->.
  assert (xlo = ylo) by (apply UIP_dec; decide equality).
  assert (xhi = yhi) by (apply UIP_dec; decide equality).
  now subst.
Qed.

Lemma xor_self (h : V512) : h ⊕ h = zero.
Proof. unfold xor. rewrite Z.lxor_nilpotent. reflexivity. Qed.

Lemma compensate (u v t : V512) : u ⊕ zero ⊕ zero = v ⊕ (u ⊕ v ⊕ t) ⊕ t.
Proof.
  apply word_ext. rewrite !unsigned_xor.
  change (unsigned zero) with 0.
  rewrite !Z.lxor_0_r, !Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
  rewrite (Z.lxor_comm (unsigned u)), <- Z.lxor_assoc, Z.lxor_nilpotent.
  now rewrite Z.lxor_0_l.
Qed.

Lemma same_key (h m : V512) : g h (h, m) = E (LPS zero) m ⊕ h ⊕ m.
Proof. unfold g. now rewrite (xor_self h). Qed.

Theorem g_collision : ∃ (N₁ N₂ : V512) (s₁ s₂ : V512 * V512),
  (N₁, s₁) ≠ (N₂, s₂) ∧ g N₁ s₁ = g N₂ s₂.
Proof.
  pose (w := E (LPS zero) zero ⊕ E (LPS zero) (repr 1) ⊕ repr 1).
  exists zero, w, (zero, zero), (w, repr 1).
  split.
  - intro eq.
    apply (f_equal (fun a : V512 * (V512 * V512) => unsigned (snd (snd a)))) in eq.
    change (0 = 1) in eq. discriminate.
  - rewrite (same_key zero zero), (same_key w (repr 1)).
    exact (compensate (E (LPS zero) zero) (E (LPS zero) (repr 1)) (repr 1)).
Qed.

#[local] Opaque g.

Definition word_dec (x y : V512) : {x = y} + {x ≠ y}.
Proof.
  destruct (Z.eq_dec (unsigned x) (unsigned y)) as [e|e].
  - left. now apply word_ext.
  - right. intro H. apply e. now rewrite H.
Defined.

Definition input_dec (a b : V512 * V512) : {a = b} + {a ≠ b}.
Proof. decide equality; apply word_dec. Defined.

Definition witness := (V512 * (V512 * V512) * (V512 * V512))%type.

Definition merged (a b : V512 * V512) (u v : V512) : bool :=
  if input_dec a b then false else if word_dec u v then true else false.

Fixpoint scan (xs ys : list V512) (N h h' : V512)
    (finish : V512 → V512 → witness) : witness :=
  match xs, ys with
  | x :: xt, y :: yt =>
      let a := (h, x) in
      let b := (h', y) in
      let u := g N a in
      let v := g N b in
      if merged a b u v then (N, a, b)
      else scan xt yt (N ⊞ repr 512) u v finish
  | _, _ => finish (run xs N h) (run ys N h')
  end.

Definition conclude (a b : V512 * V512) (xs ys : list V512) : witness :=
  let u := g zero a in
  let v := g zero b in
  if merged a b u v then (zero, a, b)
  else (zero, (u, fold_left add xs zero), (v, fold_left add ys zero)).

Definition find_collision (M₁ M₂ : list bool) :
  V512 * (V512 * V512) * (V512 * V512) :=
  let xs := blocks M₁ in
  let ys := blocks M₂ in
  scan xs ys zero zero zero
    (fun h h' => conclude (h, of_nat (length M₁)) (h', of_nat (length M₂)) xs ys).

Lemma toZ_append xs ys :
  toZ (xs ++ ys) = toZ xs + two_power_nat (length xs) * toZ ys.
Proof.
  induction xs as [|b xs IH].
  - change (toZ ys = 0 + 1 * toZ ys). ring.
  - change (Z.b2z b + 2 * toZ (xs ++ ys) =
            Z.b2z b + 2 * toZ xs + two_power_nat (S (length xs)) * toZ ys).
    rewrite IH, two_power_nat_S. ring.
Qed.

Lemma padded_positive xs : 0 < toZ (xs ++ [true]).
Proof.
  rewrite toZ_append. change (toZ [true]) with 1.
  pose proof (toZ_nonneg xs). pose proof (toZ_bound xs (length xs) (Nat.le_refl _)). lia.
Qed.

Lemma padded_inj xs ys : toZ (xs ++ [true]) = toZ (ys ++ [true]) → xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] eq.
  - reflexivity.
  - change (1 = Z.b2z y + 2 * toZ (ys ++ [true])) in eq.
    pose proof (padded_positive ys). destruct y; cbn [Z.b2z] in eq; lia.
  - change (Z.b2z x + 2 * toZ (xs ++ [true]) = 1) in eq.
    pose proof (padded_positive xs). destruct x; cbn [Z.b2z] in eq; lia.
  - change (Z.b2z x + 2 * toZ (xs ++ [true]) = Z.b2z y + 2 * toZ (ys ++ [true])) in eq.
    destruct x, y; cbn [Z.b2z] in eq; try lia; f_equal; apply IH; lia.
Qed.

Lemma unsigned_toV (xs : list bool) :
  (length xs <= 512)%nat → unsigned (toV xs) = toZ xs.
Proof.
  intro bound. apply unsigned_repr. split.
  - apply toZ_nonneg.
  - pose proof (toZ_bound xs 512 bound) as H.
    rewrite two_power_nat_equiv in H. exact H.
Qed.

Fixpoint unpack (k : nat) (ws : list V512) : Z :=
  match ws with
  | [] => 0
  | w :: rest => unsigned w + two_power_nat k * unpack k rest
  end.

Lemma parts_spec k fuel xs :
  (0 < k <= 512)%nat → (length xs <= fuel)%nat →
  unpack k (parts k fuel xs) = toZ xs ∧
  (length xs <= k * length (parts k fuel xs) < length xs + k)%nat.
Proof.
  revert xs. induction fuel as [|t IH]; intros [|x xs] width budget;
    try (split; [reflexivity|cbn [parts length]; lia]).
  - cbn [length] in budget. lia.
  - specialize (IH (skipn k (x :: xs)) width ltac:(rewrite length_skipn; lia)).
    destruct IH as [value count]. cbn [parts unpack length].
    rewrite unsigned_toV by (eapply Nat.le_trans; [apply firstn_le_length|lia]).
    rewrite value, Nat.mul_succ_r. split.
    + rewrite <- (firstn_skipn k (x :: xs)) at 3. rewrite toZ_append.
      destruct (Nat.le_gt_cases k (length (x :: xs))) as [many|few].
      * now rewrite length_firstn, Nat.min_l.
      * rewrite skipn_all2 by lia. cbn [toZ]. now rewrite !Z.mul_0_r.
    + rewrite length_skipn in count. cbn [length] in count.
      destruct (length (parts k t (skipn k (x :: xs)))); nia.
Qed.

Theorem blocks_inj M₁ M₂ : blocks M₁ = blocks M₂ → M₁ = M₂.
Proof.
  intros eq. apply padded_inj. apply (f_equal (unpack 512)) in eq.
  unfold blocks in eq.
  now rewrite !(fun xs => proj1 (parts_spec 512 _ xs ltac:(lia) (Nat.le_refl _))) in eq.
Qed.

Theorem blocks_length M : length (blocks M) = S (length M / 512)%nat.
Proof.
  pose proof (proj2 (parts_spec 512 _ (M ++ [true]) ltac:(lia) (Nat.le_refl _))) as count.
  fold (blocks M) in count. rewrite length_app in count. cbn [length] in count.
  pose proof (Nat.div_mod (length M) 512 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (length M) 512 ltac:(lia)).
  lia.
Qed.

Lemma length_inj_near (m n : nat) :
  -modulus < Z.of_nat m - Z.of_nat n < modulus →
  of_nat m = of_nat n → m = n.
Proof.
  intros near eq. apply (f_equal unsigned) in eq.
  change (Z.of_nat m mod modulus = Z.of_nat n mod modulus) in eq.
  pose proof (Z.div_mod (Z.of_nat m) modulus ltac:(pose proof modulus_pos; lia)).
  pose proof (Z.div_mod (Z.of_nat n) modulus ltac:(pose proof modulus_pos; lia)).
  destruct (Z.lt_trichotomy (Z.of_nat m / modulus) (Z.of_nat n / modulus))
    as [lt | [same | gt]]; nia.
Qed.

Definition valid (w : witness) : Prop :=
  let '(N, s₁, s₂) := w in collision (g N) s₁ s₂.

Lemma scan_ok (xs ys : list V512) (N h h' : V512) finish :
  ((length xs = length ys → run xs N h = run ys N h' → h = h' ∧ xs = ys) →
    valid (finish (run xs N h) (run ys N h'))) →
  valid (scan xs ys N h h' finish).
Proof.
  revert ys N h h'. induction xs as [|x xs IH]; intros [|y ys] N h h' last.
  - apply last. cbn [run]. intuition.
  - apply last. discriminate.
  - apply last. discriminate.
  - cbn [scan run] in *. unfold merged.
    destruct (input_dec (h, x) (h', y)) as [p|p].
    + injection p as states heads. subst h' y.
      apply IH. intros inv. apply last. intros len eq.
      destruct (inv (Nat.succ_inj _ _ len) eq). split; congruence.
    + destruct (word_dec (g N (h, x)) (g N (h', y))) as [same|diff].
      * split; assumption.
      * apply IH. intros inv. apply last. intros len eq.
        exfalso. apply diff. exact (proj1 (inv (Nat.succ_inj _ _ len) eq)).
Qed.

Theorem H512_collision_res_tags (M₁ M₂ : list bool) :
  (of_nat (length M₁) = of_nat (length M₂) →
   fold_left add (blocks M₁) zero = fold_left add (blocks M₂) zero →
   length M₁ = length M₂) →
  collision H512 M₁ M₂ → valid (find_collision M₁ M₂).
Proof.
  intros tags [distinct equal]. unfold find_collision. apply scan_ok. intros inv.
  change (valid (conclude (length_input M₁) (length_input M₂) (blocks M₁) (blocks M₂))).
  unfold conclude, merged.
  destruct (input_dec (length_input M₁) (length_input M₂)) as [a|diff].
  - split; [|exact equal]. intro e.
    pose proof (tags (f_equal snd a) (f_equal snd e)) as len.
    assert (same : length (blocks M₁) = length (blocks M₂)) by now rewrite !blocks_length, len.
    exact (distinct (blocks_inj _ _ (proj2 (inv same (f_equal fst a))))).
  - destruct (word_dec (g zero (length_input M₁)) (g zero (length_input M₂))) as [eq|neq].
    + split; assumption.
    + split; [|exact equal]. intro e. exact (neq (f_equal fst e)).
Qed.

Theorem H512_collision_res_near (M₁ M₂ : list bool) :
  -modulus < Z.of_nat (length M₁) - Z.of_nat (length M₂) < modulus →
  collision H512 M₁ M₂ → valid (find_collision M₁ M₂).
Proof.
  intros near. apply H512_collision_res_tags. intros eq _.
  now apply length_inj_near.
Qed.

Theorem H512_collision_res : ∀ M₁ M₂ : list bool,
  Z.of_nat (length M₁) < modulus →
  Z.of_nat (length M₂) < modulus →
  collision H512 M₁ M₂ →
  let '(N, s₁, s₂) := find_collision M₁ M₂ in
  collision (g N) s₁ s₂.
Proof.
  intros M₁ M₂ b₁ b₂ collision_hash.
  change (valid (find_collision M₁ M₂)).
  apply H512_collision_res_near; [lia|exact collision_hash].
Qed.

Module Trace.

Definition call := (V512 * (V512 * V512))%type.

Fixpoint data (xs : list V512) (n h : V512) : list call :=
  match xs with
  | [] => []
  | x :: xt => (n, (h, x)) :: data xt (n ⊞ repr 512) (g n (h, x))
  end.

Definition calls M :=
  data (blocks M) zero zero ++ [(zero, length_input M); (zero, final_input M)].

Theorem count M : length (calls M) = (length M / 512 + 3)%nat.
Proof.
  assert (size : ∀ xs n h, length (data xs n h) = length xs).
  { induction xs; intros; [reflexivity|]. cbn [data length]. now rewrite IHxs. }
  unfold calls. rewrite length_app, size, blocks_length. cbn [length]. lia.
Qed.

Definition occurs (left right : list call) (w : witness) :=
  let '(n, a, b) := w in In (n,a) left ∧ In (n,b) right.

Lemma prefix l r l' r' w :
  occurs l r w → occurs (l' ++ l) (r' ++ r) w.
Proof.
  destruct w as [[n a] b]. intros [i j]. split; apply in_or_app; auto.
Qed.

Lemma scan_occurs xs ys n h h' last l r :
  occurs l r (last (run xs n h) (run ys n h')) →
  occurs (data xs n h ++ l) (data ys n h' ++ r) (scan xs ys n h h' last).
Proof.
  revert ys n h h'. induction xs as [|x xs IH]; intros [|y ys] n h h' tail.
  - exact tail.
  - apply (prefix l r [] (data (y :: ys) n h')). exact tail.
  - apply (prefix l r (data (x :: xs) n h) []). exact tail.
  - cbn [data scan run] in *.
    destruct (merged (h, x) (h', y) (g n (h, x)) (g n (h', y))).
    + split; left; reflexivity.
    + specialize (IH ys (n ⊞ repr 512) (g n (h, x)) (g n (h', y)) tail).
      exact (prefix _ _ [(n,(h,x))] [(n,(h',y))] _ IH).
Qed.

Theorem find_collision_occurs M₁ M₂ :
  occurs (calls M₁) (calls M₂) (find_collision M₁ M₂).
Proof.
  unfold calls, find_collision. apply scan_occurs.
  change (occurs [(zero, length_input M₁); (zero, final_input M₁)]
                 [(zero, length_input M₂); (zero, final_input M₂)]
                 (conclude (length_input M₁) (length_input M₂) (blocks M₁) (blocks M₂))).
  unfold conclude.
  destruct (merged (length_input M₁) (length_input M₂)
                   (g zero (length_input M₁)) (g zero (length_input M₂))).
  - split; left; reflexivity.
  - split; right; left; reflexivity.
Qed.

End Trace.

Module Bitstream.

Record state := buffer {
  chaining : V512;
  count : V512;
  checksum : V512;
  used : nat;
  payload : Z
}.

Definition start := buffer zero zero zero 0 0.

Definition push (s : state) (b : bool) : state :=
  let x := payload s + two_power_nat (used s) * Z.b2z b in
  let k := S (used s) in
  if Nat.eqb k 512 then
    buffer (g (count s) (chaining s, repr x))
           (repr (unsigned (count s) + 512))
           (repr (unsigned (checksum s) + x)) 0 0
  else buffer (chaining s) (count s) (checksum s) k x.

Definition feed (s : state) (bits : list bool) := fold_left push bits s.

Definition final_words (s : state) : V512 * V512 * V512 :=
  let x := payload s + two_power_nat (used s) in
  let h := g (count s) (chaining s, repr x) in
  let n := repr (unsigned (count s) + Z.of_nat (used s)) in
  let total := repr (unsigned (checksum s) + x) in
  (h, n, total).

Definition close (s : state) : V512 :=
  let '(hn, total) := final_words s in g zero (g zero hn, total).

Definition bounded s :=
  (used s < 512)%nat ∧ 0 <= payload s < two_power_nat (used s).

Lemma push_bounded s b : bounded s → bounded (push s b).
Proof.
  unfold bounded, push. intros [size range].
  destruct (Nat.eqb (S (used s)) 512) eqn:eq.
  - split; [cbn [used]; lia|]. change (0 <= 0 < 1). lia.
  - apply Nat.eqb_neq in eq. cbn [used payload]. rewrite two_power_nat_S.
    destruct b; cbn [Z.b2z]; lia.
Qed.

Lemma feed_bounded xs s : bounded s → bounded (feed s xs).
Proof.
  revert s. induction xs as [|b xs IH]; intros s bound; [exact bound|].
  apply IH, push_bounded, bound.
Qed.

Theorem padding_fits M :
  let s := feed start M in
  two_power_nat (used s) <= payload s + two_power_nat (used s) < modulus.
Proof.
  assert (init : bounded start) by (change ((0 < 512)%nat ∧ 0 <= 0 < 1); lia).
  destruct (feed_bounded M start init) as [size range].
  assert (up : two_power_nat (S (used (feed start M))) <= modulus).
  { rewrite two_power_nat_equiv. unfold modulus. apply Z.pow_le_mono_r; lia. }
  rewrite two_power_nat_S in up. cbv zeta. lia.
Qed.

Lemma feed_append s xs ys : feed s (xs ++ ys) = feed (feed s xs) ys.
Proof. apply fold_left_app. Qed.

Theorem buffered_bits M : used (feed start M) = (length M mod 512)%nat.
Proof.
  induction M using rev_ind; [reflexivity|].
  rewrite feed_append, length_app. cbn [feed fold_left length]. unfold push.
  rewrite Nat.add_comm, <- Nat.Div0.add_mod_idemp_r.
  change ((1 + length M mod 512)%nat) with (S (length M mod 512)).
  rewrite <- IHM.
  destruct (Nat.eqb (S (used (feed start M))) 512) eqn:eq.
  - apply Nat.eqb_eq in eq. rewrite eq, Nat.Div0.mod_same. reflexivity.
  - apply Nat.eqb_neq in eq. cbn [used].
    rewrite Nat.mod_small; [reflexivity|]. rewrite IHM in *.
    pose proof (Nat.mod_upper_bound (length M) 512 ltac:(lia)). lia.
Qed.

Lemma push_snoc h n sigma xs b :
  push (buffer h n sigma (length xs) (toZ xs)) b =
  let bits := xs ++ [b] in
  let x := toZ bits in
  if Nat.eqb (length bits) 512 then
    buffer (g n (h, repr x)) (repr (unsigned n + 512)) (repr (unsigned sigma + x)) 0 0
  else buffer h n sigma (length bits) x.
Proof.
  cbv zeta. rewrite length_app, Nat.add_comm, toZ_append.
  replace (toZ [b]) with (Z.b2z b) by (destruct b; reflexivity).
  reflexivity.
Qed.

Lemma short h n sigma xs :
  (length xs < 512)%nat →
  feed (buffer h n sigma 0 0) xs = buffer h n sigma (length xs) (toZ xs).
Proof.
  induction xs using rev_ind; [reflexivity|]. intro size.
  rewrite feed_append, IHxs by (rewrite length_app in size; lia).
  cbn [feed fold_left]. rewrite push_snoc. cbv zeta.
  rewrite (proj2 (Nat.eqb_neq (length (xs ++ [x])) 512) ltac:(lia)). reflexivity.
Qed.

Lemma add_repr s x : s ⊞ repr x = repr (unsigned s + x).
Proof.
  apply word_ext.
  change ((unsigned s + x mod modulus) mod modulus = (unsigned s + x) mod modulus).
  apply Z.add_mod_idemp_r. pose proof modulus_pos. lia.
Qed.

Lemma wrap x y : repr (unsigned (repr x) + y) = repr (x+y).
Proof.
  apply word_ext.
  change ((x mod modulus + y) mod modulus = (x+y) mod modulus).
  apply Z.add_mod_idemp_l. pose proof modulus_pos. lia.
Qed.

Lemma full h n sigma xs :
  length xs = 512%nat →
  feed (buffer h n sigma 0 0) xs =
  buffer (g n (h, toV xs)) (repr (unsigned n + 512)) (sigma ⊞ toV xs) 0 0.
Proof.
  induction xs using rev_ind; [discriminate|]. intro size.
  rewrite feed_append, short by (rewrite length_app in size; cbn [length] in size; lia).
  cbn [feed fold_left]. rewrite push_snoc. cbv zeta.
  rewrite size, Nat.eqb_refl. unfold toV. now rewrite add_repr.
Qed.

Lemma empty_parts w fuel : parts w fuel [] = [].
Proof. now destruct fuel. Qed.

Lemma compose w (width : w = 512%nat) fuel xs h n sigma :
  (length xs < fuel)%nat →
  final_words (feed (buffer h n sigma 0 0) xs) =
  let ws := parts w fuel (xs ++ [true]) in
  (run ws n h, repr (unsigned n + Z.of_nat (length xs)), fold_left add ws sigma).
Proof.
  revert xs h n sigma. induction fuel as [|fuel IH]; intros xs h n sigma budget; [lia|].
  assert (unroll : parts w (S fuel) (xs ++ [true]) =
            toV (firstn w (xs ++ [true])) :: parts w fuel (skipn w (xs ++ [true]))).
  { destruct xs; reflexivity. }
  rewrite unroll. cbn [run fold_left].
  destruct (Nat.le_gt_cases w (length xs)) as [many|few].
  - rewrite firstn_app, skipn_app, (proj2 (Nat.sub_0_le _ _) many).
    cbn [firstn skipn]. rewrite app_nil_r.
    rewrite <- (firstn_skipn w xs) at 1. rewrite feed_append, full.
    2: now rewrite length_firstn, Nat.min_l.
    rewrite IH by (rewrite length_skipn; lia).
    rewrite wrap, length_skipn, (add_repr n 512).
    replace (unsigned n + 512 + Z.of_nat (length xs - w))
      with (unsigned n + Z.of_nat (length xs)) by lia. reflexivity.
  - rewrite short by lia.
    rewrite firstn_all2, skipn_all2, empty_parts by (rewrite length_app; cbn [length]; lia).
    cbn [run fold_left]. unfold toV.
    rewrite add_repr, toZ_append.
    change (toZ [true]) with 1. now rewrite Z.mul_1_r.
Qed.

Theorem final_words_exact M :
  final_words (feed start M) = (length_input M, snd (final_input M)).
Proof.
  unfold start. rewrite (compose 512 eq_refl (S (length M))) by lia.
  unfold final_input, length_input, blocks.
  rewrite length_app, (Nat.add_comm (length M) (length [true])). reflexivity.
Qed.

Theorem any_length M : close (feed start M) = H512 M.
Proof. unfold close. now rewrite final_words_exact. Qed.

Theorem any_partition packets :
  close (fold_left feed packets start) = H512 (concat packets).
Proof.
  rewrite <- any_length. generalize start. induction packets as [|p ps IH]; intro s.
  - reflexivity.
  - cbn [concat fold_left]. rewrite feed_append. apply IH.
Qed.

End Bitstream.

Module Boundary.

Definition compression := V512 → V512 * V512 → V512.

Section Parametric.
Variable f : compression.

Fixpoint chain (xs : list V512) (n h : V512) : V512 :=
  match xs with
  | [] => h
  | x :: xt => chain xt (n ⊞ repr 512) (f n (h,x))
  end.

Fixpoint steps (xs : list V512) (n h : V512) : list Trace.call :=
  match xs with
  | [] => []
  | x :: xt => (n,(h,x)) :: steps xt (n ⊞ repr 512) (f n (h,x))
  end.

Definition before_length M := (chain (blocks M) zero zero, of_nat (length M)).
Definition before_sum M := (f zero (before_length M), fold_left add (blocks M) zero).
Definition hash M := f zero (before_sum M).
Definition calls M :=
  steps (blocks M) zero zero ++ [(zero, before_length M); (zero, before_sum M)].

Definition injective_on (log : list Trace.call) :=
  ∀ n a b, In (n,a) log → In (n,b) log → f n a = f n b → a = b.

Definition meet (left right : list Trace.call) :=
  ∃ n a b, In (n,a) left ∧ In (n,b) right ∧ collision (f n) a b.

Lemma chain_or_meet xs ys n h h' :
  length xs = length ys →
  chain xs n h = chain ys n h' →
  (h = h' ∧ xs = ys) ∨ meet (steps xs n h) (steps ys n h').
Proof.
  revert ys n h h'. induction xs as [|x xs IH]; intros [|y ys] n h h' len eq;
    try discriminate.
  - left. split; [exact eq|reflexivity].
  - cbn [chain] in eq. cbn [steps].
    destruct (IH ys (n ⊞ repr 512) (f n (h,x)) (f n (h',y))
                 (Nat.succ_inj _ _ len) eq)
      as [[same tails] | [i [a [b [l [r col]]]]]].
    + destruct (input_dec (h,x) (h',y)) as [inputs|distinct].
      * injection inputs as states heads. left. split; congruence.
      * right. exists n, (h,x), (h',y). split; [now left|].
        split; [now left|]. split; assumption.
    + right. exists i, a, b. split; [now right|]. split; [now right|assumption].
Qed.

Theorem trace_reduction_tags M M' :
  (of_nat (length M) = of_nat (length M') →
   fold_left add (blocks M) zero = fold_left add (blocks M') zero →
   length M = length M') →
  collision hash M M' → meet (calls M) (calls M').
Proof.
  intros tags [distinct equal]. unfold calls.
  destruct (input_dec (before_sum M) (before_sum M')) as [same|diff].
  2: { exists zero, (before_sum M), (before_sum M').
       split; [apply in_or_app; right; now right; left|].
       split; [apply in_or_app; right; now right; left|]. split; assumption. }
  destruct (input_dec (before_length M) (before_length M')) as [ends|diff].
  2: { exists zero, (before_length M), (before_length M').
       split; [apply in_or_app; right; now left|].
       split; [apply in_or_app; right; now left|].
       split; [exact diff|exact (f_equal fst same)]. }
  pose proof (tags (f_equal snd ends) (f_equal snd same)) as len.
  assert (count : length (blocks M) = length (blocks M')) by
    now rewrite !blocks_length, len.
  destruct (chain_or_meet (blocks M) (blocks M') zero zero zero count (f_equal fst ends))
    as [[_ blocks_same] | [i [a [b [l [r col]]]]]].
  - exact (False_rect _ (distinct (blocks_inj M M' blocks_same))).
  - exists i, a, b. split; [now apply in_or_app; left|].
    split; [now apply in_or_app; left|exact col].
Qed.

End Parametric.

Lemma exact_chain xs n h : chain g xs n h = run xs n h.
Proof.
  revert n h. induction xs; intros; [reflexivity|]. cbn [chain run]. apply IHxs.
Qed.

Lemma exact_steps xs n h : steps g xs n h = Trace.data xs n h.
Proof.
  revert n h. induction xs; intros; [reflexivity|]. cbn [steps Trace.data].
  now rewrite IHxs.
Qed.

Theorem exact_instance M : hash g M = H512 M ∧ calls g M = Trace.calls M.
Proof.
  unfold hash, calls, before_sum, before_length. rewrite exact_chain, exact_steps.
  split; reflexivity.
Qed.

Definition toy (_ : V512) (a : V512 * V512) : V512 :=
  repr (2 * unsigned (fst a) + unsigned (snd a)).

Definition one := repr 1.
Definition two := repr 2.

Lemma bits_zero k : toZ (repeat false k) = 0.
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (0 + 2 * toZ (repeat false k) = 0). now rewrite IH.
Qed.

Lemma parts_prefix k fuel q tail :
  (0 < k)%nat → (q < fuel)%nat →
  parts k fuel (repeat false (q*k) ++ tail) =
  repeat zero q ++ parts k (fuel-q) tail.
Proof.
  revert fuel. induction q as [|q IH]; intros [|fuel] width budget; try lia.
  - now rewrite Nat.sub_0_r.
  - rewrite Nat.mul_succ_l, Nat.add_comm, repeat_app, <-app_assoc.
    assert (unroll : ∀ rest, parts k (S fuel) (repeat false k ++ rest) =
        zero :: parts k fuel rest).
    { intro rest.
      assert (step : parts k (S fuel) (repeat false k ++ rest) =
        toV (firstn k (repeat false k ++ rest)) ::
        parts k fuel (skipn k (repeat false k ++ rest))) by (destruct k; [lia|reflexivity]).
      rewrite step.
      rewrite firstn_app, skipn_app, repeat_length, Nat.sub_diag.
      rewrite firstn_all2, skipn_all2 by (rewrite repeat_length; lia).
      cbn [firstn skipn app]. rewrite app_nil_r. unfold toV.
      now rewrite bits_zero. }
    rewrite unroll, IH by lia. reflexivity.
Qed.

Definition zeros q := repeat false (q * 512).

Lemma blocks_zeros q : blocks (zeros q) = repeat zero q ++ [one].
Proof.
  unfold blocks, zeros. rewrite length_app, repeat_length. cbn [length].
  rewrite parts_prefix by lia.
  destruct (q * 512 + 1 - q)%nat as [|fuel] eqn:eq; [lia|].
  destruct fuel; reflexivity.
Qed.

Lemma chain_zeros q n : chain toy (repeat zero q ++ [one]) n zero = one.
Proof.
  revert n. induction q as [|q IH]; intro n; [reflexivity|].
  exact (IH (n ⊞ repr 512)).
Qed.

Lemma sum_zeros q : fold_left add (repeat zero q ++ [one]) zero = one.
Proof. induction q; [reflexivity|exact IHq]. Qed.

Definition seen (a : V512 * V512) :=
  a = (zero, zero) ∨ a = (zero, one) ∨ a = (one, zero) ∨ a = (two, one).

Lemma steps_zeros q n i a :
  In (i,a) (steps toy (repeat zero q ++ [one]) n zero) → seen a.
Proof.
  revert n. induction q as [|q IH]; intro n.
  - intros [eq|[]]. injection eq as _ eq. unfold seen. auto.
  - intros [eq|tail].
    + injection eq as _ eq. unfold seen. auto.
    + exact (IH (n ⊞ repr 512) tail).
Qed.

Lemma seen_injective n a b :
  seen a → seen b → toy n a = toy n b → a = b.
Proof.
  intros [-> | [-> | [-> | ->]]] [-> | [-> | [-> | ->]]] eq;
    try reflexivity; apply (f_equal unsigned) in eq; discriminate.
Qed.

Lemma zero_tag q :
  of_nat (length (zeros q)) = zero →
  hash toy (zeros q) = repr 5 ∧
  ∀ i a, In (i,a) (calls toy (zeros q)) → seen a.
Proof.
  intros eq. unfold hash, calls, before_sum, before_length.
  rewrite eq, blocks_zeros, chain_zeros, sum_zeros. split; [reflexivity|].
  intros i a inlog. apply in_app_or in inlog as [data | [e|[e|[]]]].
  - now apply (steps_zeros q zero i).
  - injection e as _ e. unfold seen. auto.
  - injection e as _ e. subst a. right. right. right. reflexivity.
Qed.

Lemma full_cycle : ∃ q, Z.of_nat (length (zeros q)) = modulus.
Proof.
  exists (Z.to_nat (2^503)). unfold zeros.
  rewrite repeat_length, Nat2Z.inj_mul, Z2Nat.id by (apply Z.pow_nonneg; lia).
  reflexivity.
Qed.

Theorem wrap_obstruction :
  ∃ M, Z.of_nat (length M) = modulus ∧
       collision (hash toy) [] M ∧
       injective_on toy (calls toy [] ++ calls toy M).
Proof.
  destruct full_cycle as [q size]. exists (zeros q). split; [exact size|].
  assert (wrap : of_nat (length (zeros q)) = zero).
  { apply word_ext. change (Z.of_nat (length (zeros q)) mod modulus = 0).
    rewrite size, Z.mod_same; [reflexivity|pose proof modulus_pos; lia]. }
  destruct (zero_tag q wrap) as [digest trace].
  destruct (zero_tag 0%nat eq_refl) as [_ empty].
  assert (only : ∀ i a, In (i,a) (calls toy [] ++ calls toy (zeros q)) → seen a).
  { intros i a member. apply in_app_or in member as [l|r].
    - exact (empty i a l).
    - exact (trace i a r). }
  split.
  - split; [|rewrite digest; reflexivity].
    intro eq. rewrite <-eq in size. cbn [length] in size.
    pose proof modulus_pos. lia.
  - intros i a b l r. exact (seen_injective i a b (only i a l) (only i b r)).
Qed.

Definition guaranteed (bound : Z) :=
  ∀ f M M',
    Z.abs (Z.of_nat (length M) - Z.of_nat (length M')) < bound →
    collision (hash f) M M' → meet f (calls f M) (calls f M').

Theorem sharp_threshold bound : guaranteed bound ↔ bound <= modulus.
Proof.
  split.
  - intros guarantee. destruct (Z.le_gt_cases bound modulus) as [small|large].
    + exact small.
    + destruct wrap_obstruction as [M [size [col inj]]].
      assert (gap : Z.abs (Z.of_nat (length (@nil bool)) - Z.of_nat (length M)) < bound).
      { rewrite size. change (Z.abs (0-modulus) < bound).
        rewrite Z.sub_0_l, Z.abs_opp, Z.abs_eq; [lia|pose proof modulus_pos; lia]. }
      destruct (guarantee toy [] M gap col) as [n [a [b [l [r [diff eq]]]]]].
      exfalso. apply diff. apply (inj n a b); [now apply in_or_app; left|
                                              now apply in_or_app; right|exact eq].
  - intros small f M M' gap. apply trace_reduction_tags. intros eq _.
    apply length_inj_near; [apply Z.abs_lt in gap; lia|exact eq].
Qed.

Module ByLength.

Definition marker r := repr (two_power_nat r).

Lemma marker_nonzero r : (r < 512)%nat → marker r ≠ zero.
Proof.
  intros size eq. apply (f_equal unsigned) in eq. unfold marker in eq.
  assert (bounds : 0 < two_power_nat r < modulus).
  { rewrite two_power_nat_equiv. unfold modulus. split.
    - apply Z.pow_pos_nonneg; lia.
    - apply Z.pow_lt_mono_r; lia. }
  rewrite unsigned_repr in eq by lia. change (unsigned zero) with 0 in eq. lia.
Qed.

Lemma parts_tail r k f : (r < k)%nat →
  parts k (S f) (repeat false r ++ [true]) = [marker r].
Proof.
  intro size.
  assert (step : ∀ bits, bits ≠ [] →
      parts k (S f) bits = toV (firstn k bits) :: parts k f (skipn k bits)).
  { intros [|x xs] nonempty; [contradiction|reflexivity]. }
  rewrite step by (destruct r; discriminate).
  rewrite firstn_all2, skipn_all2, Bitstream.empty_parts by
    (rewrite length_app, repeat_length; cbn [length]; lia).
  unfold toV, marker. rewrite toZ_append, bits_zero, repeat_length.
  change (toZ [true]) with 1. now rewrite Z.mul_1_r.
Qed.

Lemma zeros_blocks n :
  blocks (repeat false n) =
  repeat zero (n/512) ++ [marker (n mod 512)%nat].
Proof.
  pose proof (Nat.div_mod n 512 ltac:(lia)) as count.
  pose proof (Nat.mod_upper_bound n 512 ltac:(lia)) as rem.
  replace n with (n / 512 * 512 + n mod 512)%nat at 1 by lia.
  unfold blocks. rewrite length_app, repeat_length. cbn [length].
  rewrite repeat_app, <-app_assoc, parts_prefix by lia.
  destruct (n / 512 * 512 + n mod 512 + 1 - n / 512)%nat as [|f] eqn:eq;
    [lia|]. now rewrite parts_tail by lia.
Qed.

Lemma same_remainder a b :
  of_nat a = of_nat b → (a mod 512 = b mod 512)%nat.
Proof.
  intros eq. apply (f_equal unsigned) in eq.
  change (Z.of_nat a mod modulus = Z.of_nat b mod modulus) in eq.
  assert (divisor : (Z.of_nat 512 | modulus)) by (exists (2^503); reflexivity).
  apply Nat2Z.inj. rewrite !Nat2Z.inj_mod.
  rewrite <- (Z.mod_mod_divide _ _ _ divisor), eq.
  now rewrite Z.mod_mod_divide.
Qed.

Definition classify (_ : V512) (a : V512 * V512) :=
  let '(h,m) := a in
  if word_dec h zero then (if word_dec m zero then zero else one)
  else repr (unsigned h + 1).

Lemma mark_step n p : p ≠ zero → classify n (zero,p) = one.
Proof.
  intros nz. unfold classify. destruct (word_dec p zero); [contradiction|reflexivity].
Qed.

Definition allowed p tag (a : V512 * V512) :=
  a = (zero,zero) ∨ a = (zero,p) ∨ a = (one,tag) ∨ a = (two,p).

Lemma chain_prefix q p n :
  p ≠ zero → chain classify (repeat zero q ++ [p]) n zero = one.
Proof.
  intro nz. revert n. induction q as [|q IH]; intro n.
  - exact (mark_step n p nz).
  - exact (IH (n ⊞ repr 512)).
Qed.

Lemma steps_prefix q p tag n i a :
  In (i,a) (steps classify (repeat zero q ++ [p]) n zero) → allowed p tag a.
Proof.
  revert n. induction q as [|q IH]; intro n.
  - intros [eq|[]]. injection eq as _ eq. unfold allowed. auto.
  - intros [eq|tail].
    + injection eq as _ eq. unfold allowed. auto.
    + exact (IH (n ⊞ repr 512) tail).
Qed.

Lemma sum_prefix q p : fold_left add (repeat zero q ++ [p]) zero = p.
Proof.
  induction q; [|exact IHq].
  change (repr (0 + unsigned p) = p). rewrite Z.add_0_l.
  apply word_ext. apply unsigned_repr, unsigned_range.
Qed.

Lemma classified n :
  hash classify (repeat false n) = repr 3 ∧
  ∀ i a, In (i,a) (calls classify (repeat false n)) →
    allowed (marker (n mod 512)%nat) (of_nat n) a.
Proof.
  unfold hash, calls, before_sum, before_length.
  rewrite repeat_length, zeros_blocks, chain_prefix, sum_prefix by
    (apply marker_nonzero, Nat.mod_upper_bound; lia).
  split; [reflexivity|]. intros i a member.
  apply in_app_or in member as [data|[eq|[eq|[]]]].
  - exact (steps_prefix _ _ _ _ _ _ data).
  - injection eq as _ eq. unfold allowed. auto.
  - injection eq as _ eq. subst a. right. right. right. reflexivity.
Qed.

Lemma distinct_outputs i p tag a b :
  p ≠ zero → allowed p tag a → allowed p tag b →
  classify i a = classify i b → a = b.
Proof.
  intros nz [-> | [-> | [-> | ->]]] [-> | [-> | [-> | ->]]] eq;
    try reflexivity; rewrite ?(mark_step i p nz) in eq;
    apply (f_equal unsigned) in eq; discriminate.
Qed.

Theorem indistinguishable_zeros a b :
  a ≠ b → of_nat a = of_nat b →
  collision (hash classify) (repeat false a) (repeat false b) ∧
  injective_on classify (calls classify (repeat false a) ++ calls classify (repeat false b)).
Proof.
  intros distinct same.
  destruct (classified a) as [left_hash left_trace].
  destruct (classified b) as [right_hash right_trace].
  assert (only : ∀ i x, In (i,x) (calls classify (repeat false a) ++
                                   calls classify (repeat false b)) →
                         allowed (marker (a mod 512)%nat) (of_nat a) x).
  { intros i x member. apply in_app_or in member as [l|r].
    - exact (left_trace i x l).
    - rewrite (same_remainder a b same), same. exact (right_trace i x r). }
  split.
  - split; [|now rewrite left_hash, right_hash].
    intro eq. apply (f_equal (@length bool)) in eq.
    rewrite !repeat_length in eq. contradiction.
  - intros i x y l r. eapply distinct_outputs; [|exact (only i x l)|exact (only i y r)].
    apply marker_nonzero, Nat.mod_upper_bound. lia.
Qed.

Definition guaranteed_at a b :=
  ∀ f M M', length M = a → length M' = b →
    collision (hash f) M M' → meet f (calls f M) (calls f M').

Theorem exact_lengths a b :
  guaranteed_at a b ↔ a = b ∨ of_nat a ≠ of_nat b.
Proof.
  split.
  - intros guarantee. destruct (Nat.eq_dec a b) as [same|distinct]; [now left|right].
    intro eq. destruct (indistinguishable_zeros a b distinct eq) as [col inj].
    destruct (guarantee classify (repeat false a) (repeat false b)
              (repeat_length _ _) (repeat_length _ _) col)
      as [n [x [y [l [r [diff eqxy]]]]]].
    apply diff. apply (inj n x y); [now apply in_or_app; left|
                                     now apply in_or_app; right|exact eqxy].
  - intros cases f M M' l r. apply trace_reduction_tags.
    rewrite l,r. intros eq _. destruct cases; congruence.
Qed.

End ByLength.

End Boundary.

Module Suffix.
Import Boundary.
#[local] Opaque g.

Definition tag (M : list bool) := of_nat (length M).
Definition front (P : list bool) := parts 512 (length P) P.
Definition total (xs : list V512) := fold_left add xs zero.

Lemma parts_more k a b xs :
  (k > 0)%nat → (length xs <= a)%nat → (length xs <= b)%nat →
  parts k a xs = parts k b xs.
Proof.
  revert b xs. induction a as [|a IH]; intros [|b] [|x xs] pos left right;
    cbn [length] in left,right; try lia; try reflexivity.
  cbn [parts]. f_equal. apply IH; try rewrite length_skipn; cbn [length]; lia.
Qed.

Lemma parts_split k q (P M : list bool) :
  (k > 0)%nat → length P = (q * k)%nat →
  parts k (length (P ++ M)) (P ++ M) =
    parts k (length P) P ++ parts k (length M) M.
Proof.
  revert P. induction q as [|q IH]; intros P pos len.
  - destruct P; [reflexivity|discriminate].
  - rewrite Nat.mul_succ_l in len.
    assert (step : ∀ xs : list bool, (k <= length xs)%nat →
        parts k (length xs) xs =
          toV (firstn k xs) :: parts k (length (skipn k xs)) (skipn k xs)).
    { intros [|x xs] many; cbn [length] in many; [lia|].
      cbn [length parts]. f_equal. apply parts_more;
        rewrite ?length_skipn; cbn [length]; lia. }
    rewrite step by (rewrite length_app; lia).
    rewrite (step P) by lia. rewrite firstn_app, skipn_app.
    rewrite (proj2 (Nat.sub_0_le k (length P)) ltac:(lia)).
    cbn [firstn skipn app]. rewrite app_nil_r. f_equal.
    apply IH; [lia|]. rewrite length_skipn. lia.
Qed.

Lemma split_aligned P M : tag P = zero →
  blocks (P ++ M) = front P ++ blocks M ∧
  (512 * length (front P) = length P)%nat.
Proof.
  intro aligned.
  pose proof (ByLength.same_remainder (length P) 0 aligned) as rem.
  change (length P mod 512 = 0)%nat in rem.
  pose proof (Nat.div_mod (length P) 512 ltac:(lia)) as div.
  split.
  - unfold blocks, front. rewrite <-app_assoc.
    apply (parts_split _ (length P / 512)%nat); lia.
  - pose proof (proj2 (parts_spec 512 _ P ltac:(lia) (Nat.le_refl _))) as size.
    unfold front. lia.
Qed.

Lemma tag_app P M : tag (P ++ M) = tag M ↔ tag P = zero.
Proof.
  unfold tag, of_nat. rewrite length_app, Nat2Z.inj_add.
  split; intro eq.
  - apply word_ext. apply (f_equal unsigned) in eq.
    change ((Z.of_nat (length P) + Z.of_nat (length M)) mod modulus =
      Z.of_nat (length M) mod modulus) in eq.
    change (Z.of_nat (length P) mod modulus = 0).
    replace (Z.of_nat (length P)) with
      (Z.of_nat (length P) + Z.of_nat (length M) - Z.of_nat (length M)) by lia.
    rewrite Zminus_mod, eq, Z.sub_diag. reflexivity.
  - rewrite <- Bitstream.wrap, eq. reflexivity.
Qed.

Lemma total_app xs ys : total (xs ++ ys) = total ys ↔ total xs = zero.
Proof.
  unfold total. rewrite fold_left_app.
  assert (cancel : ∀ a b, fold_left add ys a = fold_left add ys b → a = b).
  { induction ys as [|y ys IH]; intros a b eq; [exact eq|].
    cbn [fold_left] in eq. apply IH in eq.
    apply (f_equal unsigned) in eq.
    change ((unsigned a + unsigned y) mod modulus =
            (unsigned b + unsigned y) mod modulus) in eq.
    apply word_ext.
    rewrite <- (Z.mod_small (unsigned a) modulus (unsigned_range a)),
            <- (Z.mod_small (unsigned b) modulus (unsigned_range b)).
    replace (unsigned a) with (unsigned a + unsigned y - unsigned y) by lia.
    replace (unsigned b) with (unsigned b + unsigned y - unsigned y) by lia.
    rewrite (Zminus_mod (unsigned a + unsigned y) (unsigned y)),
            (Zminus_mod (unsigned b + unsigned y) (unsigned y)), eq. reflexivity. }
  split; [apply cancel|now intros ->].
Qed.

Definition advance (n : V512) (k : nat) := repr (unsigned n + 512 * Z.of_nat k).

Lemma advance_succ n k : advance n (S k) = advance (n ⊞ repr 512) k.
Proof.
  unfold advance. rewrite Bitstream.add_repr, Bitstream.wrap, Nat2Z.inj_succ.
  f_equal. lia.
Qed.

Lemma advance_zero n : advance n O = n.
Proof.
  unfold advance. rewrite Z.mul_0_r, Z.add_0_r.
  apply word_ext, unsigned_repr, unsigned_range.
Qed.

Section Generic.
Variable f : compression.

Lemma chain_steps_app xs ys n h :
  let n' := advance n (length xs) in
  let h' := chain f xs n h in
  chain f (xs ++ ys) n h = chain f ys n' h' ∧
  steps f (xs ++ ys) n h = steps f xs n h ++ steps f ys n' h'.
Proof.
  revert n h. induction xs as [|x xs IH]; intros n h.
  - cbn [length app chain steps]. rewrite advance_zero. split; reflexivity.
  - cbn [length app chain steps]. rewrite advance_succ.
    destruct (IH (n ⊞ repr 512) (f n (h,x))) as [e1 e2].
    split; [exact e1|now rewrite e2].
Qed.

Lemma front_state P M : tag P = zero →
  let h := chain f (front P) zero zero in
  chain f (blocks (P ++ M)) zero zero = chain f (blocks M) zero h ∧
  steps f (blocks (P ++ M)) zero zero =
    steps f (front P) zero zero ++ steps f (blocks M) zero h.
Proof.
  intro aligned. destruct (split_aligned P M aligned) as [split size].
  rewrite split.
  pose proof (chain_steps_app (front P) (blocks M) zero zero) as state.
  cbv zeta in state. unfold advance in state.
  unfold tag, of_nat in aligned. rewrite <-size, Nat2Z.inj_mul in aligned.
  change (repr (512 * Z.of_nat (length (front P))) = zero) in aligned.
  change (unsigned zero) with 0 in state. rewrite Z.add_0_l, aligned in state.
  exact state.
Qed.

Definition certify (w : witness) :=
  let '(n,a,b) := w in collision (f n) a b.

Definition same_tail (l r : list Trace.call) (w : witness) :=
  let '(n,a,b) := w in
  ∃ u v rest, l = u ++ (n,a) :: rest ∧ r = v ++ (n,b) :: rest.

Lemma prepend l r u v w : same_tail l r w → same_tail (u ++ l) (v ++ r) w.
Proof.
  destruct w as [[n a] b]. intros [s [t [rest [-> ->]]]].
  exists (u ++ s), (v ++ t), rest. now rewrite !app_assoc.
Qed.

Lemma observed l r w : same_tail l r w → Trace.occurs l r w.
Proof.
  destruct w as [[n a] b]. intros [s [t [rest [-> ->]]]].
  split; apply in_or_app; right; now left.
Qed.

Definition checked (l r : list Trace.call) (x y : V512) (w : witness) :=
  same_tail l r w ∧ (x = y → certify w).

Definition full (xs : list V512) (n h i s : V512) :=
  let a := (chain f xs n h,i) in
  steps f xs n h ++ [(zero,a); (zero,(f zero a,s))].

Definition output (xs : list V512) (n h i s : V512) :=
  f zero (f zero (chain f xs n h,i),s).

Definition choose (n : V512) (a b : V512 * V512) (later : option witness) :=
  match later with
  | Some w => Some w
  | None => if input_dec a b then None else Some (n,a,b)
  end.

Fixpoint paired (xs ys : list V512) (n h h' i j s t : V512) : option witness :=
  match xs,ys with
  | x::xt,y::yt =>
      let a := (h,x) in let b := (h',y) in
      choose n a b (paired xt yt (n ⊞ repr 512) (f n a) (f n b) i j s t)
  | _,_ =>
      let a := (h,i) in let b := (h',j) in
      choose zero a b (choose zero (f zero a,s) (f zero b,t) None)
  end.

Lemma paired_same xs n h i s : paired xs xs n h h i i s s = None.
Proof.
  revert n h. induction xs as [|x xs IH]; intros n h; cbn [paired].
  - unfold choose. repeat destruct input_dec; congruence.
  - rewrite IH. unfold choose. destruct input_dec; congruence.
Qed.

Lemma paired_sound xs ys n h h' i j s t : length xs = length ys →
  match paired xs ys n h h' i j s t with
  | Some w => checked (full xs n h i s) (full ys n h' j t)
                       (output xs n h i s) (output ys n h' j t) w
  | None => h = h' ∧ xs = ys ∧ i = j ∧ s = t
  end.
Proof.
  revert ys n h h'. induction xs as [|x xs IH]; intros [|y ys] n h h' len;
    try discriminate.
  - unfold full,output. cbn [steps chain app paired]. unfold choose.
    destruct (input_dec (f zero (h,i),s) (f zero (h',j),t)) as [last|last].
    + destruct (input_dec (h,i) (h',j)) as [first|first].
      * injection last as _ sums. injection first as states tags. auto.
      * split; [|intros _; split; [exact first|exact (f_equal fst last)]].
        exists [], [], [(zero,(f zero (h',j),t))]. now rewrite last.
    + split; [|intro eq; split; assumption].
      exists [(zero,(h,i))], [(zero,(h',j))], []. split; reflexivity.
  - specialize (IH ys (n ⊞ repr 512) (f n (h,x)) (f n (h',y))
                   (Nat.succ_inj _ _ len)).
    cbn [paired]. destruct (paired xs ys (n ⊞ repr 512)
                            (f n (h,x)) (f n (h',y)) i j s t) as [w|].
    + destruct IH as [seen ok]. split; [|exact ok].
      exact (prepend _ _ [(n,(h,x))] [(n,(h',y))] _ seen).
    + destruct IH as [same [tails [tags sums]]].
      unfold choose. destruct (input_dec (h,x) (h',y)) as [eq|diff].
      * injection eq as states heads. split; [exact states|]. split; [congruence|auto].
      * split; [|intros _; split; assumption].
        exists [], [], (full ys (n ⊞ repr 512) (f n (h',y)) j t).
        unfold full. cbn [chain steps app]. now rewrite same, tails, tags, sums.
Qed.

Definition solve (P U V : list bool) :=
  let xs := blocks (P ++ U) in let ys := blocks V in
  let i := tag (P ++ U) in let j := tag V in
  let s := total xs in let t := total ys in
  if word_dec (tag P) zero then
     paired (blocks U) ys zero (chain f (front P) zero zero) zero i j s t
  else
     paired [] [] zero (chain f xs zero zero) (chain f ys zero zero) i j s t.

Definition loop (P : list bool) :=
  tag P = zero ∧ total (front P) = zero ∧ chain f (front P) zero zero = zero.

Lemma solve_sound P U V : length U = length V →
  match solve P U V with
  | Some w => checked (calls f (P ++ U)) (calls f V) (hash f (P ++ U)) (hash f V) w
  | None => U = V ∧ loop P
  end.
Proof.
  intro len. unfold solve. cbv zeta.
  assert (tags : tag (P ++ U) = tag V ↔ tag P = zero).
  { replace (tag V) with (tag U) by (unfold tag; now rewrite len).
    apply tag_app. }
  destruct (word_dec (tag P) zero) as [aligned|bad].
  - assert (count : length (blocks U) = length (blocks V)) by
      now rewrite !blocks_length, len.
    pose proof (paired_sound (blocks U) (blocks V) zero (chain f (front P) zero zero)
                  zero (tag (P ++ U)) (tag V) (total (blocks (P ++ U))) (total (blocks V))
                  count) as ok.
    destruct (paired (blocks U) (blocks V) zero (chain f (front P) zero zero)
               zero (tag (P ++ U)) (tag V) (total (blocks (P ++ U))) (total (blocks V))).
    + destruct (front_state P U aligned) as [state trace].
      unfold hash, calls, before_sum, before_length.
      rewrite state, trace, <-app_assoc. destruct ok as [seen cert].
      split; [|exact cert]. exact (prepend _ _ (steps f (front P) zero zero) [] _ seen).
    + destruct ok as [state [same [_ sums]]]. apply blocks_inj in same. subst V.
      rewrite (proj1 (split_aligned P U aligned)) in sums.
      split; [reflexivity|]. split; [exact aligned|]. split; [now apply total_app in sums|exact state].
  - pose proof (paired_sound [] [] zero (chain f (blocks (P ++ U)) zero zero)
                  (chain f (blocks V) zero zero) (tag (P ++ U)) (tag V)
                  (total (blocks (P ++ U))) (total (blocks V)) eq_refl) as ok.
    destruct (paired [] [] zero (chain f (blocks (P ++ U)) zero zero)
               (chain f (blocks V) zero zero) (tag (P ++ U)) (tag V)
               (total (blocks (P ++ U))) (total (blocks V))).
    + destruct ok as [seen cert]. split; [|exact cert].
      exact (prepend _ _ (steps f (blocks (P ++ U)) zero zero)
               (steps f (blocks V) zero zero) _ seen).
    + destruct ok as [_ [_ [same _]]]. contradiction (bad (proj1 tags same)).
Qed.

Lemma solve_loop P M : loop P → solve P M M = None.
Proof.
  intros [aligned [sum state]]. unfold solve. cbv zeta.
  destruct (word_dec (tag P) zero) as [ok|bad]; [|contradiction].
  rewrite state, (proj2 (tag_app P M) aligned), (proj1 (split_aligned P M aligned)).
  rewrite (proj2 (total_app (front P) (blocks M)) sum). apply paired_same.
Qed.

Lemma replay P M : loop P →
  hash f (P ++ M) = hash f M ∧
  calls f (P ++ M) = steps f (front P) zero zero ++ calls f M.
Proof.
  intros [aligned [sum state]]. destruct (front_state P M aligned) as [ch st].
  rewrite state in ch,st.
  pose proof (proj2 (tag_app P M) aligned) as size.
  pose proof (proj2 (total_app (front P) (blocks M)) sum) as same.
  rewrite <-(proj1 (split_aligned P M aligned)) in same.
  unfold tag in size. unfold total in same.
  unfold hash,calls,before_sum,before_length.
  rewrite size,same,ch,st,app_assoc. split; reflexivity.
Qed.

Definition extends (M N : list bool) :=
  ∃ P, M = P ++ N ∧ loop P.

Definition ordered (M N : list bool) :=
  let d := (length M - length N)%nat in
  solve (firstn d M) (skipn d M) N.

Lemma ordered_sound M N : (length N <= length M)%nat →
  match ordered M N with
  | Some w => checked (calls f M) (calls f N) (hash f M) (hash f N) w
  | None => extends M N
  end.
Proof.
  intros len. unfold ordered. cbv zeta. set (d := (length M - length N)%nat).
  pose proof (solve_sound (firstn d M) (skipn d M) N
                ltac:(rewrite length_skipn; unfold d; lia)) as ok.
  rewrite firstn_skipn in ok.
  destruct (solve (firstn d M) (skipn d M) N); [exact ok|].
  destruct ok as [same looped]. exists (firstn d M). split; [|exact looped].
  rewrite <-same. symmetry. apply firstn_skipn.
Qed.

Lemma ordered_complete M N : extends M N → ordered M N = None.
Proof.
  intros [P [-> looped]]. unfold ordered. cbv zeta.
  rewrite length_app, Nat.add_sub, firstn_app, skipn_app, Nat.sub_diag,
          firstn_all, skipn_all, app_nil_r.
  exact (solve_loop P N looped).
Qed.

Definition flip (w : witness) :=
  let '(n,a,b) := w in (n,b,a).

Definition extract (M N : list bool) :=
  if Nat.leb (length N) (length M) then ordered M N
  else option_map flip (ordered N M).

Lemma flipped l r x y w :
  checked l r x y w → checked r l y x (flip w).
Proof.
  destruct w as [[n a] b]. intros [[u [v [rest [l1 l2]]]] ok].
  split; [exists v,u,rest; auto|].
  intros eq. destruct (ok (eq_sym eq)) as [diff same]. split; congruence.
Qed.

Theorem extract_sound M N :
  match extract M N with
  | Some w => checked (calls f M) (calls f N) (hash f M) (hash f N) w
  | None => extends M N ∨ extends N M
  end.
Proof.
  unfold extract. destruct (Nat.leb_spec (length N) (length M)) as [le|gt].
  - pose proof (ordered_sound M N le). destruct (ordered M N); auto.
  - pose proof (ordered_sound N M ltac:(lia)) as ok.
    destruct (ordered N M); [exact (flipped _ _ _ _ _ ok)|now right].
Qed.

Lemma other_side M N :
  (length M <= length N)%nat → extends M N → M = N.
Proof.
  intros len [P [eq _]]. subst M. rewrite length_app in len.
  destruct P; [reflexivity|cbn [length] in len; lia].
Qed.

Theorem no_witness_iff M N :
  extract M N = None ↔ extends M N ∨ extends N M.
Proof.
  split.
  - intro none. pose proof (extract_sound M N) as result.
    now rewrite none in result.
  - intros [l|r]; unfold extract; destruct (Nat.leb_spec (length N) (length M)) as [le|gt].
    + exact (ordered_complete M N l).
    + pose proof (other_side M N ltac:(lia) l). subst N.
      rewrite ordered_complete by assumption. reflexivity.
    + pose proof (other_side N M le r). subst M. now apply ordered_complete.
    + rewrite ordered_complete by assumption. reflexivity.
Qed.

Theorem exception M N : extract M N = None →
  hash f M = hash f N ∧
  (∃ prefix, calls f M = prefix ++ calls f N ∨ calls f N = prefix ++ calls f M).
Proof.
  intro none. apply no_witness_iff in none.
  destruct none as [[P [-> cycle]]|[P [-> cycle]]].
  - destruct (replay P N cycle). split; [assumption|]. eexists. left. eassumption.
  - destruct (replay P M cycle). split; [now symmetry|]. eexists. right. eassumption.
Qed.

Theorem extract_complete M N : collision (hash f) M N →
  (∃ w, extract M N = Some w ∧ Trace.occurs (calls f M) (calls f N) w ∧ certify w) ↔
  ¬ (extends M N ∨ extends N M).
Proof.
  intros [_ equal]. rewrite <-no_witness_iff.
  pose proof (extract_sound M N) as ok. destruct (extract M N) as [w|].
  - destruct ok as [seen cert]. split; [discriminate|].
    intros _. exists w. split; [reflexivity|]. split; [now apply observed|auto].
  - split; [intros [? [eq _]]; discriminate|tauto].
Qed.

Definition parallel (l r : list Trace.call) :=
  ∃ d n a b, nth_error (rev l) d = Some (n,a) ∧
             nth_error (rev r) d = Some (n,b) ∧ collision (f n) a b.

Lemma at_distance (x : Trace.call) u rest :
  nth_error (rev (u ++ x :: rest)) (length (rev rest)) = Some x.
Proof.
  rewrite rev_app_distr. cbn [rev]. rewrite <-app_assoc.
  rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Lemma tail_parallel l r w : same_tail l r w → certify w → parallel l r.
Proof.
  destruct w as [[n a] b]. intros [u [v [rest [-> ->]]]] cert.
  exists (length (rev rest)), n,a,b.
  split; [apply at_distance|]. split; [apply at_distance|exact cert].
Qed.

Lemma no_parallel l r prefix : l = prefix ++ r ∨ r = prefix ++ l → ¬ parallel l r.
Proof.
  intros same [d [n [a [b [u [v [diff _]]]]]]].
  assert (lbound : (d < length (rev l))%nat) by
    (apply nth_error_Some; congruence).
  assert (rbound : (d < length (rev r))%nat) by
    (apply nth_error_Some; congruence).
  destruct same as [-> | ->].
  - rewrite rev_app_distr, nth_error_app1 in u by exact rbound. congruence.
  - rewrite rev_app_distr, nth_error_app1 in v by exact lbound. congruence.
Qed.

Theorem parallel_iff M N : hash f M = hash f N →
  parallel (calls f M) (calls f N) ↔ ¬ (extends M N ∨ extends N M).
Proof.
  intro equal. rewrite <-no_witness_iff. split.
  - intros has none. destruct (exception M N none) as [_ [prefix same]].
    exact (no_parallel _ _ _ same has).
  - intro some. pose proof (extract_sound M N) as ok.
    destruct (extract M N) as [w|]; [|contradiction].
    destruct ok as [seen cert]. exact (tail_parallel _ _ _ seen (cert equal)).
Qed.

End Generic.

Definition silent (M N : list bool) :=
  ∃ P, P ≠ [] ∧ M = P ++ N ∧ tag P = zero ∧ total (front P) = zero.

Lemma loop_silent f M N : M ≠ N → extends f M N → silent M N.
Proof.
  intros diff [P [eq [aligned [sum _]]]]. exists P. split; [|auto].
  intros nil. subst P. contradiction.
Qed.

Lemma silent_loop M N : silent M N →
  M ≠ N ∧ extends (fun _ _ => zero) M N.
Proof.
  intros [P [proper [eq [aligned sum]]]]. split.
  - intro same. subst M. apply (f_equal (@length bool)) in same.
    rewrite length_app in same. destruct P; [contradiction|cbn [length] in same; lia].
  - exists P. split; [exact eq|]. split; [exact aligned|]. split; [exact sum|].
    assert (all : ∀ xs n, chain (fun _ _ => zero) xs n zero = zero).
    { induction xs; intros; [reflexivity|apply IHxs]. }
    apply all.
Qed.

Theorem exact_messages M N :
  (∀ f, collision (hash f) M N → parallel f (calls f M) (calls f N)) ↔
  ¬ (silent M N ∨ silent N M).
Proof.
  split.
  - intros all either. set (z := (fun _ _ => zero) : compression).
    assert (bad : M ≠ N ∧ (extends z M N ∨ extends z N M)).
    { destruct either as [l|r].
      - destruct (silent_loop M N l). auto.
      - destruct (silent_loop N M r). split; [congruence|auto]. }
    destruct bad as [diff fail].
    apply (proj1 (parallel_iff z M N eq_refl)); [apply all; now split|exact fail].
  - intros good f [diff same]. apply (proj2 (parallel_iff f M N same)).
    intros [l|r]; apply good.
    + left. exact (loop_silent f M N diff l).
    + right. exact (loop_silent f N M (not_eq_sym diff) r).
Qed.

Lemma hidden_prefix M N : silent M N →
  tag M = tag N ∧ total (blocks M) = total (blocks N) ∧ (length N < length M)%nat.
Proof.
  intros [P [proper [-> [aligned sum]]]].
  split; [now apply tag_app|]. split.
  - rewrite (proj1 (split_aligned P N aligned)). now apply total_app.
  - rewrite length_app. destruct P; [contradiction|cbn [length]; lia].
Qed.

Theorem subsumes_tags M N :
  (tag M = tag N → total (blocks M) = total (blocks N) → length M = length N) →
  ¬ (silent M N ∨ silent N M).
Proof.
  intros old [left|right].
  - destruct (hidden_prefix M N left) as [eq [sum lt]]. specialize (old eq sum). lia.
  - destruct (hidden_prefix N M right) as [eq [sum lt]].
    specialize (old (eq_sym eq) (eq_sym sum)). lia.
Qed.

Theorem H512_suffix M N :
  ¬ (silent M N ∨ silent N M) →
  collision H512 M N →
  ∃ w, extract g M N = Some w ∧ Trace.occurs (Trace.calls M) (Trace.calls N) w ∧ valid w.
Proof.
  intros good col.
  destruct (exact_instance M) as [hm cm]. destruct (exact_instance N) as [hn cn].
  assert (hashcol : collision (hash g) M N).
  { unfold collision. rewrite hm,hn. exact col. }
  rewrite <-cm, <-cn.
  change (∃ w, extract g M N = Some w ∧ Trace.occurs (calls g M) (calls g N) w ∧ certify g w).
  apply (proj2 (extract_complete g M N hashcol)).
  apply (proj1 (parallel_iff g M N (proj2 hashcol))).
  exact (proj2 (exact_messages M N) good g hashcol).
Qed.

Theorem H512_exact M N : collision H512 M N →
  (∃ w, extract g M N = Some w ∧ Trace.occurs (Trace.calls M) (Trace.calls N) w ∧ valid w) ↔
  ¬ (extends g M N ∨ extends g N M).
Proof.
  intros [diff eq]. destruct (exact_instance M) as [hm cm].
  destruct (exact_instance N) as [hn cn].
  rewrite <-cm, <-cn. apply (extract_complete g M N).
  split; [exact diff|now rewrite hm,hn].
Qed.

Module Cost.

Section Generic.
Variable f : compression.

Fixpoint record_chain (xs : list V512) (n h : V512) : list Trace.call * V512 :=
  match xs with
  | [] => ([],h)
  | x::xt =>
       let a := (h,x) in
       let '(log,out) := record_chain xt (n ⊞ repr 512) (f n a) in
       ((n,a)::log,out)
  end.

Lemma recorded xs n h :
  record_chain xs n h = (steps f xs n h, chain f xs n h).
Proof.
  revert n h. induction xs; intros; [reflexivity|].
  cbn [record_chain]. now rewrite IHxs.
Qed.

Record report := log {
  left_log : list Trace.call;
  right_log : list Trace.call;
  result : option witness
}.

Definition extend l r x :=
  log (l ++ left_log x) (r ++ right_log x) (result x).

Fixpoint record_pair (xs ys : list V512) (n h h' i j s t : V512) : report :=
  match xs,ys with
  | x::xt,y::yt =>
      let a := (h,x) in let b := (h',y) in
      let later := record_pair xt yt (n ⊞ repr 512) (f n a) (f n b) i j s t in
      log ((n,a)::left_log later) ((n,b)::right_log later) (choose n a b (result later))
  | _,_ =>
      let a := (h,i) in let b := (h',j) in
      let u := f zero a in let v := f zero b in
      log [(zero,a)] [(zero,b)] (choose zero a b (choose zero (u,s) (v,t) None))
  end.

Definition queries (xs : list V512) n h i :=
  steps f xs n h ++ [(zero,(chain f xs n h,i))].

Lemma recorded_pair xs ys n h h' i j s t : length xs = length ys →
  record_pair xs ys n h h' i j s t =
  log (queries xs n h i) (queries ys n h' j) (paired f xs ys n h h' i j s t).
Proof.
  revert ys n h h'. induction xs as [|x xs IH]; intros [|y ys] n h h' len;
    try discriminate; [reflexivity|].
  cbn [record_pair]. rewrite IH by (injection len; auto). reflexivity.
Qed.

Definition audit P U V :=
  let xs := blocks (P ++ U) in let ys := blocks V in
  let i := tag (P ++ U) in let j := tag V in
  let s := total xs in let t := total ys in
  if word_dec (tag P) zero then
     let '(l,h) := record_chain (front P) zero zero in
     extend l [] (record_pair (blocks U) ys zero h zero i j s t)
  else
     let '(l,h) := record_chain xs zero zero in
     let '(r,h') := record_chain ys zero zero in
     extend l r (record_pair [] [] zero h h' i j s t).

Definition asked M := queries (blocks M) zero zero (tag M).

Lemma audited P U V : length U = length V →
  audit P U V = log (asked (P ++ U)) (asked V) (solve f P U V).
Proof.
  intro len. unfold audit, solve. cbv zeta.
  destruct (word_dec (tag P) zero) as [aligned|bad].
  - rewrite recorded, recorded_pair by now rewrite !blocks_length, len.
    unfold extend. cbn [left_log right_log result]. unfold asked, queries.
    destruct (front_state f P U aligned) as [state trace].
    now rewrite trace, state, app_assoc.
  - rewrite !recorded, recorded_pair by reflexivity. reflexivity.
Qed.

Definition ordered_audit M N :=
  let d := (length M - length N)%nat in
  audit (firstn d M) (skipn d M) N.

Lemma audited_order M N : (length N <= length M)%nat →
  ordered_audit M N = log (asked M) (asked N) (ordered f M N).
Proof.
  intro le. unfold ordered_audit. cbv zeta.
  rewrite audited by (rewrite length_skipn; lia).
  now rewrite firstn_skipn.
Qed.

Definition execute M N :=
  if Nat.leb (length N) (length M) then ordered_audit M N
  else let x := ordered_audit N M in
    log (right_log x) (left_log x) (option_map flip (result x)).

Theorem exact_log M N :
  execute M N = log (asked M) (asked N) (extract f M N).
Proof.
  unfold execute, extract. destruct (Nat.leb_spec (length N) (length M));
    rewrite audited_order by lia; reflexivity.
Qed.

Lemma asked_prefix M : calls f M = asked M ++ [(zero,before_sum f M)].
Proof. unfold calls,asked,queries. now rewrite <-app_assoc. Qed.

Lemma cost M : length (asked M) = (length M / 512 + 2)%nat.
Proof.
  assert (size : ∀ xs n h, length (steps f xs n h) = length xs).
  { induction xs; intros; [reflexivity|]. cbn [steps length]. now rewrite IHxs. }
  unfold asked,queries. rewrite length_app,size,blocks_length. cbn [length]. lia.
Qed.

Theorem exact_cost M N :
  length (left_log (execute M N)) = (length M / 512 + 2)%nat ∧
  length (right_log (execute M N)) = (length N / 512 + 2)%nat.
Proof. rewrite exact_log. split; apply cost. Qed.

End Generic.
End Cost.
Module Strict.

Definition token := true :: repeat false 511.
Definition projection (_ : V512) (a : V512 * V512) := snd a.

Lemma projection_hash M : hash projection M = total (blocks M).
Proof. reflexivity. Qed.

Lemma token_blocks M : blocks (token ++ M) = front token ++ blocks M.
Proof.
  unfold blocks,front. rewrite <-app_assoc. apply (parts_split _ 1%nat); [lia|reflexivity].
Qed.

Lemma skip_zeros q s : fold_left add (repeat zero q) s = s.
Proof.
  revert s. induction q as [|q IH]; intro s; [reflexivity|].
  cbn [repeat fold_left]. rewrite IH. unfold add. change (unsigned zero) with 0.
  rewrite Z.add_0_r. apply word_ext, unsigned_repr, unsigned_range.
Qed.

Lemma totals q : total (blocks (token ++ zeros q)) = total (blocks token).
Proof.
  rewrite token_blocks, blocks_zeros.
  assert (shape : blocks token = front token ++ [one]).
  { pose proof (token_blocks []) as eq. now rewrite app_nil_r in eq. }
  rewrite shape. unfold total.
  rewrite (fold_left_app add (front token) (repeat zero q ++ [one])),
          (fold_left_app add (repeat zero q) [one]), skip_zeros, fold_left_app.
  reflexivity.
Qed.

Lemma no_token q P : (0 < q)%nat → token ++ zeros q ≠ P ++ token.
Proof.
  intros positive eq. apply (f_equal (@length bool)) in eq as count.
  rewrite !length_app in count. unfold zeros in count. rewrite repeat_length in count.
  assert (large : (length token <= length P)%nat) by
    (change (512 <= length P)%nat; lia).
  apply (f_equal (skipn (length P))) in eq.
  rewrite !skipn_app, Nat.sub_diag, skipn_all, (skipn_all2 _ large) in eq.
  cbn [app skipn] in eq.
  assert (bad : In true (skipn (length P - length token) (zeros q))) by
    (rewrite eq; now left).
  assert (member : In true (zeros q)).
  { rewrite <-(firstn_skipn (length P - length token) (zeros q)).
    apply in_or_app. now right. }
  unfold zeros in member. apply repeat_spec in member. discriminate.
Qed.

Theorem strict_gain :
  ∃ M N, Z.of_nat (length M) - Z.of_nat (length N) = modulus ∧
         tag M = tag N ∧ total (blocks M) = total (blocks N) ∧
         collision (hash projection) M N ∧
         (∀ f, collision (hash f) M N → parallel f (calls f M) (calls f N)).
Proof.
  destruct full_cycle as [q size].
  assert (positive : (0 < q)%nat).
  { unfold zeros in size. rewrite repeat_length in size. pose proof modulus_pos. lia. }
  assert (different : token ++ zeros q ≠ token) by (exact (no_token q [] positive)).
  exists (token ++ zeros q),token.
  split; [rewrite length_app, Nat2Z.inj_add; lia|].
  split.
  - replace (tag (token ++ zeros q)) with (tag (zeros q ++ token)) by
      (unfold tag; rewrite !length_app, Nat.add_comm; reflexivity).
    apply tag_app. unfold tag,of_nat. rewrite size. apply word_ext.
    change (modulus mod modulus = 0). rewrite Z.mod_same; [reflexivity|pose proof modulus_pos; lia].
  - split; [apply totals|]. split.
    + split; [exact different|rewrite !projection_hash; exact (totals q)].
    + apply exact_messages. intros [[P [_ [eq _]]]|[P [_ [eq _]]]].
      * exact (no_token q P positive eq).
      * apply (f_equal (@length bool)) in eq. rewrite !length_app in eq.
        unfold zeros in eq. rewrite repeat_length in eq. lia.
Qed.
End Strict.
End Suffix.
