From Stdlib Require Import List NArith Arith.PeanoNat Logic.Eqdep_dec.
From mathcomp Require Import fintype all_ssreflect ssrnat seq.
From HB Require Import structures.

(** ** 512-битные значения и операции *)

Open Scope N_scope.

Definition modulus : N := 2 ^ 512.
Definition modulus_nat := N.to_nat modulus.
Definition V512 := {x : N | N.lt x modulus}.

(* Definition V512 := ordinal modulus. *)

Definition unsigned (x : V512) : N := proj1_sig x.

Lemma modulus_neq_0 : modulus <> 0.
Proof. by []. Qed.
Lemma modulus_pos : modulus > 0.
Proof. by []. Qed.
Lemma modulus_gt1 : modulus > 1.
Proof. by []. Qed.

Lemma modulus_unfold : modulus = 2 ^ 512.
Proof. by []. Qed.

Definition repr (x : N) : V512 := exist _ (N.modulo x modulus) (N.mod_lt x modulus modulus_neq_0).


Definition zero : V512 := repr 0.

Definition add (x y : V512) : V512 := repr (unsigned x + unsigned y).
Definition xor (x y : V512) : V512 := repr (N.lxor (unsigned x) (unsigned y)).

Infix "⊞" := add (at level 40, left associativity).
Infix "⊕" := xor (at level 50, left associativity).

(** ** Кодирование сообщений и чисел *)

Fixpoint toZ (bs : list bool) : N :=
  match bs with
  | [::]      => 0
  | b :: bs => if b then N.succ_double (toZ bs) else N.double (toZ bs) (* N.b2n b + 2 * toZ bs *)
  end.

Definition toV (bs : list bool) : V512 := repr (toZ bs).
Definition of_nat (n : N) : V512 := repr n.

(** ** Разбиение на части и обратная сборка *)

Fixpoint Zsplit (k width : nat) (x : N) : seq N :=
  match k with
  | O   => [::]
  | S k => N.modulo x (2 ^ N.of_nat width) ::
           Zsplit k width (N.shiftr x (N.of_nat width))
  end.

Fixpoint Zjoin (width : nat) (xs : list N) : N :=
  match xs with
  | [::]      => 0
  | x :: xs => N.lor x (N.shiftl (Zjoin width xs) (N.of_nat width))
  end.

Definition with_chunks (k : nat) (f : list N -> list N) (x : V512) : V512 :=
  let width := Nat.div 512 k in
  repr (Zjoin width (f (Zsplit k width (unsigned x)))).

(** ** Константы преобразований *)

Definition pi' : seq N :=
  [ :: 252; 238; 221;  17; 207; 110;  49;  22; 251; 196; 250;
    218;  35; 197;   4;  77; 233; 119; 240; 219; 147;  46;
    153; 186;  23;  54; 241; 187;  20; 205;  95; 193; 249;
     24; 101;  90; 226;  92; 239;  33; 129;  28;  60;  66;
    139;   1; 142;  79;   5; 132;   2; 174; 227; 106; 143;
    160;   6;  11; 237; 152; 127; 212; 211;  31; 235;  52;
     44;  81; 234; 200;  72; 171; 242;  42; 104; 162; 253;
     58; 206; 204; 181; 112;  14;  86;   8;  12; 118;  18;
    191; 114;  19;  71; 156; 183;  93; 135;  21; 161; 150;
     41;  16; 123; 154; 199; 243; 145; 120; 111; 157; 158;
    178; 177;  50; 117;  25;  61; 255;  53; 138; 126; 109;
     84; 198; 128; 195; 189;  13;  87; 223; 245;  36; 169;
     62; 168;  67; 201; 215; 121; 214; 246; 124;  34; 185;
      3; 224;  15; 236; 222; 122; 148; 176; 188; 220; 232;
     40;  80;  78;  51;  10;  74; 167; 151;  96; 115;  30;
      0;  98;  68;  26; 184;  56; 130; 100; 159;  38;  65;
    173;  69;  70; 146;  39;  94;  85;  47; 140; 163; 165;
    125; 105; 213; 149;  59;   7;  88; 179;  64; 134; 172;
     29; 247;  48;  55; 107; 228; 136; 217; 231; 137; 225;
     27; 131;  73;  76;  63; 248; 254; 141;  83; 170; 144;
    202; 216; 133;  97;  32; 113; 103; 164;  45;  43;   9;
     91; 203; 155;  37; 208; 190; 229; 108;  82;  89; 166;
    116; 210; 230; 244; 180; 192; 209; 102; 175; 194;  57;
     75;  99; 182 ].

Definition pi (n : N) : N := List.nth n pi' 0.

Definition tau' : seq N :=
  [:: 0;  8; 16; 24; 32; 40; 48; 56;
    1;  9; 17; 25; 33; 41; 49; 57;
    2; 10; 18; 26; 34; 42; 50; 58;
    3; 11; 19; 27; 35; 43; 51; 59;
    4; 12; 20; 28; 36; 44; 52; 60;
    5; 13; 21; 29; 37; 45; 53; 61;
    6; 14; 22; 30; 38; 46; 54; 62;
    7; 15; 23; 31; 39; 47; 55; 63 ].

Definition tau (n : N) : N := List.nth n tau' 0.

Definition A' : list N :=
  [ :: 0x8e20faa72ba0b470; 0x47107ddd9b505a38; 0xad08b0e0c3282d1c; 0xd8045870ef14980e;
    0x6c022c38f90a4c07; 0x3601161cf205268d; 0x1b8e0b0e798c13c8; 0x83478b07b2468764;
    0xa011d380818e8f40; 0x5086e740ce47c920; 0x2843fd2067adea10; 0x14aff010bdd87508;
    0x0ad97808d06cb404; 0x05e23c0468365a02; 0x8c711e02341b2d01; 0x46b60f011a83988e;
    0x90dab52a387ae76f; 0x486dd4151c3dfdb9; 0x24b86a840e90f0d2; 0x125c354207487869;
    0x092e94218d243cba; 0x8a174a9ec8121e5d; 0x4585254f64090fa0; 0xaccc9ca9328a8950;
    0x9d4df05d5f661451; 0xc0a878a0a1330aa6; 0x60543c50de970553; 0x302a1e286fc58ca7;
    0x18150f14b9ec46dd; 0x0c84890ad27623e0; 0x0642ca05693b9f70; 0x0321658cba93c138;
    0x86275df09ce8aaa8; 0x439da0784e745554; 0xafc0503c273aa42a; 0xd960281e9d1d5215;
    0xe230140fc0802984; 0x71180a8960409a42; 0xb60c05ca30204d21; 0x5b068c651810a89e;
    0x456c34887a3805b9; 0xac361a443d1c8cd2; 0x561b0d22900e4669; 0x2b838811480723ba;
    0x9bcf4486248d9f5d; 0xc3e9224312c8c1a0; 0xeffa11af0964ee50; 0xf97d86d98a327728;
    0xe4fa2054a80b329c; 0x727d102a548b194e; 0x39b008152acb8227; 0x9258048415eb419d;
    0x492c024284fbaec0; 0xaa16012142f35760; 0x550b8e9e21f7a530; 0xa48b474f9ef5dc18;
    0x70a6a56e2440598e; 0x3853dc371220a247; 0x1ca76e95091051ad; 0x0edd37c48a08a6d8;
    0x07e095624504536c; 0x8d70c431ac02a736; 0xc83862965601dd1b; 0x641c314b2b8ee083 ].

Definition A (n : N) : N := List.nth n A' 0.

Definition C' : list N :=
  [::  0xb1085bda1ecadae9ebcb2f81c0657c1f2f6a76432e45d016714eb88d7585c4fc4b7ce09192676901a2422a08a460d31505767436cc744d23dd806559f2a64507;
    0x6fa3b58aa99d2f1a4fe39d460f70b5d7f3feea720a232b9861d55e0f16b501319ab5176b12d699585cb561c2db0aa7ca55dda21bd7cbcd56e679047021b19bb7;
    0xf574dcac2bce2fc70a39fc286a3d843506f15e5f529c1f8bf2ea7514b1297b7bd3e20fe490359eb1c1c93a376062db09c2b6f443867adb31991e96f50aba0ab2;
    0xef1fdfb3e81566d2f948e1a05d71e4dd488e857e335c3c7d9d721cad685e353fa9d72c82ed03d675d8b71333935203be3453eaa193e837f1220cbebc84e3d12e;
    0x4bea6bacad4747999a3f410c6ca923637f151c1f1686104a359e35d7800fffbdbfcd1747253af5a3dfff00b723271a167a56a27ea9ea63f5601758fd7c6cfe57;
    0xae4faeae1d3ad3d96fa4c33b7a3039c02d66c4f95142a46c187f9ab49af08ec6cffaa6b71c9ab7b40af21f66c2bec6b6bf71c57236904f35fa68407a46647d6e;
    0xf4c70e16eeaac5ec51ac86febf240954399ec6c7e6bf87c9d3473e33197a93c90992abc52d822c3706476983284a05043517454ca23c4af38886564d3a14d493;
    0x9b1f5b424d93c9a703e7aa020c6e41414eb7f8719c36de1e89b4443b4ddbc49af4892bcb929b069069d18d2bd1a5c42f36acc2355951a8d9a47f0dd4bf02e71e;
    0x378f5a541631229b944c9ad8ec165fde3a7d3a1b258942243cd955b7e00d0984800a440bdbb2ceb17b2b8a9aa6079c540e38dc92cb1f2a607261445183235adb;
    0xabbedea680056f52382ae548b2e4f3f38941e71cff8a78db1fffe18a1b3361039fe76702af69334b7a1e6c303b7652f43698fad1153bb6c374b4c7fb98459ced;
    0x7bcd9ed0efc889fb3002c6cd635afe94d8fa6bbbebab076120018021148466798a1d71efea48b9caefbacd1d7d476e98dea2594ac06fd85d6bcaa4cd81f32d1b;
    0x378ee767f11631bad21380b00449b17acda43c32bcdf1d77f82012d430219f9b5d80ef9d1891cc86e71da4aa88e12852faf417d5d9b21b9948bc924af11bd720 ].

Definition C (n : nat) : V512 := repr (List.nth n C' 0).

(** ** Преобразования блоков *)

Definition SS : V512 -> V512 :=
  with_chunks 64 (map pi).

Definition p (ns : list N) : list N :=
  map (fun i => List.nth (tau (N.of_nat i)) ns 0) (List.seq 0 (length ns)).

Definition P : V512 -> V512 :=
  with_chunks 64 p.

Definition l (b : N) : N :=
  foldr N.lxor 0 (map (fun i => if N.testbit b (N.of_nat i) then A (N.sub 63 (N.of_nat i)) else 0) (List.seq 0 64)).

Definition L : V512 -> V512 :=
  with_chunks 8 (map l).

Definition LPS (x : V512) : V512 := L (P (SS x)).

(** ** Раундовые функции и функция сжатия *)

Fixpoint K (i : nat) (k : V512) : V512 :=
  match i with
  | O   => k
  | S i => LPS (K i k ⊕ C i)
  end.

Fixpoint e (i : nat) (k m : V512) : V512 :=
  match i with
  | O   => m
  | S i => LPS (K i k ⊕ e i k m)
  end.

Definition E (k m : V512) : V512 :=
  K 12 k ⊕ e 12 k m.

Definition g (N : V512) (p : V512 * V512): V512 := let: (h, m) := p in E (LPS (h ⊕ N)) m ⊕ h ⊕ m.

(** ** Коллизия *)

Definition collision {X Y : eqType} (f : X -> Y) (x y : X) : bool :=
  (x != y) && (f x == f y).

Lemma to_ord_bound (x : V512) :
  ltn (N.to_nat (unsigned x)) modulus_nat.
Proof.
  case: x => value prf.
  apply/ltP.
  rewrite /modulus_nat -Nat.compare_lt_iff -N2Nat.inj_compare.
  exact: prf.
Qed.

Definition to_ord (x : V512) : 'I_modulus_nat :=
  @Ordinal modulus_nat (N.to_nat (proj1_sig x)) (to_ord_bound x).

Local Opaque modulus.

Lemma from_ord_bound (x : 'I_modulus_nat) :
  N.lt (N.of_nat (val x)) modulus.
Proof.
  case: x => value prf.
  rewrite -N.compare_lt_iff N2Nat.inj_compare Nat2N.id.
  rewrite Nat.compare_lt_iff.
  exact: ltP.
Qed.

Definition from_ord (x : 'I_modulus_nat) : V512 :=
  exist _ (N.of_nat (val x)) (from_ord_bound x).


Lemma V512_inj (x y : V512) :
  proj1_sig x = proj1_sig y -> x = y.
Proof.
  apply eq_sig_hprop.
  move=> n p q.
  unfold N.lt in p, q.
  apply UIP_dec.
  decide equality.
Qed.

Lemma to_ordK : cancel to_ord from_ord.
Proof.
  move=> x.
  apply: V512_inj.
  exact (N2Nat.id (proj1_sig x)).
Qed.

Lemma from_ordK : cancel from_ord to_ord.
Proof.
  move=> x.
  apply: val_inj.
  exact (Nat2N.id (val x)).
Qed.

Lemma to_ord_bij : bijective to_ord.
Proof.
  exact: (Bijective to_ordK from_ordK).
Qed.

HB.instance Definition _ :=
  Finite.copy V512 (can_type to_ordK).

Lemma card_V512 : #|{: V512}| = modulus_nat.
Proof.
  rewrite (@bij_eq_card _ _ to_ord to_ord_bij).
  exact: card_ord.
Qed.

Lemma eq_length {a b : nat} :
  ltn a modulus_nat ->
  ltn b modulus_nat ->
  repr (N.of_nat a) = repr (N.of_nat b) ->
  a = b.
Proof.
  move=> ha hb E.
  apply: Nat2N.inj.
  move: (from_ord_bound (@Ordinal modulus_nat a ha))=> ha'.
  move: (from_ord_bound (@Ordinal modulus_nat b hb))=> hb'.
  move: E=> /(f_equal unsigned).
  cbn [unsigned repr proj1_sig].
  by rewrite (N.mod_small _ _ ha') (N.mod_small _ _ hb').
Qed.

Lemma add_repr (a b : N) :
  add (repr a) (repr b) = repr (a + b).
Proof.
  apply: V512_inj.
  exact (esym (N.Div0.add_mod a b modulus)).
Qed.

Lemma last_eq_head_rev {T : Type} (d : T) (s : seq T) : last d s = head d (rev s).
Proof. by case/lastP: s => // s x; rewrite rev_rcons last_rcons. Qed.

Lemma bits_bounded (s : seq bool) : toZ s < 2 ^ N.of_nat (size s).
Proof.
  elim: s => [|b s IH] //.
  have -> : size (b :: s) = (size s).+1 by []. rewrite Nat2N.inj_succ N.pow_succ_r ; first by exact: N.le_0_l.
  have -> : toZ (b :: s) = if b then N.succ_double (toZ s) else N.double (toZ s) by [].
  rewrite N.double_spec.
  case: b ; rewrite -!N.double_spec ; by [exact: N.succ_double_lt IH | exact: N.double_lt_mono IH ].
Qed.

Lemma chunk_eq (s : seq bool) : size s = 512 -> unsigned (toV s) = toZ s.
Proof.
rewrite /unsigned //= => sz.
have H1 : toZ s < modulus ; first last.
by exact: (N.mod_small _ _ _).
move: sz (bits_bounded s)=> ->.
by rewrite modulus_unfold.
Qed.

Lemma toZ_inj (a b : seq bool) : size a = size b -> toZ a = toZ b -> a = b.
Proof.
  elim: a b=> [|x a IH] [|y b] //.
  have Htmp : forall x a, toZ (x :: a) = if x then N.succ_double (toZ a) else N.double (toZ a) by [].
  rewrite (Htmp x a) (Htmp y b).
  move=> [sz] E.
  have Hxy : x = y by move: E; case: x; case: y => //; case: (toZ a); case: (toZ b).
  move: Hxy E=> -> E //=.
  have Hab : toZ a = toZ b by case: y E ; [exact: N.succ_double_inj | exact: N.double_inj].
  by rewrite (IH b sz Hab).
Qed.

Lemma equal_chunks (a b : seq bool) : size a = 512 -> size b = 512 -> toV a = toV b -> a = b.
Proof.
  move=> sa sb E. apply: toZ_inj ; first by rewrite sa sb.
  move: E.
  by rewrite -(chunk_eq _ sa) -(chunk_eq _ sb)=> ->.
Qed.

Local Transparent modulus.
