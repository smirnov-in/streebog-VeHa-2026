Require Import Task.
From Stdlib Require Import List ZArith Lia.
Import ListNotations.
Open Scope Z_scope.

Fixpoint bits_of_byte_msb (n : nat) (fuel : nat) : list bool :=
  match fuel with
  | O => []
  | S fuel' => Nat.odd n :: bits_of_byte_msb (Nat.div2 n) fuel'
  end.

Definition bits_of_hex_byte (b : nat) : list bool :=
  rev (bits_of_byte_msb b 8).

Fixpoint bits_of_bytes_msb (bs : list nat) : list bool :=
  match bs with
  | [] => []
  | b :: rest => bits_of_hex_byte b ++ bits_of_bytes_msb rest
  end.

Definition M1 : list bool :=
  rev (bits_of_bytes_msb
    ( [0x32; 0x31; 0x30; 0x39; 0x38; 0x37; 0x36; 0x35;
       0x34; 0x33; 0x32; 0x31; 0x30; 0x39; 0x38; 0x37;
       0x36; 0x35; 0x34; 0x33; 0x32; 0x31; 0x30; 0x39;
       0x38; 0x37; 0x36; 0x35; 0x34; 0x33; 0x32; 0x31;
       0x30; 0x39; 0x38; 0x37; 0x36; 0x35; 0x34; 0x33;
       0x32; 0x31; 0x30; 0x39; 0x38; 0x37; 0x36; 0x35;
       0x34; 0x33; 0x32; 0x31; 0x30; 0x39; 0x38; 0x37;
       0x36; 0x35; 0x34; 0x33; 0x32; 0x31; 0x30] )%nat).

Definition expected : Z :=
  0x486f64c1917879417fef082b3381a4e211c324f074654c38823a7b76f830ad00fa1fbae42b1285c0352f227524bc9ab16254288dd6863dccd5b9f54a1ad0541b.

(** RFC 6986, sections 10.1.1 and 10.2.1. *)
Definition actual_m1 := Eval vm_compute in unsigned (H512 M1).
Example rfc_m1 : actual_m1 = expected.
Proof. reflexivity. Qed.

Definition M2 : list bool :=
  rev (bits_of_bytes_msb
    ([0xfb; 0xe2; 0xe5; 0xf0; 0xee; 0xe3; 0xc8; 0x20;
      0xfb; 0xea; 0xfa; 0xeb; 0xef; 0x20; 0xff; 0xfb;
      0xf0; 0xe1; 0xe0; 0xf0; 0xf5; 0x20; 0xe0; 0xed;
      0x20; 0xe8; 0xec; 0xe0; 0xeb; 0xe5; 0xf0; 0xf2;
      0xf1; 0x20; 0xff; 0xf0; 0xee; 0xec; 0x20; 0xf1;
      0x20; 0xfa; 0xf2; 0xfe; 0xe5; 0xe2; 0x20; 0x2c;
      0xe8; 0xf6; 0xf3; 0xed; 0xe2; 0x20; 0xe8; 0xe6;
      0xee; 0xe1; 0xe8; 0xf0; 0xf2; 0xd1; 0x20; 0x2c;
      0xe8; 0xf0; 0xf2; 0xe5; 0xe2; 0x20; 0xe5; 0xd1])%nat).

Definition actual_m2 := Eval vm_compute in unsigned (H512 M2).
Example rfc_m2 : actual_m2 =
  0x28fbc9bada033b1460642bdcddb90c3fb3e56c497ccd0f62b8a2ad4935e85f037613966de4ee00531ae60f3b5a47f8dae06915d5f2f194996fcabf2622e6881e.
Proof. reflexivity. Qed.

(** Ровно один полный блок: следующий блок содержит только бит дополнения. *)
Example full_block : forall M, length M = 512%nat ->
  H512 M =
    let m := toV M in
    let n := zero ⊞ of_nat 512 in
    let p := toV (true :: repeat false 511) in
    let h := g n (g zero (zero,m),p) in
    g zero (g zero (h,n ⊞ of_nat 0),zero ⊞ m ⊞ p).
Proof.
  intros M Len. unfold H512.
  assert (Step : forall f h n e,
    consume (S f) h n e M =
      consume f (g n (h,toV M)) (n ⊞ of_nat 512) (e ⊞ toV M) []).
  { intros. cbn [consume]. rewrite Len, Nat.leb_refl.
    rewrite firstn_all2, skipn_all2 by lia. reflexivity. }
  rewrite Len, Step. reflexivity.
Qed.

Print Assumptions g_collision.
Print Assumptions H512_collision_res.
