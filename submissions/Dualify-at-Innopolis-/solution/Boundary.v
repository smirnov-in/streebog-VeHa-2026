Require Import Task Spec.
From Stdlib Require Import List ZArith.
Import ListNotations.
Open Scope Z_scope.

(** Эталоны GNU Nettle 4.0 для пустого входа и 128 нулевых байтов.
    Первый байт сырого дайджеста d[0] младший, d[63] старший.
    Расчёт констант в Python 3:

    import subprocess
    for n in (0, 128):
        d = subprocess.check_output(["nettle-hash", "-a", "streebog512", "--raw"],
                                    input=bytes(n))
        print(hex(int.from_bytes(d, "little")))
*)
Definition nettle_empty_digest : Z :=
  0x8a1a1c4cbf909f8ecb81cd1b5c713abad26a4cac2a5fda3ce86e352855712f36a7f0be98eb6cf51553b507b73a87e97946aebc29859255049f86aa09a25d948e.

Definition nettle_128_zero_bytes_digest : Z :=
  0xc7a5c24b75b35bdf3ebe3781f5ef9e48a0b0a4a4d2bf069c0be301a35605c53d6c9af1c2337729f2721468b2ed5be1ac71292186a57ab809f18c8245b587cf14.

Definition empty_ok := Eval vm_compute in
  Z.eqb (unsigned (H512 [])) nettle_empty_digest.
Example boundary_interop_empty : empty_ok = true.
Proof. reflexivity. Qed.

Definition zeros_1024_ok := Eval vm_compute in
  Z.eqb (unsigned (H512 (repeat false 1024))) nettle_128_zero_bytes_digest.
Example boundary_interop_128_zero_bytes : zeros_1024_ok = true.
Proof. reflexivity. Qed.

(** Полные блоки и дополнение остатка. g не вызывается. *)
Example boundary_1 :
  let '(bs, r) := Spec.blocks [true] in
  (bs, Task.pad r) = ([], [true; true] ++ repeat false 510).
Proof. lazy. reflexivity. Qed.

Example boundary_511 :
  let '(bs, r) := Spec.blocks (repeat false 510 ++ [true]) in
  (bs, Task.pad r) = ([], repeat false 510 ++ [true; true]).
Proof. lazy. reflexivity. Qed.

Example boundary_513 :
  let '(bs, r) := Spec.blocks (repeat false 512 ++ [true]) in
  (bs, Task.pad r) =
    ([repeat false 512], [true; true] ++ repeat false 510).
Proof. lazy. reflexivity. Qed.

Example boundary_1025 :
  let '(bs, r) := Spec.blocks (repeat true 512 ++ repeat false 512 ++ [true]) in
  (bs, Task.pad r) =
    ([repeat true 512; repeat false 512], [true; true] ++ repeat false 510).
Proof. lazy. reflexivity. Qed.

(** Счётчик до и после блока с дополнением. Состояние хеша не вычисляем. *)
Local Opaque g.
Definition counters (M : list bool) :=
  let '(_, n, _, _) := consume (length M) zero zero zero M in
  (unsigned n, unsigned (snd (fst (initial M)))).

Example boundary_counters :
  counters [true] = (0, 1) /\
  counters (repeat false 510 ++ [true]) = (0, 511) /\
  counters (repeat false 512 ++ [true]) = (512, 513) /\
  counters (repeat true 512 ++ repeat false 512 ++ [true]) = (1024, 1025).
Proof. lazy. repeat split. Qed.
