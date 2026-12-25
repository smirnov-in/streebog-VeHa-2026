Require Import Task.
From Stdlib Require Import List ZArith.
Import ListNotations.
Open Scope Z_scope.

Example empty_block :
  unsigned (fst (read_block [])) = 1.
Proof. vm_compute. reflexivity. Qed.

Example short_block :
  unsigned (fst (read_block (repeat false 511))) = 2 ^ 511.
Proof. vm_compute. reflexivity. Qed.

Example full_block :
  unsigned (fst (read_block (repeat false 512))) = 0.
Proof. vm_compute. reflexivity. Qed.

Example over_block :
  snd (read_block (repeat false 512 ++ [true])) = [true].
Proof. vm_compute. reflexivity. Qed.

Example full_block_padding :
  let bits := repeat false 512 in
  let collect := fun n m acc => (unsigned n, unsigned m) :: acc in
  rev (process_blocks collect (Nat.div (length bits) 512) bits zero []) =
    [(0, 0); (512, 1)].
Proof. vm_compute. reflexivity. Qed.

(* RFC 6986, разделы 10.1.1 и 10.2.1 *)
Definition rfc_bits (width : nat) (x : Z) : list bool :=
  map (fun i => Z.testbit x (Z.of_nat i)) (seq 0 width).

Example rfc_6986_m1 :
  unsigned (H512 (rfc_bits 504 0x323130393837363534333231303938373635343332313039383736353433323130393837363534333231303938373635343332313039383736353433323130)) =
  0x486f64c1917879417fef082b3381a4e211c324f074654c38823a7b76f830ad00fa1fbae42b1285c0352f227524bc9ab16254288dd6863dccd5b9f54a1ad0541b.
Proof. vm_compute. reflexivity. Qed.

Example rfc_6986_m2 :
  unsigned (H512 (rfc_bits 576 0xfbe2e5f0eee3c820fbeafaebef20fffbf0e1e0f0f520e0ed20e8ece0ebe5f0f2f120fff0eeec20f120faf2fee5e2202ce8f6f3ede220e8e6eee1e8f0f2d1202ce8f0f2e5e220e5d1)) =
  0x28fbc9bada033b1460642bdcddb90c3fb3e56c497ccd0f62b8a2ad4935e85f037613966de4ee00531ae60f3b5a47f8dae06915d5f2f194996fcabf2622e6881e.
Proof. vm_compute. reflexivity. Qed.
