Require Import Task.
From Stdlib Require Import Ascii String List ZArith.
Import ListNotations.
Open Scope Z_scope.

(** Вспомогательные функции перевода hex-строк из ГОСТа в little-endian list bool *)
Definition hex_char_to_bits (c : ascii) : list bool :=
  match c with
  | "0"%char => [false; false; false; false]
  | "1"%char => [false; false; false; true]
  | "2"%char => [false; false; true; false]
  | "3"%char => [false; false; true; true]
  | "4"%char => [false; true; false; false]
  | "5"%char => [false; true; false; true]
  | "6"%char => [false; true; true; false]
  | "7"%char => [false; true; true; true]
  | "8"%char => [true; false; false; false]
  | "9"%char => [true; false; false; true]
  | "a"%char | "A"%char => [true; false; true; false]
  | "b"%char | "B"%char => [true; false; true; true]
  | "c"%char | "C"%char => [true; true; false; false]
  | "d"%char | "D"%char => [true; true; false; true]
  | "e"%char | "E"%char => [true; true; true; false]
  | "f"%char | "F"%char => [true; true; true; true]
  | _ => []
  end.

Definition hex_string_to_bits (s : string) : list bool :=
  rev (flat_map hex_char_to_bits (list_ascii_of_string s)).

Definition M1 : list bool :=
  hex_string_to_bits
    "323130393837363534333231303938373635343332313039383736353433323130393837363534333231303938373635343332313039383736353433323130"%string.

Definition M2 : list bool :=
  hex_string_to_bits
    "fbe2e5f0eee3c820fbeafaebef20fffbf0e1e0f0f520e0ed20e8ece0ebe5f0f2f120fff0eeec20f120faf2fee5e2202ce8f6f3ede220e8e6eee1e8f0f2d1202ce8f0f2e5e220e5d1"%string.

Definition M2_rem : list bool :=
  hex_string_to_bits "fbe2e5f0eee3c820"%string.


(** Тест инициализации: IV512 и stage_1 *)
Module test_stage1.
  Lemma test_IV512 :
    unsigned IV512 = 0.
  Proof. vm_compute. reflexivity. Qed.

  Lemma test_s1 :
    let '(h, N, Σ) := stage_1 IV512 in
    (unsigned h, unsigned N, unsigned Σ) = (0, 0, 0).
  Proof. vm_compute. reflexivity. Qed.
End test_stage1.

(** Тест дополнения последнего блока: padding *)
Module test_padding.
  (** Граничный случай: пустой остаток -> 0^511 || 1 *)
  Lemma test_pad_empty :
    unsigned (toV (padding [])) = 1.
  Proof. vm_compute. reflexivity. Qed.

  (** Пример 1 из ГОСТа (504 бита -> 512 бит) *)
  Lemma test_pad_M1 :
    unsigned (toV (padding M1)) =
    0x01323130393837363534333231303938373635343332313039383736353433323130393837363534333231303938373635343332313039383736353433323130.
  Proof. vm_compute. reflexivity. Qed.

  (** Пример 2 из ГОСТа (остаток 64 бита -> 512 бит) *)
  Lemma test_pad_M2_rem :
    unsigned (toV (padding M2_rem)) =
    0x01fbe2e5f0eee3c820.
  Proof. vm_compute. reflexivity. Qed.
End test_padding.

(** Тест обработки полных блоков: stage_2 *)
Module test_stage2.
  (** Пример 1 (0 полных блоков): состояние не меняется, остаток равен M1 *)
  Lemma test_s2_M1 :
    let '(h1, N1, S1) := stage_1 IV512 in
    let '(h2, N2, S2, rem) := stage_2 (Nat.div (length M1) 512%nat) h1 N1 S1 M1 in
    (unsigned h2, unsigned N2, unsigned S2, rem) = (0, 0, 0, M1).
  Proof. vm_compute. reflexivity. Qed.

  (** Пример 2 (1 полный блок + остаток 64 бита) *)
  Lemma test_s2_M2 :
    let '(h1, N1, S1) := stage_1 IV512 in
    let '(h2, N2, S2, rem) := stage_2 (Nat.div (length M2) 512%nat) h1 N1 S1 M2 in
    (unsigned h2, unsigned N2, unsigned S2, rem) =
    (0xcd7f602312faa465e3bb4ccd9795395de2914e938f10f8e127b7ac459b0c517b98ef779ef7c7a46aa7843b8889731f482e5d221e8e2cea852e816cdac407c7af,
     0x200,
     0xfbeafaebef20fffbf0e1e0f0f520e0ed20e8ece0ebe5f0f2f120fff0eeec20f120faf2fee5e2202ce8f6f3ede220e8e6eee1e8f0f2d1202ce8f0f2e5e220e5d1,
     M2_rem).
  Proof. vm_compute. reflexivity. Qed.
End test_stage2.


(** Тест финализации: stage_3 *)
Module test_stage3.
  (** Пример 1 из ГОСТа *)
  Lemma test_s3_M1 :
    let '(h1, N1, S1) := stage_1 IV512 in
    unsigned (stage_3 h1 N1 S1 M1) =
    0x486f64c1917879417fef082b3381a4e211c324f074654c38823a7b76f830ad00fa1fbae42b1285c0352f227524bc9ab16254288dd6863dccd5b9f54a1ad0541b.
  Proof. vm_compute. reflexivity. Qed.

  (** Пример 2 из ГОСТа *)
  Lemma test_s3_M2 :
    let '(h1, N1, S1) := stage_1 IV512 in
    let '(h2, N2, S2, rem) := stage_2 (Nat.div (length M2) 512%nat) h1 N1 S1 M2 in
    unsigned (stage_3 h2 N2 S2 rem) =
    0x28fbc9bada033b1460642bdcddb90c3fb3e56c497ccd0f62b8a2ad4935e85f037613966de4ee00531ae60f3b5a47f8dae06915d5f2f194996fcabf2622e6881e.
  Proof. vm_compute. reflexivity. Qed.
End test_stage3.


(** Сквозной тест всей функции хэширования: H512 *)
Module test_h512.
  (** Пример 1 из ГОСТа (504 бита) *)
  Lemma test_H512_M1 :
    unsigned (H512 M1) =
    0x486f64c1917879417fef082b3381a4e211c324f074654c38823a7b76f830ad00fa1fbae42b1285c0352f227524bc9ab16254288dd6863dccd5b9f54a1ad0541b.
  Proof. vm_compute. reflexivity. Qed.

  (** Пример 2 из ГОСТа (576 бит) *)
  Lemma test_H512_M2 :
    unsigned (H512 M2) =
    0x28fbc9bada033b1460642bdcddb90c3fb3e56c497ccd0f62b8a2ad4935e85f037613966de4ee00531ae60f3b5a47f8dae06915d5f2f194996fcabf2622e6881e.
  Proof. vm_compute. reflexivity. Qed.
End test_h512.