Require Import Task.
From Stdlib Require Import List Utf8.
Import ListNotations.

(** В развёрнутом списке сначала идут нули дополнения, затем маркер. *)
Fixpoint after_marker (bits : list bool) : list bool :=
  match bits with
  | [] => []
  | true :: rest => rest
  | false :: rest => after_marker rest
  end.

Definition unpad bits := rev (after_marker (rev bits)).

Lemma skip_zeros : ∀ k bits,
  after_marker (repeat false k ++ true :: bits) = bits.
Proof. induction k; intros; cbn; auto. Qed.

Theorem padding_roundtrip : ∀ M, unpad (pad M) = M.
Proof.
  intro M. unfold unpad, pad.
  rewrite rev_app_distr. cbn [rev].
  rewrite rev_repeat, <- app_assoc. cbn [app].
  rewrite skip_zeros. apply rev_involutive.
Qed.

Theorem padding_injective : ∀ M L, pad M = pad L → M = L.
Proof.
  intros M L E. apply (f_equal unpad) in E.
  now rewrite !padding_roundtrip in E.
Qed.
