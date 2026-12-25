Require Import Streebog Task.

From Stdlib Require Import Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlZBigInt.
From Stdlib Require Import ExtrOcamlNatInt.
From Stdlib Require Import NArith.

Extraction Language OCaml.

Extract Constant N.lxor => "Z.logxor".
Extract Constant N.land => "Z.logand".
Extract Constant N.lor  => "Z.logor".

Cd "extracted".

Separate Extraction H512.
