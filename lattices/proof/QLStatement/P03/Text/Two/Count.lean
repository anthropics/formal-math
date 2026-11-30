/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.P03.Text.Two.SivpQuantum

/-! TRUSTED. Paper 3, proof of Lemma 18.8: the algorithm of Theorem B with one decoder; its unitary implementation. -/

public section

namespace QL.P03

open P02 QL.Common

/-- The input `(B, 2^t)` has a rank between `1` and `n` and takes at most `bits` bits. -/
@[expose] def TransQ.Within (n bits : ℕ) (x : TransQ) : Prop :=
  (enc x).prefixCode.length ≤ bits ∧ 1 ≤ x.1 ∧ x.1 ≤ n ∧ HasIndependentColumns x.2.1 ∧ 0 < x.2.2

variable [LevelMeans] [Circuits]

/-- The algorithm `ℛ` for `q = 2^l` whose decoder is `𝓤` «with `(B, t)` written into its input register», for
an input of at most `bits` bits; `w` is as in `Lv.decodingAll`. -/
@[expose]
def Lv.forWritten (P : Lv) (k p₀ q l bits : ℕ) (w : TransQ → ℕ) {M O : ℕ} (𝓤 : Socket (bits + M) O) (x : TransQ) :
    Printed (Option (TransA x)) :=
  P.printedBy k p₀ x.2.1 x.2.2 (k * l - P.nb) l (overText (min k x.1) q l (cols x.2.1) x.2.2) fun _ =>
    (P.sampling x.2.1 x.2.2).after fun _ _ _ a o 𝓓 => x.Within P.nb bits ∧ o = (cols x.2.1).length * w x ∧
      ∃ ho : o ≤ O, 𝓓 = (𝓤.fixed fun i => (enc x).prefixCode.getD i false).narrowed a ho

variable [SivpMethods] (C₀ C i : ℕ) (a : LweArgs) (n b : ℕ)

section
variable (bits : ℕ) (w : TransQ → ℕ) {x y M O : ℕ}

/-- The unitary implementation of the decoding algorithm, whose subroutine is the given circuit, for all inputs of at
most `bits` bits. -/
@[expose] def LweArgs.OneDecoder : Construction :=
  (a.lv n).decodingAll a.k a.p a.q (Nat.log 2 a.q) bits (TransQ.Within n bits) w

/-- On every basis of rank `n`, the algorithm of Theorem 18.6 runs the algorithm `ℛ` only on inputs of at most
`bits` bits. -/
@[expose] def LweArgs.Covers : Prop :=
  let g := (a.lv n).factor C; let g' := (a.lv n).factor' C
  ∀ B : RatMatrix n n, HasIndependentColumns B → ∀ x : TransQ,
    (sivpText ⟨n, g, g', some (a.k * Nat.log 2 a.q - n)⟩ i n B).Asked
    (AllowedAnswers.add (S := coinSig) (S' := askSig TransQ TransA) ⊤ fun x o => ∀ y ∈ o, leafCount y ≤ transBd g g' x)
      (Sum.inr x) → x.Within n bits

/-- Theorem 18.6 is applied to the algorithm `ℛ` with the decoder `𝓤`. -/
@[expose] def LweArgs.byDecoder (𝓤 : Socket (bits + M) O) (B : RatMatrix n n) :
    Printed (Option (Fin n → RatVector n)) :=
  let P := a.lv n; let l := Nat.log 2 a.q
  sivpByLevels i (P.factor C) (P.factor' C) (a.k * l - n) (P.forWritten a.k a.p a.q l bits w 𝓤) B

/-- The algorithm of Theorem B for a distinguisher, with the two subroutines `𝓡`, which it calls as `𝓣` and `𝓤`. -/
@[expose] def LweArgs.countText (B : RatMatrix n n) (𝓡 : Universal.Given (x + (bits + M)) (y + O))
    (s : Script (Option (Fin n → RatVector n))) : Prop :=
  ∃ (𝓣 : Socket x y) (𝓤 : Socket (bits + M) O), 𝓡.Joins 𝓣 𝓤 ∧ exactBelow C₀ B (a.byDecoder C i n bits w 𝓤 B) 𝓣 s

end

/-- The algorithm of Theorem B on the basis `B`, as it is carried out in the proof: it writes down one circuit `𝓤` for
all its runs of the algorithm `ℛ`. The bound `bits` is large enough for the runs on every basis. -/
@[expose] def LweArgs.carried (B : RatMatrix n n) : Printed (Option (Fin n → RatVector n)) :=
  exactBelow C₀ B <| a.byTester fun a _ _ 𝓣 s =>
    ∃ (bits : ℕ) (w : TransQ → ℕ) (M O : ℕ) (𝓤 : Socket (bits + M) O) (v : BinaryTree),
      a.Covers C i n bits ∧ (a.OneDecoder n bits w).writtenIn v (Universal.OnFixed ·.steps) 𝓣 𝓤 ∧
      ((a.byDecoder C i n bits w 𝓤 B).within fun t => (Alg.step [18, 8, 1] v).bind fun _ => t) 𝓣 s

/-- For a distinguisher `𝓣`. The variant of Fact 2.2 is applied to the decoding algorithm, which gives `𝓤` (it is not
called in the ranks below `C₀`), and to the whole algorithm with the subroutines `𝓣` and `𝓤`. -/
@[expose] def LweArgs.countTest : Construction := fun _ _ 𝓣 a' _ 𝓢 =>
  ∃ (bits : ℕ) (w : TransQ → ℕ) (M O : ℕ) (𝓤 : Socket (bits + M) O),
    (C₀ ≤ n → a.OneDecoder n bits w 𝓣 𝓤) ∧ b ≤ a' ∧
    Universal.Implements (fun B : {B : RatMatrix n n // HasIndependentColumns B ∧ (bitsOf B).length ≤ b} => bitsOf B.1)
      (fun _ => reading)
      (fun B => a.countText C₀ C i n bits w B.1) (.pair 𝓣 𝓤) 𝓢

/-- The implementation for inputs of size at most `b`: «for a solver let `𝒯` be the unitary implementation of the
distinguisher of Lemma 3.3». -/
@[expose] def LweArgs.counted : Construction :=
  if a.solver then fun _ _ 𝓥 _ _ 𝓢 => ∃ (a' o' : ℕ) (𝓣 : Socket a' o'),
    a.testerOf 𝓥 𝓣 ∧ countTest C₀ C i a.tester n b 𝓣 𝓢
  else countTest C₀ C i a n b

end QL.P03
