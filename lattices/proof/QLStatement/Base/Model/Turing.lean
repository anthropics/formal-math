/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Turing
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Crypto
public import PaperDetails.Common.Tree

/-! TRUSTED. Probabilistic oracle Turing machines (paper 4, Appendix A): a tape of independent uniform random bits,
a tape for queries; a call to the oracle is one step. -/

public section

namespace QL

open Common Cryptography Function

/-- A Turing machine with a tape for input and output (`0`), a tape of random bits (`1`), a tape for queries (`2`) and
`k` further tapes. The verdict `true` is the end; the verdict `false` calls the oracle, after which the machine goes on
in the state `resume`. Statements add that `Q` is finite. -/
structure OracleTuring (k : ℕ) (Q : Type) : Type extends Turing (k + 3) Q Bool where
  resume : Q

namespace OracleTuring

open Turing

variable {k : ℕ} {Q : Type} (M : OracleTuring k Q)

/-- At most `n` steps. A call is one step: the answer replaces the query. The output is `none` if the machine has not
halted. -/
@[expose] noncomputable def play :
    ℕ → Configuration (k + 3) Q Bool → Process (functionInterface BitSequence BitSequence) (Option BitSequence)
  | _, (.inr true, T) => .ret (some (string (T 0)))
  | 0, _ => .ret none
  | n + 1, (.inr false, T) => .ask (string (T 2)) fun a => play n (.inl M.resume, update T 2 (tape a))
  | n + 1, c => play n (M.step c)

/-- The first `τ` steps on the input `x`, with the bits `r` on the random tape. -/
noncomputable abbrev onTape (τ : ℕ) (x r : BitSequence) :
    Process (functionInterface BitSequence BitSequence) (Option BitSequence) :=
  M.play τ (.inl M.start, fun i => tape (tapes x r i))

/-- The same with uniform bits. The steps read no more than `τ` cells of the random tape, so that they do not see where
it ends. -/
@[expose] noncomputable def party (τ : ℕ) (x : BitSequence) :
    Process (functionInterface BitSequence BitSequence) (Option BitSequence) :=
  .draw (coins τ) (M.onTape τ x)

end OracleTuring

/-! ## Oracles on strings -/

/-- An oracle on strings: the law of the answer, given the earlier queries and answers (the latest first). -/
abbrev StringOracle : Type := List (BitSequence × BitSequence) → BitSequence → PMF BitSequence

/-- The oracle answers the query `s` after the exchanges `l`, and the new exchange is added to the list. -/
noncomputable abbrev StringOracle.logging (K : StringOracle) (s : BitSequence) (l : List (BitSequence × BitSequence)) :
    PMF (BitSequence × List (BitSequence × BitSequence)) := (K l s).map fun a => (a, (s, a) :: l)

variable {I γ : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc γ] {k : ℕ} {Q : Type}

/-- Every answer has at most `W` bits and is empty or the string of a tree. -/
abbrev StringOracle.Short (K : StringOracle) (W : ℕ) : Prop :=
  ∀ l s, ∀ a ∈ (K l s).support, a.length ≤ W ∧ (a = [] ∨ ∃ v : BinaryTree, a = bitsOf v)

/-- The answers are short, and the law of the answer to the string of `q` is one of `L q`, as far as answers have at
most `W` bits. -/
structure StringOracle.Obeys (K : StringOracle) (W : ℕ) (L : OracleClass I O) : Prop where
  short : K.Short W
  law : ∀ l q, ∃ μ ∈ L q, ∀ y : O q, bitSize y ≤ W → K l (bitsOf q) (bitsOf y) = μ (some y)

namespace OracleTuring

variable (M : OracleTuring k Q) (τ : ℕ) (x : BitSequence) (W : ℕ)

/-- The law of the output (`none`: the machine has not halted) and of the list of queries and answers. -/
@[expose] noncomputable def law (K : StringOracle) : PMF (Option BitSequence × List (BitSequence × BitSequence)) :=
  (M.party τ x).run K.logging []

/-- Given `x`, the machine halts within `τ` steps for all random bits and all answers of at most `W` bits. With every
oracle of `L`, the law of its output satisfies `Φ`. -/
structure Runs (L : OracleClass I O) (Φ : PMF (Option γ) → Prop) : Prop where
  halts : ¬(M.party τ x).CanReturn (fun _ (a : BitSequence) => a.length ≤ W) none
  output : ∀ K : StringOracle, K.Obeys W L → ∃ μ, Φ μ ∧ ∀ y, (M.law τ x K).map (·.1) (some (bitsOf y)) = μ (some y)

/-- With every oracle of `L`, the machine asks the strings of a list of queries in `E` (the latest first). -/
@[expose] def Asks (L : OracleClass I O) (E : List I → Prop) : Prop :=
  ∀ K : StringOracle, K.Obeys W L → ∀ z ∈ (M.law τ x K).support, ∃ l, z.2.map (·.1) = l.map bitsOf ∧ E l

/-- NON-ADAPTIVE: the random tape determines the list of queries. It is the same in all runs on this tape, whatever the
oracles answer, also if their answers depend on all earlier queries and answers. -/
@[expose] def NonAdaptive : Prop := ∀ r, ∀ K K' : StringOracle, K.Short W → K'.Short W →
  ∀ z ∈ ((M.onTape τ x r).run K.logging []).support, ∀ z' ∈ ((M.onTape τ x r).run K'.logging []).support,
    z.2.map (·.1) = z'.2.map (·.1)

/-- The largest number of bits in the answer of a test: the strings of `true` and `false`, or none. -/
abbrev testBits : ℕ := 3

/-- Given `x`, the machine halts within `(u + |x| + 2)^c` steps for all random bits and all answers that a test may
give. With the test `𝒪` as its oracle, the law of its output satisfies `Φ`. Statements put numbers `u ≥ 0`. -/
@[expose] def Tests {α : Type} [Enc α] (c : ℕ) (u : ℝ) (x : α) (𝒪 : RandomFunction I fun _ => Bool)
    (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ τ : ℕ, (u + bitSize x + 2) ^ c ≤ τ → M.Runs τ (bitsOf x) testBits 𝒪.spec Φ

/-- Given `(1^u, x)`, the machine does in polynomial time what the program `P` does when it is told `u` and given `x`:
it halts, asks queries as `P` does, and its output has a law as that of `P`. Answers have as many bits as for `P`. -/
@[expose] def Simulates (c : ℕ) (P : PolyOracleProgram) : Prop :=
  ∀ {α I γ : Type} {O : I → Type} [Enc α] [Enc I] [∀ q, Enc (O q)] [Enc γ] (u : ℕ) (x : α) (L : OracleClass I O) ok n
    (Φ : PMF (Option γ) → Prop), P.Runs u x L ok n Φ → ∀ τ ≥ (bitSize (UnaryNumber.mk u, x) + 2) ^ c,
      M.Runs τ (bitsOf (UnaryNumber.mk u, x)) (P.width (wordsOf x).length u) L Φ ∧
        M.Asks τ (bitsOf (UnaryNumber.mk u, x)) (P.width (wordsOf x).length u) L fun l => l.length ≤ n ∧ ∀ y ∈ l, ok y

end OracleTuring

end QL
