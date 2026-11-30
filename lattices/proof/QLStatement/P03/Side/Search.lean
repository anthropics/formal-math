/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Unbounded
public import QLStatement.P03.PartOne

/-! TRUSTED. Paper 3, the text after Theorem A: the search for `δ`. -/

public section

namespace QL.P03

open QL.Common Real

/-- With an oracle of `L`, the prices `p` of the queries add up to at most `Q y` if the output is `y`. -/
@[expose] def SpendsBy {I α β : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc β]
    (P : PolyOracleProgram) (u : ℕ) (x : α) (L : OracleClass I O) (p : I → ℕ) (Q : β → ℕ) : Prop :=
  ∀ κ input, Gives κ input x → ∀ K : AnswerLaw (P.width κ u), Obeys K L → P.prob u input K
    (fun r => ∀ y, Says r.out y → QueriesIn (fun l => (l.map p).sum ≤ Q y) r.side.base.log) = 1

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G]

/-- No assumption. P03 Section 5.1, UNKNOWN ADVANTAGE. With `j` in its input, the program `P` follows the round for the
value `δ' = 2^(-j)`, within the bounds of Theorem A for `k` runs. On the quantum machine, `P'` is given neither `δ` nor
a bound for `j`. It applies the circuits of the rounds `j = 0, 1, 2, …` in turn, and need not halt. If the advantage is
at least `δ`, then, except with probability `2^(-k) + 2^(-|x|)`, it has stopped within `δ⁻¹ |𝒟|` times a polynomial in
`lg (1/δ)`, `lg |𝒟|` and the size `|x|` of its input, at a value `δ' ≥ δ/2` with a vector that meets the bound for `δ`
up to the factor `4`. `C` is the constant of Theorem A, `e` is the degree of the polynomial for `P`, and `l`, `Z` are as
in `ThmA`; the words of the round `j` have errors of at most `2^(-|x| - j)` in all. A qubit costs a step, so that the
time bounds the qubits. For `k = 0` no vector is tried, and the search does not end. -/
@[expose] def Searches (P : PolyOracleProgram) (P' : PolyQuantumProgram) (C e : ℕ) : Prop :=
  ∃ l Z, ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Series) (_ : P02.Turns) (_ : Draw.Reals) (up : ℕ → ℚ → ℚ → ℚ),
  Brackets C up ∧ ∀ (I : Instance G) (k : ℕ),
    let x := ((I.B, I.τ2), unary I.p, unary k)
    let calls (j : ℕ) := k * callsA C I.n (2⁻¹ ^ j)
    let _ := Alphabet.of G
    (∀ j, P.Coherent (γ := ℚ × RatVector I.n) 0 (x, unary j) I.D (calls j)
        (2 ^ j * (bitSize (x, unary j) + 2) ^ e) ⊤ G ∧
      P.Follows I.D 0 (x, unary j) (halvedA (up I.n I.τ2) I.B I.τ2 I.p k j) G) ∧
    P'.AppliesInTurn (ℚ × RatVector I.n) l Z P x I.D calls (fun j => 2⁻¹ ^ (bitSize x + j)) ∧
    (I.δ ≤ advantage I.B I.p √I.τ2 I.acc → P'.FindsIn l x I.D ⌈1 / I.δ⌉₊ ⌈1 / I.δ⌉₊.size (fun y : ℚ × RatVector I.n =>
      I.δ ≤ 2 * y.1 ∧ ShortDual I.B (4 * normA C I.n I.τ2 I.δ) y.2) (1 - (2⁻¹ ^ k + 2⁻¹ ^ bitSize x)))

/-- No assumption. P03 Section 5.1, the same search through the values `j ≤ J` for a given number `J`, with circuits
over `G`. If `2^(-J) ≤ δ` and the advantage is at least `δ`, it stops as above, except with probability `2^(-k)`. The
number of coherent calls and the size of the circuits are bounded in terms of the value `δ'` at which it stops; `e` is
the degree of the polynomial. -/
@[expose] def SearchesUpTo (P : PolyOracleProgram) (C e : ℕ) : Prop :=
  ∃ (_ : Reals) (_ : Means) (_ : P02.Prep.Series) (_ : P02.Turns) (_ : Draw.Reals) (up : ℕ → ℚ → ℚ → ℚ),
  Brackets C up ∧ ∀ (I : Instance G) (k J : ℕ),
    let x := ((I.B, I.τ2), unary I.p, unary k, unary J)
    let _ := Alphabet.of G
    let calls (δ : ℚ) := k * callsA (2 * C) I.n δ
    let size (δ : ℚ) := ⌈1 / δ⌉₊ * (bitSize x + 2) ^ e
    P.Coherent 0 x I.D (calls (2⁻¹ ^ J)) (size (2⁻¹ ^ J))
      (fun μ : PMF (Option (ℚ × RatVector I.n)) => 2⁻¹ ^ J ≤ I.δ → I.δ ≤ advantage I.B I.p √I.τ2 I.acc →
        1 - 2⁻¹ ^ k ≤ μ.prob {o | ∃ y ∈ o, I.δ ≤ 2 * y.1 ∧ ShortDual I.B (4 * normA C I.n I.τ2 I.δ) y.2}) G ∧
    P.Follows I.D 0 x (untoldA (up I.n I.τ2) I.B I.τ2 I.p k J) G ∧
    SpendsBy P 0 x (I.D.spec G) Template.calls (fun y : ℚ × RatVector I.n => calls y.1) ∧
    SpendsBy P 0 x (I.D.spec G) Template.size fun y : ℚ × RatVector I.n => size y.1

end QL.P03

