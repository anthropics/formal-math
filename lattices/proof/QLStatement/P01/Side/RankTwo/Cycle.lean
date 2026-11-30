/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.RankTwo.Forms
public import QLStatement.P01.Side.RankTwo.Step

/-! TRUSTED; no machine here. Paper 1, Example 18.6: the bootstrap argument in rank two over `ℤ`. Nothing is assumed.

The two stages and the outer iterations are those of Constructions 17.12, 17.13 and 17.15, and `c_Q = 22 log Θ`.
The table `C` holds the given family, `O` the forms on the `(∧² U)^(⊗ a)`, `G` the forms `𝒢(i)` and `C'` the
new family. -/

public section

namespace QL.Rank2

open Matrix Shape Real Alg Approx Boot Part3

variable [Facts] [Apps] [Pow2Rule] (U : LatData (EN 0) (Fin 2)) (η A : ℚ) (M : ℕ) {D : ℕ} (O C G C' : (kitOf U η).Tab D)

/-! ## The first stage -/

/-- For `m = 2 j`, the improvement procedure is given the form `c` on `Σ`, the forms `cs (row a)` on the `Σ_a` and the
number `x ≃ exp(B(m) - c_Q - 2)`, and it returns `o`. -/
structure Descends (j : ℕ) (c : MForm (EN 0) (SST (row (2 * j))))
    (cs : ∀ α : Shape 2, MForm (EN 0) (SST (nuOf 1 (2 * j) α))) (x : ℚ) (o) : Prop where
  start : (L U (2 * j)).IsMajorized c
  pieces : ∀ a, Even a → 2 ≤ a → a ≤ 2 * j →
    IsProduct (G.factor (row (2 * j - a)) ++ G.factor (row (2 * j - a)) ++ O.factor (a • ω 2 2)) (cs (row a)) ∧
    HasBound U (cs (row a)) (2 * (B M A (2 * j - a) + cphi 1 / 2)) ∧
    B M A (2 * j - a) = B M A (2 * j) - A * a / 2
  sum : hypSum j (fun a => exp ((cs (row a)).logBound / 2)) ≤ exp (B M A (2 * j) - 22 * log (par 0 2 η).Θ - 2)
  scale : Near x (exp (B M A (2 * j) - 22 * log (par 0 2 η).Θ - 2))
  out : (descentCall U η ⟨(1, j), c, fun α => cs α, x⟩).Out ⊤ o

/-- Example 18.6, first stage: the forms `𝒢(i)`, `i ≤ n`. -/
structure FirstForms (n : ℕ) : Prop where
  bound : ∀ i, 1 ≤ i → i ≤ n → i ≤ M ∨ Even i → HasBound U (G.get (row i)) (B M A i)
  low : ∀ i ≤ M, G.get (row i) = C.get (row i)
  odd : ∀ i, M < i → i ≤ n → Odd i → IsProduct (G.factor (row (i - 1)) ++ G.factor (row 1)) (G.get (row i))
  even : ∀ j, M < 2 * j → 2 * j ≤ n → ∃ c cs x, Descends U η A M O G j c cs x (.inl (G.get (row (2 * j))))

/-- The line `U ∩ S` comes from the improvement procedure; it has positive degree and is a term of the canonical
filtration. -/
structure FirstLine (S : U.Sub) : Prop where
  line : moduleRank (U.lat.intersection S) = 1 ∧ 0 < U.lat.metric.degree (U.lat.intersection S) ∧ Part3.IsStep U S
  descent : ∃ j G c cs x, M < 2 * j ∧ 2 * j ≤ D ∧ FirstForms U η A M O C G (2 * j - 1) ∧
    Descends U η A M O G j c cs x (.inr S)

/-! ## The second stage -/

/-- Example 18.6, second stage: the new form on `L_l` for `l > D / 2`. -/
structure Top (l : ℕ) : Prop where
  normal : (MForm.normalizationText (S := SamplingAndCoins) (G.get (row l)) (U.weyl (row l)).T).Out ⊤ (C'.get (row l))
  increase : (C'.get (row l)).logBound ≤ (G.get (row l)).logBound + 3
  bound : 8 * M ≤ l ∧ (G.get (row l)).logBound + 3 ≤ A * l / 2 + A * M ∧
    (A * l / 2 + A * M : ℝ) ≤ 3 / 4 * A * l

/-- The new form on `L_l` for `l ≤ D / 2`; the square-root step is given the forms `cs`, and `Ω` bounds them. -/
structure Root (l : ℕ) (cs : Forms) (Ω : ℝ) : Prop where
  products : ∀ a ≤ l,
    IsProduct ((if l < 2 * (l - a) then C' else C).factor (row (2 * (l - a))) ++ O.factor (a • ω 2 2)) (cs (nu l a))
  cases : ∀ a ≤ l, ∃ Ω' ≤ Ω, HasBound U (cs (nu l a)) Ω' ∧ Ω' = if l < 2 * (l - a) then
    2 * (3 / 4 * A) * (l - a) + errorTerm (2 * l) + cphi 1 else A * l + errorTerm l + cphi 1
  out : (rootRow U l cs).Out ⊤ (C'.get (row l))
  bound : (C'.get (row l)).logBound ≤ Ω / 2 + theta0 1 + zErr Const.Cz 2 l ∧
    Ω / 2 + theta0 1 + zErr Const.Cz 2 l ≤ 3 / 4 * A * l + errorTerm l

/-- Example 18.6, second stage: the new family. -/
structure SecondForms : Prop where
  family : IsFamily U η (3 / 4 * A) C'
  top : ∀ l, D < 2 * l → l ≤ D → Top U η A M G C' l
  root : ∀ l, 1 ≤ l → 2 * l ≤ D → ∃ cs, Root U η A O C C' l cs (2 * (3 / 4 * A) * l + errorTerm (2 * l) + cphi 1)

/-! ## The example -/

/-- What holds for the data of the example. For Gaussian sampling oracles and correct rank-two oracles the expected
numbers of calls and rounds are finite. -/
structure Stages : Prop where
  first : let t := (firstStage M O C (ends U) A).subst (descentCall U η)
    t.Sure ⊤ (Sum.elim (FirstForms U η A M O C · D) (FirstLine U η A M O C)) ∧
    Ends (gaussTwo (par 0 2 η).a₀) t ∧ ∀ G, t.Out ⊤ (.inl G) →
      ((secondStage O C G).subst (rootCall U η)).Sure ⊤ (SecondForms U η A M O C G) ∧
      Ends gauss ((secondStage O C G).subst (rootCall U η))
  /-- the chain is still `0 ⊂ U` if no line has been found -/
  certificate : ((cycles M η O C (ends U) A).subst (calls U η)).Sure ⊤ fun r => r.1 = ends U →
    IsFamily U η (η / 4) r.2 ∧ ∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ 3 / 16 * η
  /-- finitely many outer iterations, whatever the improvement procedure and the square-root steps return; where such a
  step returns nothing, any answer is allowed -/
  finite : Ends (.on fun q a => (∃ b, (calls U η q).Out ⊤ b) → (calls U η q).Out ⊤ a) (cycles M η O C (ends U) A) ∧
    Ends (gaussTwo (par 0 2 η).a₀) ((cycles M η O C (ends U) A).subst (calls U η))
  /-- with Gauss reduction as the rank-two algorithm, as in Example 18.4 -/
  gauss : Ends gauss (((cycles M η O C (ends U) A).subst (calls U η)).answer (RankTwo.rankTwo 0))

/-- Example 18.6, for `0 < η ≤ 1`. The hypotheses can be met. -/
structure Bootstrap : Prop where
  shapes : (∀ ν : Shape 2, ν.IsReduced ↔ ∃ l, ν = row l) ∧ ∀ l, (row l).f = l
  numbers : DOf 1 2 η = 16 * MOf 1 2 η ∧ ∃ C : ℝ, ∀ l : ℕ, 1 ≤ l → errorTerm l ≤ C * (1 + log l)
  /-- Definition 17.11 with (Shape bound) for `A` and `p = 0` -/
  family : ∀ A D (C : (kitOf U η).Tab D), IsFamily U η A C ↔ ∀ ν : Shape 2, ν.IsReduced → ν ≠ 0 → ν.cols ≤ D →
    HasBound U (C.get ν) (2 * ν.eval 0 + A * ν.f + errorTerm ν.cols)
  stages : ∀ A O C, Start (D := DOf 1 2 η) U η A O C → Stages U η A (MOf 1 2 η) O C
  duality : ∀ (m : ℕ) (c : MForm (EN 0) (SST (row m))), 1 ≤ m → errorTerm m ≤ η * m / 8 →
    HasBound U c (η / 4 * m + errorTerm m) → ∀ W : U.lat.Saturated,
      moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ 3 / 16 * η
  exponent : 1 ≤ mcOf 1 2 η ∧ mcOf 1 2 η ≤ DOf 1 2 η ∧ errorTerm (mcOf 1 2 η) ≤ η * mcOf 1 2 η / 8
  start : ∃ A O C, Start (D := DOf 1 2 η) U η A O C

/-- Section 18, for the lattices `U` of rank two over `ℤ` with `deg U = 0`. -/
@[expose] def Examples : Prop := ∀ U : LatData (EN 0) (Fin 2), U.lat.deg = 0 →
  Lines U ∧ MajorizedForms U ∧ TensorSquare U ∧ SquareRoot U ∧ StepExamples U ∧ ∀ η, 0 < η → η ≤ 1 → Bootstrap U η

end QL.Rank2
