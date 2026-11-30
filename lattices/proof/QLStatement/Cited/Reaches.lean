/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GIVP
public import QLStatement.Base.Model.Access
public import PaperDefs.Common.Probability
public import PaperDefs.Common.Lattices

/-! TRUSTED. What the statements of [Reg09, Theorem 3.1, Section 3.3] and [PRS17, Theorem 5.1, Corollary 5.2] share. -/

public section

namespace QL.Reg09

open Common Cryptography Real
open Euclid (smoothingParameter)

/-- The probability of failure in [Reg09, Lemma 3.17], if the samples are within `δ` of their law. -/
@[expose] noncomputable def givpErr (n : ℕ) (δ : ℝ) : ℝ := n ^ 2 * δ + n * (9 / 10) ^ n + n ^ 2 / 4 ^ n

/-- The probability of a wrong answer for `GapSVP` ([Reg09, Lemma 3.20]), if the samples are within `δ` of their law. -/
@[expose] noncomputable def gapErr (n : ℕ) (δ : ℝ) : ℝ := n * (256 * n ^ 4 * δ + (256 * n ^ 4 + 3) / 4 ^ n)

/-- The printed conclusions in the ranks `n` with `hyp n`, for the programs `P` (`DGS`), `P'` (`GIVP`, `SIVP`) and `P''`
(`GapSVP`): for negligible `ε` the distance and the probabilities of failure are negligible, and in large ranks `SIVP`
is solved within `γ n`. The width `r` of a sample is to satisfy `wide (√(2 n) η_ε(L)/α) r`. The programs are run as
`R n` says and given `z n`; the number `u n` enters the bound for their time (see `Access`). -/
@[expose] def Reaches {M : Type 1} (R : ℕ → Access M) {Z : Type} [Enc Z] (u : ℕ → ℕ) (z : ℕ → Z) (hyp : ℕ → Prop)
    (wide : ℝ → ℝ → Prop) (α γ : ℕ → ℝ) (P P' P'' : M) : Prop :=
  (∀ ε, (∀ n, 0 < ε n) → Crypto.Negligible ε → ∃ δ, Crypto.Negligible δ ∧ ∀ n, hyp n →
    Access.Samples (R n) P (u n) (z n) n (fun L => wide (√(2 * n) * smoothingParameter (ε n) L / α n)) (δ n) ∧
    Access.Solves (R n) P' (u n) (z n) (GIVP n (2 * √2 * n / α n) (smoothingParameter (ε n))) (1 - δ n) ∧
    Access.Solves (R n) P'' (u n) (z n) (GapSVP n (100 * √2 * n / α n)) (1 - δ n)) ∧
  ∀ᶠ n in Filter.atTop, hyp n → Access.Solves (R n) P' (u n) (z n) (SIVP n (γ n)) (2 / 3)

/-- What a uniform algorithm for `LWE` reads: the parameters and the samples. -/
abbrev handed (m q p : ℕ → ℕ) (a : ℕ → ℚ) (y : Σ n, Samples (ZMod (q n)) (ZMod (2 ^ p n)) (m n) n) :=
  ((unary y.1, m y.1, q y.1, p y.1, a y.1), y.2)

end QL.Reg09
