/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Turing
public import QLStatement.P04.Main

/-! TRUSTED. Paper 4 on probabilistic oracle Turing machines (Section 1.4, Appendix A). -/

public section

namespace QL.P04.End

open Common

variable {k : ℕ} {Q : Type}

/-- `Numbers.Decides` for an oracle machine whose time is polynomial in `u` and the length of the input. -/
@[expose] def Numbers.TuringDecides (x : Numbers) (M : OracleTuring k Q) (u : ℝ) (c : ℕ)
    (yes no : Submodule ℤ (EuclideanSpace ℝ (Fin x.n)) → ℝ → Prop) (r₁ r₂ : ℝ) : Prop :=
  ∀ (𝒪 : x.Test) (B : RatMatrix x.n x.n) (d : ℚ), HasIndependentColumns B → 0 < d →
    M.Tests c u (x.data, B, d) 𝒪 fun μ : PMF (Option Bool) =>
      (yes (latticeOf B) d → r₁ ≤ μ.prob {o | o = some true}) ∧
        (no (latticeOf B) d → x.Good 𝒪 → r₂ ≤ μ.prob {o | o = some false})

/-- `Numbers.DecidesEta` for an oracle machine, which halts within `(n^k + |input| + 2)^c` steps on all bases and all
`s > 0`, whatever a test answers. -/
@[expose] def Numbers.TuringDecidesEta (x : Numbers) (M : OracleTuring k Q) (c : ℕ) (γ : ℝ) : Prop :=
  (∀ (B : RatMatrix x.n x.n) (s : ℚ), HasIndependentColumns B →
    0 < s → ∀ τ : ℕ, (x.n ^ x.k + bitSize (x.data, B, s) + 2 : ℝ) ^ c ≤ τ →
    ¬(M.party τ (bitsOf (x.data, B, s))).CanReturn (fun _ (a : List Bool) => a.length ≤ OracleTuring.testBits) none) ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ 𝒪 : x.Test, x.Good 𝒪 →
    let A := GapSPP x.n (2 * γ * (10 * (Real.log x.n + 2) + √(Real.log (1 / ε)))) ε
    ∀ y, A.IsInstance y → M.Tests c (x.n ^ x.k) (x.data, y) 𝒪 fun μ => 2 / 3 ≤ A.wins y μ

/-- `HaltsOnBases` for an oracle machine: it halts within `(|input| + 2)^e` steps, whatever a test answers. -/
@[expose] def TuringHalts (M : OracleTuring k Q) (e : ℕ) : Prop :=
  ∀ n (y : RatMatrix n n × ℚ), HasIndependentColumns y.1 → 0 < y.2 → ∀ τ : ℕ, (bitSize y + 2) ^ e ≤ τ →
    ¬(M.party τ (bitsOf y)).CanReturn (fun _ (a : List Bool) => a.length ≤ OracleTuring.testBits) none

/-- For all parameters `q'`, `m'`, `b = β²` that are computed from `1^n` in polynomial time there is a polynomial-time
oracle machine that, in the ranks `n ≥ n₀` at which the conditions of Corollary 8.3 hold, solves GapSVP within `γ(n)`
with every oracle whose advantage is at least `n^(-c')`. -/
@[expose] def TuringModuli (c c' : ℝ) (c₀ n₀ : ℕ) (γ : ℕ → ℝ) : Prop :=
  ∀ (q m : ℕ → ℕ) [∀ n, NeZero (q n)] (b : ℕ → ℚ), FP unary (fun n => (q n, m n, b n)) →
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (e : ℕ), TuringHalts M e ∧
      ∀ n ≥ n₀, Admissible c c' c₀ n (q n) (m n) (b n) →
        ∀ 𝒪 : RandomFunction (Samples (ZMod (q n)) (ZMod (q n)) (m n) (dim c₀ n)) fun _ => Bool,
          (n : ℝ) ^ (-c') ≤ |𝒪.signedAdvantage (lweRounded (dim c₀ n) (m n) (q n) √(b n)) (uniformLaw _)| →
          ∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 → M.Tests e 0 y 𝒪 (GapAnswered (γ n) y)

end QL.P04.End
