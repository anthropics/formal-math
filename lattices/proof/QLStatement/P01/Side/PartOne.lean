/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Untold
public import QLStatement.P01.PartOne
public import QLStatement.P01.Text.One.Dual

/-! TRUSTED. Paper 1, Sections 1 and 26: sentences of the running text on programs. Nothing is assumed. -/

public section

namespace QL

open Crypto Filter IntLat Matrix Real

/-- Section 1.4, the analogue of Regev's iterative step: in quasi-polynomial time, the algorithm of Proposition 7.4 for
`a b` replaces a full-rank set in `Λ♯` of norm `ℓ > 12 m` by one of norm at most `ℓ/√2`, or fails with probability at
most `ε`; `ℓ²` and `a` are computed as in the proof of Proposition 7.5. -/
@[expose] def IntLat.OneRound [Means] [Elimination] (P : Prog Empty Empty) (C : ℕ) : Prop := ∃ books,
  ∀ m ≥ 1, ∀ (G X : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ), Matrix.PosDef G → X.det ≠ 0 → (12 * m) ^ 2 < Sampler.normSq G X →
    0 < ε → ε ≤ 1 / 2 →
    let round := do
      let I ← Alg.step [7, 5, 1] (ratM G)⁻¹
      let lSq ← Alg.step [7, 5, 2] (Sampler.normBy I X)
      let a ← Alg.step [7, 5, 4] ⌈lSq / (12 * m) ^ 2⌉₊
      Sampler.shape ((a : ℤ) • G) X ε
    DrawsGiven P books m (G, X, ε) round (TT C m) (Program.OneSided
      (∀ Y ∈ ·, Y.det ≠ 0 ∧ √(Sampler.normSq G Y) ≤ √(Sampler.normSq G X) / √2) (· ≠ none) ε)

namespace Part1

variable (P : Common.PolyOracleProgram)

/-- The classical program `P`, given `x`, carries out `t` in time polynomial in `u` and the length of `x`; the
law of its output is within `e` of `D_{Λ♯,s,c}`, for `s² = sq`. -/
@[expose] def SamplesBy {α : Type} [Enc α] (u : ℕ) (x : α) {m : ℕ} (t : Alg coinSig (Fin m → ℤ))
    (G : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → ℚ) (sq : ℚ) (e : ℝ) : Prop :=
  P.Executes (I := Empty) (O := fun _ => Unit) u x (fun _ => 0) (t.bind fun y => .pure (some y)).inl ∧
    P.Returns u x fun μ => ∃ ν : PMF (Fin m → ℤ), μ = ν.map some ∧ ∀ S, |ν.prob S - gaussProb G (sq • 1) c S| ≤ e

/-- Remark 1.6 (b), second sentence, for the widths `s ≥ m w(m)` with `w(m) = ω(√log m)`. -/
@[expose] def KleinProgram : Prop := ∃ _ : Draw.Reals,
  ∀ w : ℕ → ℝ, Tendsto (fun m : ℕ => w m / √(log m)) atTop atTop →
    ∃ ε, Negligible ε ∧ ∀ᶠ m : ℕ in atTop, ∀ (G X : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → ℚ) (sq : ℚ),
      Matrix.PosDef G → IsShortDual G X ((12 * m) ^ 2) → 0 < sq → m * w m ≤ √sq →
        SamplesBy P 0 (G, X, c, sq) (kleinOnDual G X c sq) G c sq (ε m)

/-- Remark 1.6 (c), fourth sentence, Section 26.3 and the Limitations in the Overview. For some choice `σ` of `m`
linearly independent projections, which depends on `B` only and is not given to it, the program carries out the text; it
is given the accuracy `n ≥ max(m, 2)`, and the error is at most `2 · 2^(-n)`. It does not use the number that it is
told. Samples without error are those of the sampler that computes with real numbers (`sublattice_sampler_exact`). -/
@[expose] def SublatticeProgram : Prop := P.Untold ∧ ∃ _ : BLPRS.Reals,
  ∀ (m m' : ℕ) (B : Matrix (Fin m) (Fin m') ℤ), Matrix.PosDef (B * Bᵀ) → ∃ σ, (projectionSet B σ).det ≠ 0 ∧
    ∀ (n : ℕ) (c : Fin m → ℚ) (sq : ℚ), m ≤ n → 2 ≤ n → √(log (2 * m + 4) / π) ≤ √sq →
      SamplesBy P n (n, UnaryNumber.mk m', B, c, sq) (sublatticeSampler c sq B σ n) (B * Bᵀ) c sq (2 * 2⁻¹ ^ n)

end Part1

/-- A sublattice `Λ` of `ℤ^m'` with the rows of `B` as a basis, and a target `t ∈ Λ_ℚ` in this basis. -/
structure Ball.Embedded : Type where
  (m m' : ℕ)
  B : Matrix (Fin m) (Fin m') ℤ
  basis : Matrix.PosDef (B * Bᵀ)
  t : Fin m → ℚ

/-- Section 26.3 and the Limitations in the Overview: the classical program `P` returns all points of `Λ` within
distance `1` of `t`, in polynomial time. -/
@[expose] def Ball.SublatticeLists (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ out, FPByText P C (fun x : Embedded => (UnaryNumber.mk x.m', x.B, x.t)) (fun x => roundPoints x.B x.t) out ∧
    ∀ x v, v ∈ out x ↔ v ∈ Ball.within (x.B * x.Bᵀ) 1 x.t

end QL
