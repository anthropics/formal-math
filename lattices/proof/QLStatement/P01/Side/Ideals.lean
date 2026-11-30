/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Abstract

/-! TRUSTED. Paper 1, Remark 26.4 (d) and the text after Proposition 30.6: Theorem B on the ideals of
`ℚ[x]/(xⁿ + 1)`. -/

public section

namespace QL.NumberFields

open Crypto NumberField Module FractionalIdeal ModuleLattices Real

section
variable {K : Type} [Field K] [NumberField K]

/-- The lower bound for the width `s` in Proposition 30.6. -/
@[expose] noncomputable def idealWidth (C : ℝ) (I : FractionalIdealOf K) (ε : ℝ) : ℝ :=
  √(C * finrank ℚ K * conjugationTerm K * (finrank ℚ K + log (1 / ε)) * rootDiscr K ^ 2 *
    (absNorm I : ℝ) ^ (2 / finrank ℚ K : ℝ))

/-- The lower bound `ς_ε(n) n^(1/2) Nm(I)^(1/n)` for the width that Theorem B (d) gives for `K = ℚ[x]/(xⁿ + 1)`. -/
@[expose] noncomputable def moduleWidth (I : FractionalIdealOf K) (ε : ℝ) : ℝ :=
  minWidth ε (finrank ℚ K) * √(finrank ℚ K) * (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ)

end

/-- Remark 26.4 (d), and the text after Proposition 30.6. With `n^(-1/2)` times the canonical norm, a fractional ideal
`I` with the basis `e` is a module lattice of rank one with `nd_max(I) = Nm(I)^(1/n)` (the ends of the printed chain;
`nd_lat` gives `nd(I)`). On it the program `P₁` of Theorem B (b) achieves the approximation factor `Φ_n` for SVP and
SIVP, and the program `P₂` of Theorem B (d) samples from `D_(I,s,u)` for all `s ≥ ς_ε(n) n^(1/2) Nm(I)^(1/n)`. -/
@[expose] def ServesIdeals (P₁ P₂ : Prog Empty Empty) (C₁ C₂ : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (I : FractionalIdealOf K) (a : ℕ) (ζ : K) (e : Basis (Fin (finrank ℚ K)) ℚ K),
    ζ ^ 2 ^ a = -1 → finrank ℚ K = 2 ^ a → IsIdealBasis I e →
    let n := finrank ℚ K
    let nm := (absNorm I : ℝ) ^ (1 / n : ℝ)
    let data := (Matrix.of fun i j => (n : ℚ)⁻¹ * traceForm 1 (e i) (e j), Algebra.leftMulMatrix e ζ)
    let element (z : Fin n → ℤ) := ∑ j, z j • e j
    (∃ Λ : ModuleLattice, Λ.k = 1 ∧ enc Λ.data = enc data ∧ determinantSmoothing (spannedLattice Λ.b) = nm) ∧
      ∀ κ, 1 ≤ κ → SolvesWithin P₁ κ data (steps C₁ n 2 κ)
        (fun l : List (Fin n → ℤ) => ∃ y, List.ofFn y = l.map element ∧ IsApproxSivp (Phi n) I y) ∧
      ∀ (u : Fin n → ℚ) (ε sq : ℚ) (s : ℝ), 0 < ε → ε ≤ 1 / 2 → s ^ 2 = sq → moduleWidth I ε ≤ s →
        SamplesWithin P₂ [κ] κ (data, u, ε, sq / n) (steps C₂ n 2 κ)
          (fun A => (idealAt I s (algebraMap K (RealAlgebra K) (∑ j, u j • e j))).prob (element '' A)) ε

end QL.NumberFields
