/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Two
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! TRUSTED; no machine here. Paper 2, Sections 13 to 17: the query procedure with exact samples, on which the
reductions of Part 2 rest. -/

public section

namespace QL.P02.Rand

open Real Matrix End

/-! ## Notation of Sections 13 and 14 -/

variable {n : ℕ}

/-- `ℝ^(n × n)` -/
abbrev RMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ

/-- `r = 1 / (10 √n)` -/
@[expose] noncomputable def rW (n : ℕ) : ℝ := 1 / (10 * √n)

/-- `Z_n = ζ(2) ⋯ ζ(n)` -/
@[expose] noncomputable def Zn (n : ℕ) : ℝ := ∏ k ∈ Finset.Icc 2 n, (riemannZeta k).re

/-- `c_𝒲` (Section 13.2), with the sublattices given by their Hermite normal forms. -/
@[expose] noncomputable def cW (n : ℕ) : ℝ := (Zn n)⁻¹ * ∑' H, (latticeWeight n H).toReal

/-- `Hom(Y, Γ)`; a matrix is held by its columns, and the norm is the Frobenius norm. -/
@[expose] def homLat (Y Γ : Submodule ℤ (Vec (Fin n))) : Submodule ℤ (PiLp 2 fun _ : Fin n => Vec (Fin n)) where
  carrier := {U | ∀ y ∈ Y, ∑ i, y i • U i ∈ Γ}
  add_mem' h h' y hy := by simpa [Finset.sum_add_distrib] using Γ.add_mem (h y hy) (h' y hy)
  zero_mem' y _ := by simp
  smul_mem' c U h y hy := by simpa [Finset.smul_sum, smul_comm c] using Γ.smul_mem c (h y hy)

/-- The largest Gram-Schmidt norm `‖B̃‖` of the columns of `B`. -/
noncomputable abbrev gsOf (B : QMat n) : ℝ := Euclid.maxGramSchmidtNorm (fam (cols B))

/-- `S^n / 2 < m < 2 S^n` for the index `m`. -/
@[expose] def InRange (H : IMat n) : Prop := (dilation n ^ n : ℤ) < 2 * H.det ∧ H.det < 2 * dilation n ^ n

/-- P02 Definition 13.6: eligible lattices, given by `H = HNF(ℒ)`. -/
structure Eligible (H : IMat n) : Prop where
  hnf : IsHermiteForm H
  range : InRange H
  primal : gsOf (redOf (ratM H)) ≤ 2 ^ n * dilation n
  dual : gsOf (redOf (ratM H)⁻¹ᵀ) ≤ 2 ^ n / dilation n

/-- P02 Definition 13.6: typical lattices, given by `H = HNF(ℒ)`. -/
structure Typical (H : IMat n) : Prop where
  hnf : IsHermiteForm H
  range : InRange H
  primal : dilation n * √n / 10 ≤ Euclid.successiveMinimum (Common.latticeOf (ratM H)) 1
  dual : √n / (10 * dilation n) ≤ Euclid.successiveMinimum (Euclid.dual (Common.latticeOf (ratM H))) 1

/-- Algorithm 14.1, step 1, idealized: `U₁ ∈ h₀ ℤ^(n × n)` with probabilities proportional to `ρ_(rσ)(U₁ - σ Id)`. -/
@[expose] noncomputable def noiseLaw (n : ℕ) (s : ℚ) (σ : ℝ) : PMF (QMat n) :=
  colsLaw (hZero n s • 1) (rW n * σ) (σ • 1)

/-- The probability that step 5 is reached with the query `H` and with `Ũ = V`. -/
@[expose] noncomputable def reach (B : QMat n) (s : ℚ) (σ : ℝ) (H : IMat n) (V : RMat n) : ℝ :=
  ((noiseLaw n s σ).bind (toQuery (exact n) B s)).prob {o | ∃ U, o = some (H, U) ∧ U.map Rat.cast = V}

/-- The inputs of Algorithm 14.1. -/
structure ProbeInput (B : QMat n) (s : ℚ) (σ : ℝ) : Prop where
  large : nZero ≤ n
  det_ne : B.det ≠ 0
  pos : 0 < s
  le : s ≤ σ
  le' : σ ≤ 2 ^ (2 * n) * s

/-- `u ∈ ℒ^* ∖ 0` and `‖u‖ ≤ 1.01 g / nd ℒ` -/
@[expose] def Valid (g : ℝ) (H : IMat n) (u : QVec n) : Prop :=
  toSpace u ∈ Euclid.dual (Common.latticeOf (ratM H)) ∧ u ≠ 0 ∧
    ‖toSpace u‖ ≤ 1.01 * g / Euclid.normalizedDet (Common.latticeOf (ratM H))

/-- Each valid answer determines a vector `u ∈ ℒ^* ∖ 0` with `‖u‖ ≤ 1.01 g / nd ℒ`. -/
@[expose] def ValidOk (g : ℝ) (valid : IMat n → PMF (Option (QVec n))) : Prop :=
  ∀ H, Eligible H → ∀ o ∈ (valid H).support, ∀ u ∈ o, Valid g H u

/-- The course of the idealized query procedure on `(B, s, σ)`. -/
noncomputable abbrev probeLaw (valid : IMat n → PMF (Option (QVec n))) (B : QMat n) (s : ℚ) (σ : ℝ) : PMF (Run n) :=
  course (exact n) (noiseLaw n s σ) valid B s

/-- What the run returns. -/
@[expose] def Run.out (r : Run n) : Output n := (r.1, r.vec)

/-- `ψ_ℰ = 1`: the answer is valid and the query lies in `ℰ`. -/
@[expose] def Run.In (r : Run n) (E : Set (IMat n)) : Prop := ∃ H U u, r.2 = some (H, U, some u) ∧ H ∈ E

/-- P02 (14.4): `Ξ(U) = (2π/r²) (U - Id) Uᵀ - n Id`. -/
@[expose] noncomputable def score (U : RMat n) : RMat n := (2 * π / rW n ^ 2) • ((U - 1) * Uᵀ) - (n : ℝ) • 1

/-- `Ξ₁ = Ξ(U₁/σ)` -/
@[expose] noncomputable def scoreAt (σ : ℝ) (U₁ : QMat n) : RMat n := score (σ⁻¹ • U₁.map Rat.cast)

/-- The expectation of a matrix under a discrete distribution. -/
@[expose] noncomputable def exMat {β : Type} (μ : PMF β) (R : β → RMat n) : RMat n :=
  of fun i j => μ.expectation fun b => R b i j

open Pointwise in
/-- P02 Definition 14.5: the number `η_ε̄(M''; ℰ)`, the maximum of `η_ε̄(M'' ⊗ S⁻¹ ℒ)` over `ℒ ∈ ℰ`; `0` for `ℰ = ∅`
(`etaOn_spec`). -/
@[expose] noncomputable def etaOn (e : ℝ) (M'' : Submodule ℤ (Vec (Fin n))) (E : Set (IMat n)) : ℝ :=
  ⨆ H : E, Euclid.smoothingParameter e (Euclid.latTensor M'' ((dilation n : ℝ)⁻¹ • Euclid.latI H.1))

variable (valid : IMat n → PMF (Option (QVec n))) (B : QMat n) (s : ℚ) (E : Set (IMat n))

/-- `p(ℒ)`, the probability that the answer is valid. -/
@[expose] noncomputable def pValid (H : IMat n) : ℝ := (valid H).prob {o | o ≠ none}

/-- `f(σ) = Pr[ψ_ℰ = 1]` -/
@[expose] noncomputable def fIn (σ : ℝ) : ℝ := (probeLaw valid B s σ).prob {r | r.In E}

/-- `G(σ) = E[ψ_ℰ Ξ₁]` -/
@[expose] noncomputable def gIn (σ : ℝ) : RMat n :=
  exMat (probeLaw valid B s σ) ({r : Run n | r.In E}.indicator fun r => scoreAt σ r.1)

end QL.P02.Rand
