/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Gram
public import PaperDetails.Common.Linear
public import Mathlib.Data.Rat.Star
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Gram`: further Gram-Schmidt data, approximate square roots.
`QL/Algo/Readings` states these notions for vectors, in textbook form. -/

public section

namespace QL

/-- The value `xᵀGx` of a rational form at an integer vector: its squared norm. -/
abbrev quadZ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℤ) : ℚ := quad G (ratV x)

/-! ## Gram-Schmidt data -/

section

open Matrix

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {n : ℕ} {K : Type*} [Field K]

/-- The upper unitriangular matrix `U` of the Gram-Schmidt coefficients. -/
@[expose] def ldlU (G : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  of fun i j => if i = j then 1 else gsMu G j i

/-- `⟨y, β̃ᵢ⟩` from the coordinates `yᵢ = ⟨y, βᵢ⟩` of a dual vector. -/
@[expose] noncomputable def gsDual (G : Matrix (Fin n) (Fin n) K) (y : Fin n → K) : Fin n → K := (ldlU G)ᵀ⁻¹ *ᵥ y

/-- The coefficients of the `i`-th Gram-Schmidt vector in the basis with the Gram matrix `G`. -/
@[expose] noncomputable def gsCoef (G : Matrix (Fin n) (Fin n) K) (i : Fin n) : Fin n → K := (ldlU G)⁻¹.col i

/-- The leading `k × k` block. -/
@[expose] def lead {R : Type*} (Γ : Matrix (Fin n) (Fin n) R) {k : ℕ} (h : k ≤ n) : Matrix (Fin k) (Fin k) R :=
  Γ.submatrix (Fin.castLE h) (Fin.castLE h)

end

/-! ## Rational approximations from below of square roots of numbers and of Gram matrices -/

section

open Matrix

/-- A rational number `ρ` with `(1 - 2^(-ν)) x ≤ ρ² ≤ x`, for `x ≥ 0` (`Consistency.below_spec`). -/
@[expose] def sqrtBelow (ν : ℕ) (x : ℚ) : ℚ := (x.num.toNat * x.den * 4 ^ (ν + 1)).sqrt / (x.den * 2 ^ (ν + 1))

/-- A rational matrix `M` with `(1 - 2^(-ν)) G ≤ Mᵀ M ≤ G`, for positive definite `G` (`Consistency.below_spec`). -/
@[expose] def cholBelow {n : ℕ} (ν : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  diagonal (fun i => sqrtBelow ν (gsSq G i)) * ldlU G

end

end QL
