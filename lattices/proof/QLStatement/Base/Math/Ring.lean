/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Conjugation
public import PaperDetails.Common.Ring
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! TRUSTED; no machine here. Beyond `PaperDefs/Common/Lattices` and `PaperDetails/Common/Ring`: further maps of the
rings `S[X]/(X^N + 1)`, the squared length of an integer vector. -/

public section

namespace QL

open Polynomial

/-- `‖v‖²`, the squared Euclidean length. -/
abbrev normSq {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ j, v j ^ 2

namespace Negacyclic

variable {S ι : Type} [CommRing S] {N : ℕ}

/-- The coefficients of the conjugate `c(X⁻¹)`: `X^(-j) = -X^(N-j)`. -/
@[expose] def conjCoef {α : Type} [Neg α] (c : Fin N → α) : Fin N → α :=
  fun j => if h : j.1 = 0 then c j else -c ⟨N - j, by omega⟩

variable [NeZero N]

/-- The inclusion of `R` in `K = R ⊗ ℚ`. -/
noncomputable abbrev toRat : Negacyclic ℤ N →+* Negacyclic ℚ N := map (Int.castRingHom ℚ)

/-- The vector whose entries have the given rows of coefficients. -/
@[expose] noncomputable def ofRows : Matrix ι (Fin N) S →ₗ[S] (ι → Negacyclic S N) := ofCoefficients.compLeft ι

end Negacyclic

export Negacyclic (conjCoef)

end QL
