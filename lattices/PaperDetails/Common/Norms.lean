/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices

/-! Rational points and lattices in `ℝ^d` with the `ℓ_p` norm. -/

@[expose] public section

namespace QL

/-- `ℝ^d` with the `ℓ_p` norm. -/
abbrev LpSpace (p : ENNReal) (d : ℕ) : Type := PiLp p fun _ : Fin d => ℝ

/-- A rational vector as a point of `ℝ^ι` with the `ℓ_p` norm. -/
noncomputable abbrev toLpSpace {ι : Type*} (p : ENNReal) : (ι → ℚ) →ₗ[ℤ] PiLp p fun _ : ι => ℝ :=
  castPoint p (Rat.castHom ℝ)

/-- The lattice that the columns of `B` generate, with the `ℓ_p` norm. -/
noncomputable def latticeWithNorm (p : ENNReal) {d n : ℕ} (B : Matrix (Fin d) (Fin n) ℚ) : Submodule ℤ (LpSpace p d) :=
  spannedLattice fun j => toLpSpace p (B.col j)

end QL
