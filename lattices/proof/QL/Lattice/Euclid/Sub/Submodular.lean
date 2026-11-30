/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Basic
import QL.Lattice.Euclid.Sub.Quot

/-! # Determinants of primitive sublattices are submodular (Stuhler 1976, Grayson 1984) -/

public section

namespace QL.Euclid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Λ Λ₁ Λ₂ : Submodule ℤ E}
  [FiniteDimensional ℝ E]

/-- `ln det` is submodular on primitive sublattices; stated without the logarithm. `Λ₁ / (Λ₁ ∩ Λ₂)` projects onto `(Λ₁ +
Λ₂) / Λ₂`; one primitive sublattice is enough. -/
theorem IsDiscreteLattice.covol_inf_mul_covol_sup_le (h : IsDiscreteLattice Λ) (s₁ : Λ₁ ≤ Λ) (s₂ : IsSaturated Λ₂ Λ) :
    covolume (Λ₁ ⊓ Λ₂) * covolume (Λ₁ ⊔ Λ₂) ≤ covolume Λ₁ * covolume Λ₂ := by
  have sup_le := sup_le s₁ s₂.le
  rw [(s₂.inf_left s₁).covol_eq_mul (h.mono s₁), (s₂.of_le le_sup_right sup_le).covol_eq_mul (h.mono sup_le),
    sup_comm, along_sup_left, mul_right_comm, mul_assoc]
  gcongr
  exacts [(h.mono (inf_le_left.trans s₁)).covol_pos.le, (h.mono s₂.le).covol_pos.le, (s₂.along_inf h s₁).2]

/-- `ln det W - t rk W` is submodular on primitive sublattices. -/
theorem IsDiscreteLattice.log_covol_inf_add_sup_le (h : IsDiscreteLattice Λ) (s₁ : Λ₁ ≤ Λ)
    (s₂ : IsSaturated Λ₂ Λ) (t : ℝ) :
    Real.log (covolume (Λ₁ ⊓ Λ₂)) - t * latticeRank (Λ₁ ⊓ Λ₂) +
      (Real.log (covolume (Λ₁ ⊔ Λ₂)) - t * latticeRank (Λ₁ ⊔ Λ₂)) ≤
      Real.log (covolume Λ₁) - t * latticeRank Λ₁ + (Real.log (covolume Λ₂) - t * latticeRank Λ₂) := by
  have inf_pos := (h.mono (inf_le_left.trans s₁ : Λ₁ ⊓ Λ₂ ≤ Λ)).covol_pos
  have sup_pos := (h.mono (sup_le s₁ s₂.le)).covol_pos
  have ranks : (latticeRank (Λ₁ ⊔ Λ₂) : ℝ) + latticeRank (Λ₁ ⊓ Λ₂) = latticeRank Λ₁ + latticeRank Λ₂ :=
    mod_cast h.rk_sup_add_rk_inf s₁ s₂.le
  have dets := Real.log_le_log (mul_pos inf_pos sup_pos) (h.covol_inf_mul_covol_sup_le s₁ s₂)
  rw [Real.log_mul inf_pos.ne' sup_pos.ne', Real.log_mul (h.mono s₁).covol_pos.ne' (h.mono s₂.le).covol_pos.ne'] at dets
  linear_combination dets - t * ranks

end QL.Euclid
