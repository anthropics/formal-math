/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Volume.Covolume
public import QL.Lattice.Euclid.Image
public import QLStatement.Base.Lattice.Sublattices
public import QL.LinAlg.Saturated.Basic
import QL.LinAlg.Saturated.Image

/-! # Primitive sublattices and the saturation -/

public section

namespace QL.Euclid

open Module Submodule
open scoped Pointwise

section Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L M : Submodule ℤ E}

variable [FiniteDimensional ℝ E]

theorem _root_.QL.IsSaturated.eq_of_rk_le (hM : IsSaturated M L) (h : IsDiscreteLattice L)
    (e : latticeRank L ≤ latticeRank M) :
    M = L :=
  hM.le.antisymm fun x hx => hM.mem x hx
    (h.linearSpan_eq_of_rk_eq hM.le ((h.rk_mono hM.le).antisymm e) ▸ subset_span hx)

theorem _root_.QL.IsSaturated.rk_lt (hM : IsSaturated M L) (h : IsDiscreteLattice L) (ne : M ≠ L) :
    latticeRank M < latticeRank L := not_le.1 (mt (hM.eq_of_rk_le h) ne)

/-- A lattice has a basis that begins with a basis of a given primitive sublattice. -/
theorem _root_.QL.IsSaturated.exists_basis (hs : IsSaturated M L) (h : IsDiscreteLattice L) :
    ∃ (k l : ℕ) (b : Fin k ⊕ Fin l → E), IsBasis b L ∧ IsBasis (b ∘ .inl) M := by
  have h' : IsDiscreteLattice M := h.mono hs.le
  set W : Submodule ℤ L := M.comap L.subtype
  have : Module.IsTorsionFree ℤ (L ⧸ W) := hs.isTorsionFree_quotient
  refine ⟨_, _, _, h.isBasis (Basis.sumQuot ((finBasis ℤ M).map (Submodule.comapSubtypeEquivOfLe hs.le).symm)
    (finBasis ℤ (L ⧸ W))), ?_⟩
  simpa only [Function.comp_def, Basis.sumQuot_inl] using! h'.isBasis (finBasis ℤ M)

end Normed

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L M W : Submodule ℤ F} {x : F}

theorem _root_.QL.Sat.isLat (h : IsDiscreteLattice L) (a : Sat L) : IsDiscreteLattice a.1 := h.mono a.2.le

variable [FiniteDimensional ℝ F]

theorem IsDiscreteLattice.rk_satOf (h : IsDiscreteLattice L) (le : M ≤ L) :
    latticeRank (satOf L M).1 = latticeRank M := by
  rw [(h.mono (satOf L M).2.le).rk_eq_finrank_linearSpan, (h.mono le).rk_eq_finrank_linearSpan, linearSpan_satOf le]

theorem IsDiscreteLattice.covol_satOf_le (h : IsDiscreteLattice L) (le : M ≤ L) : covolume (satOf L M).1 ≤ covolume M :=
  (Sat.isLat h _).covol_le_of_le (le_satOf le) (h.rk_satOf le).symm

/-- A sublattice whose determinant is at most that of its saturation is primitive. -/
theorem IsDiscreteLattice.isSat_of_covol_le (h : IsDiscreteLattice L) (le : M ≤ L)
    (covol_le : covolume M ≤ covolume (satOf L M).1) : IsSaturated M L :=
  (Sat.isLat h _).eq_of_covol_le (le_satOf le) (h.rk_satOf le).symm covol_le ▸ (satOf L M).2

/-- A point of `L` in the real span of a sublattice has a positive multiple in the sublattice. -/
theorem IsDiscreteLattice.exists_nsmul_mem (h : IsDiscreteLattice L) (le : M ≤ L) (hx : x ∈ L)
    (hsp : x ∈ linearSpan M) : ∃ k : ℕ, 0 < k ∧ k • x ∈ M :=
  have ⟨k, hk, _, hm⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero
    ((h.mono (satOf L M).2.le).relIndex_ne_zero (le_satOf le) (h.rk_satOf le).symm) (a := x) ⟨hx, hsp⟩
  ⟨k, hk, hm.1⟩

end QL.Euclid
