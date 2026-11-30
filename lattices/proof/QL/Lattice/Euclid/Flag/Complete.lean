/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Flag.Basic
public import QL.Lattice.Euclid.Flag.Chain
public import QLStatement.Base.Lattice.Chains
import QL.Comb.Sequence
import QL.LinAlg.Saturated.Integer

/-! # Complete flags of a lattice and their profiles -/

public section

namespace QL.Euclid

open Submodule InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Submodule ℤ F} {Y : ℕ → Submodule ℤ F}
  {i k : ℕ} {b : Fin k → F}

theorem IsFullFlag.chain (hY : IsFullFlag L Y) : IsSaturatedChain L Y (latticeRank L) :=
  ⟨hY.zero, hY.top, hY.sat, fun i hi => (hY.le i hi).lt_of_ne fun e =>
    i.lt_succ_self.ne ((hY.rank i hi.le).symm.trans (e ▸ hY.rank _ hi))⟩

/-- The flag of a basis. -/
theorem _root_.QL.IsBasis.isFullFlag (hb : IsBasis b L) : IsFullFlag L (flag b) where
  zero := flag_zero b
  top := (flag_of_le b hb.latticeRank_eq.ge).trans hb.spannedLattice_eq
  le i _ := flag_mono b i.le_succ
  sat i _ := hb.isSaturated_flag i
  rank _ hi := hb.latticeRank_flag (hi.trans hb.latticeRank_eq.le)

variable [FiniteDimensional ℝ F]

/-- `g_i` is the determinant of the lattice `Y_i / Y_{i-1}` of rank one. -/
theorem IsFullFlag.profile_eq (h : IsDiscreteLattice L) (hY : IsFullFlag L Y)
    (hi : i ∈ Finset.Icc 1 (latticeRank L)) :
    latticeRank (quotientLattice (Y (i - 1)) (Y i)) = 1 ∧ profile Y i = covolume (quotientLattice (Y (i - 1)) (Y i)) ∧
      0 < profile Y i := by
  rw [Finset.mem_Icc] at hi
  have h' := hY.chain.isLat h hi.2
  have hs := hY.chain.isSat_of_le (i.sub_le 1) hi.2
  have hc := hs.covol_along h'
  refine ⟨?_, hc.symm, (hc.symm ▸ (hs.isLat_along h').covol_pos :)⟩
  rw [hs.rk_along h', hY.rank i hi.2, hY.rank _ (by omega)]
  omega

/-- A vector `b ∈ Y_i` whose projection generates `Y_i / Y_{i-1}`. -/
theorem IsFullFlag.exists_gen (h : IsDiscreteLattice L) (hY : IsFullFlag L Y)
    (hi : i ∈ Finset.Icc 1 (latticeRank L)) :
    ∃ b, Y i = Y (i - 1) ⊔ ℤ ∙ b := by
  have hs := hY.chain.isSat_of_le (i.sub_le 1) (Finset.mem_Icc.1 hi).2
  obtain ⟨x, -, e⟩ :=
    IsDiscreteLattice.exists_eq_line (hs.isLat_along (hY.chain.isLat h (Finset.mem_Icc.1 hi).2)) (hY.profile_eq h hi).1
  obtain ⟨b, hb, rfl⟩ := e.ge (mem_span_singleton_self x)
  exact ⟨b, IsSaturated.eq_sup_span hs (by simpa) (by rwa [Set.image_singleton])⟩

theorem IsFullFlag.norm_gen (h : IsDiscreteLattice L) (hY : IsFullFlag L Y)
    (hi : i ∈ Finset.Icc 1 (latticeRank L)) {b : F} (hb : Y i = Y (i - 1) ⊔ ℤ ∙ b) :
    ‖projAlong (Y (i - 1)) b‖ = profile Y i := by
  obtain ⟨hr, hc, -⟩ := hY.profile_eq h hi
  rw [hb, along_sup_line] at hr hc
  refine hc ▸ (covol_span_singleton fun e => ?_).symm
  simp [e] at hr

/-- `dist(v, (Y_{i-1})_ℝ)` is a positive integral multiple of `g_i` for `v ∈ Y_i ∖ Y_{i-1}`. -/
theorem IsFullFlag.dist_eq (h : IsDiscreteLattice L) (hY : IsFullFlag L Y)
    (hi : i ∈ Finset.Icc 1 (latticeRank L)) {v : F} (hv : v ∈ Y i) (hv' : v ∉ Y (i - 1)) :
    ∃ z : ℕ, 0 < z ∧ Metric.infDist v (linearSpan (Y (i - 1))) = z * profile Y i := by
  obtain ⟨b, gen⟩ := hY.exists_gen h hi
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z • projAlong (Y (i - 1)) b = projAlong (Y (i - 1)) v :=
    mem_span_singleton.1 ((along_sup_line (Y (i - 1)) b).le ⟨v, gen.le hv, rfl⟩)
  refine ⟨z.natAbs, Int.natAbs_pos.2 fun z_zero => hv' ?_, ?_⟩
  · refine (hY.chain.isSat_of_le (i.sub_le 1) (Finset.mem_Icc.1 hi).2).mem v hv (projAlong_eq_zero_iff.1 ?_)
    rw [← hz, z_zero, zero_smul]
  · rw [← norm_projAlong, ← hz, norm_zsmul ℝ, hY.norm_gen h hi gen, Nat.cast_natAbs, Int.cast_abs, Real.norm_eq_abs]

/-- `g_i = ‖b̃_i‖` -/
theorem _root_.QL.IsBasis.profile_flag (hb : IsBasis b L) (i : Fin k) : profile (flag b)
    (i + 1) = ‖gramSchmidt ℝ b i‖ := by
  rw [profile, Nat.add_sub_cancel, ← (hb.isSaturated_flag_succ i).covol_along (hb.take i.2).isLat, along_flag_succ,
    covol_span_singleton (hb.gramSchmidtVector_ne_zero i)]

end QL.Euclid
