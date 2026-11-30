/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Dual.Duality
public import QL.Lattice.Euclid.Short.Minima
public import QL.Lattice.Filtration.Densest
import QL.Lattice.Euclid.Minkowski
import QL.Lattice.Euclid.Flag.DualBasis

/-! # The least normalized determinant `nd_min` of a sublattice; semistable lattices -/

public section

namespace QL.Euclid

open Real
open scoped ENNReal Pointwise

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  {L W X : Submodule ℤ F} {x c : ℝ}

/-- P01 Definition 11.1: `nd_min(0) = ∞`. -/
@[simp] theorem ndMin_bot : extendedMinNormalizedDet (⊥ : Submodule ℤ F) = ∞ := by
  simp [extendedMinNormalizedDet]

theorem ndMin_le (hW : W ≤ X) (h0 : W ≠ ⊥) : extendedMinNormalizedDet X ≤ .ofReal (normalizedDet W) :=
  iInf₂_le W ⟨hW, h0⟩

/-- PAPER. After P01 Definition 11.1: `nd_min W ≥ nd_min X` for sublattices `W`. -/
theorem ndMin_anti (hW : W ≤ X) : extendedMinNormalizedDet X ≤ extendedMinNormalizedDet W :=
  le_iInf₂ fun _ hY => ndMin_le (hY.1.trans hW) hY.2

/-- PAPER. P01 (11.1): `nd_min X ≤ nd X`. -/
theorem ndMin_le_nd (h0 : X ≠ ⊥) : extendedMinNormalizedDet X ≤ .ofReal (normalizedDet X) := ndMin_le le_rfl h0

theorem toReal_ndMin (L : Submodule ℤ F) : (extendedMinNormalizedDet L).toReal = minNormalizedDet L := by
  rw [extendedMinNormalizedDet, iInf_subtype', ENNReal.toReal_iInf fun _ => ENNReal.ofReal_ne_top, minNormalizedDet,
    sInf_image']
  exact iInf_congr fun W => ENNReal.toReal_ofReal (nd_nonneg _)

@[sign] theorem minNormalizedDet_nonneg (L : Submodule ℤ F) : 0 ≤ minNormalizedDet L :=
  toReal_ndMin L ▸ ENNReal.toReal_nonneg

@[simp] theorem minNormalizedDet_bot : minNormalizedDet (⊥ : Submodule ℤ F) = 0 := by simp [← toReal_ndMin]

theorem ofReal_minNormalizedDet (h0 : L ≠ ⊥) : ENNReal.ofReal (minNormalizedDet L) = extendedMinNormalizedDet L :=
  toReal_ndMin L ▸ ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ndMin_le le_rfl h0))

theorem ndMin_eq_ofReal_iff (h0 : L ≠ ⊥) (hx : 0 ≤ x) :
    extendedMinNormalizedDet L = .ofReal x ↔ minNormalizedDet L = x := by
  rw [← ofReal_minNormalizedDet h0, ENNReal.ofReal_eq_ofReal_iff (minNormalizedDet_nonneg L) hx]

theorem semistable_iff_ndMin : Semistable L ↔ L ≠ ⊥ ∧ extendedMinNormalizedDet L = .ofReal (normalizedDet L) :=
  and_congr_right fun h0 => (ndMin_eq_ofReal_iff h0 (nd_nonneg L)).symm

theorem Semistable.ndMin_eq (h : Semistable L) : extendedMinNormalizedDet L = .ofReal (normalizedDet L) :=
  (semistable_iff_ndMin.1 h).2

@[sign] theorem etaDet_nonneg (L : Submodule ℤ F) : 0 ≤ determinantSmoothing L :=
  sSup_nonneg fun _ ⟨W, _, _, e⟩ => e ▸ one_div_nonneg.2 (nd_nonneg W)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ F']

/-- `nd_min X ≤ λ₁ X`. -/
theorem ndMin_le_norm {x : F} (hX : x ∈ X) (hx : x ≠ 0) : extendedMinNormalizedDet X ≤ .ofReal ‖x‖ :=
  nd_span_singleton hx ▸ ndMin_le ((Submodule.span_singleton_le_iff_mem _ _).2 hX) (by simpa using hx)

namespace IsDiscreteLattice

variable (h : IsDiscreteLattice L)
include h

theorem minNormalizedDet_le (hW : W ≤ L) (h0 : W ≠ ⊥) : minNormalizedDet L ≤ normalizedDet W :=
  toReal_ndMin L ▸ ENNReal.toReal_le_of_le_ofReal (h.mono hW).nd_pos.le (ndMin_le hW h0)

omit h in
/-- PAPER. P04 Section 2.2: the minimum in the definition of `nd_min` exists; there is a densest sublattice, and a
primitive one. -/
theorem exists_nd_eq_dmin (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) :
    ∃ W, IsSaturated W L ∧ W ≠ ⊥ ∧ normalizedDet W = minNormalizedDet L := by
  obtain ⟨W, sat, one_le, least⟩ := h.exists_isSat_min (fun k d => d ^ (k : ℝ)⁻¹)
    (fun _ _ pos _ _ le => rpow_le_rpow (le_of_lt pos) le (by positivity)) (h.one_le_rk h0)
  have ne := (h.mono sat.le).one_le_rk_iff.1 one_le
  refine ⟨W, sat, ne, le_antisymm ?_ (h.minNormalizedDet_le sat.le ne)⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (minNormalizedDet_nonneg L), ofReal_minNormalizedDet h0]
  exact le_iInf₂ fun X hX => ENNReal.ofReal_le_ofReal (least X hX.1 ((h.mono hX.1).one_le_rk hX.2))

@[sign] theorem minNormalizedDet_pos (h0 : L ≠ ⊥) : 0 < minNormalizedDet L :=
  have ⟨_, sat, _, attained⟩ := h.exists_nd_eq_dmin h0
  attained ▸ (h.mono sat.le).nd_pos

theorem le_minNormalizedDet_iff (h0 : L ≠ ⊥) : x ≤ minNormalizedDet L ↔ ∀ W ≤ L, W ≠ ⊥ → x ≤ normalizedDet W :=
  ⟨fun H _ hW hW0 => H.trans (h.minNormalizedDet_le hW hW0), fun H =>
    have ⟨W, hs, hW0, e⟩ := h.exists_nd_eq_dmin h0
    e ▸ H W hs.le hW0⟩

theorem minNormalizedDet_anti (hW : W ≤ L) (h0 : W ≠ ⊥) : minNormalizedDet L ≤ minNormalizedDet W :=
  ((h.mono hW).le_minNormalizedDet_iff h0).2 fun _ hV => h.minNormalizedDet_le (hV.trans hW)

theorem minNormalizedDet_pow_le (hW : W ≤ L) : minNormalizedDet L ^ latticeRank W ≤ covolume W := by
  rcases eq_or_ne W ⊥ with rfl | h0
  · rw [(h.mono hW).rk_eq_zero_iff.2 rfl, covol_bot, pow_zero]
  · exact ((h.mono hW).le_nd_iff h0 (minNormalizedDet_nonneg L)).1 (h.minNormalizedDet_le hW h0)

theorem minNormalizedDet_le_norm {y : F} (hy : y ∈ L) (h0 : y ≠ 0) : minNormalizedDet L ≤ ‖y‖ :=
  nd_span_singleton h0 ▸ h.minNormalizedDet_le ((Submodule.span_singleton_le_iff_mem y L).2 hy) (by simpa)

/-- Minkowski's first theorem for the sublattices. -/
theorem minNormalizedDet_mem_Icc (h0 : L ≠ ⊥) :
    minNormalizedDet L ∈ Set.Icc (successiveMinimum L 1 / √(latticeRank L)) (successiveMinimum L 1) := by
  obtain ⟨x, hx, norm_eq⟩ := (isLeast_lam_one h h0).1
  refine ⟨(h.le_minNormalizedDet_iff h0).2 fun U hU hU0 => ?_, (h.minNormalizedDet_le_norm hx.1 hx.2).trans_eq norm_eq⟩
  rw [div_le_iff₀' (sqrt_pos.2 (mod_cast h.one_le_rk_iff.2 h0))]
  exact lam_one_le_sqrt_mul_nd_of_le h hU hU0

/-- A lower bound for the determinants of the primitive sublattices is a lower bound for `nd_min`. -/
theorem le_minNormalizedDet_of_isSat (h0 : L ≠ ⊥) (hx0 : 0 ≤ x)
    (hx : ∀ V, IsSaturated V L → x ^ latticeRank V ≤ covolume V) :
    x ≤ minNormalizedDet L :=
  have ⟨W, sat, ne, attained⟩ := h.exists_nd_eq_dmin h0
  attained ▸ ((h.mono sat.le).le_nd_iff ne hx0).2 (hx W sat)

/-- A densest sublattice is primitive (P04, proof of Lemma 7.1). -/
theorem isSat_of_nd_eq_minNormalizedDet (hW : W ≤ L) (e : normalizedDet W = minNormalizedDet L) : IsSaturated W L := by
  refine h.isSat_of_covol_le hW ?_
  rw [← (h.mono hW).nd_pow, e, ← h.rk_satOf hW]
  exact h.minNormalizedDet_pow_le (satOf L W).2.le

omit h in
/-- PAPER. P04 (2.1), with the rank. -/
theorem dual_det (h : IsDiscreteLattice L) (hW : IsSaturated W (dual L)) :
    covolume W = covolume (L ⊓ (linearSpan W)ᗮ.restrictScalars ℤ) / covolume L ∧
      latticeRank (L ⊓ (linearSpan W)ᗮ.restrictScalars ℤ) + latticeRank W = latticeRank L := by
  obtain ⟨-, -, dual_eq, covol_eq⟩ := duality h (isSaturated_self L) hW
  refine ⟨by rw [covol_eq, mul_div_cancel_left₀ _ h.covol_pos.ne'], ?_⟩
  rw [← (h.mono inf_le_left).rk_dual, dual_eq, hW.rk_along_add h.isLat_dual, h.rk_dual]

omit h in
/-- PAPER. P04 Lemma 2.4, part (c): the dual of a densest sublattice. -/
theorem one_div_nd_le_dmin_dual (h : IsDiscreteLattice L) (hW : W ≤ L) (h0 : W ≠ ⊥)
    (e : normalizedDet W = minNormalizedDet L) :
    1 / normalizedDet W ≤ minNormalizedDet (dual W) := by
  have isLat := h.mono hW
  have nd_pos := isLat.nd_pos
  refine isLat.isLat_dual.le_minNormalizedDet_of_isSat (isLat.dual_ne_bot h0) (by positivity) fun V hV => ?_
  obtain ⟨det_eq, rank_eq⟩ := isLat.dual_det hV
  set W' := W ⊓ (linearSpan V)ᗮ.restrictScalars ℤ
  have densest : normalizedDet W ^ latticeRank W' ≤ covolume W' := e ▸ h.minNormalizedDet_pow_le (inf_le_left.trans hW)
  calc (1 / normalizedDet W) ^ latticeRank V = normalizedDet W ^ latticeRank W' / normalizedDet W ^ latticeRank W := by
        rw [← rank_eq, pow_add, div_mul_cancel_left₀ (by positivity), one_div, inv_pow]
    _ ≤ covolume W' / covolume W := by rw [isLat.nd_pow]; gcongr
    _ = covolume V := det_eq.symm

theorem semistable_iff_forall (h0 : L ≠ ⊥) : Semistable L ↔ ∀ W ≤ L, W ≠ ⊥ → normalizedDet L ≤ normalizedDet W := by
  rw [Semistable, and_iff_right h0, ← h.le_minNormalizedDet_iff h0,
    (h.minNormalizedDet_le le_rfl h0).ge_iff_eq]

omit h in
/-- The supremum in the definition of `η_det` is attained at a densest sublattice of the dual. -/
theorem etaDet_eq_inv (h : IsDiscreteLattice L) : determinantSmoothing L = 1 / minNormalizedDet (dual L) := by
  rcases eq_or_ne (dual L) ⊥ with h0 | h0
  · simp [determinantSmoothing, h0]
  obtain ⟨W, sat, ne, densest⟩ := h.isLat_dual.exists_nd_eq_dmin h0
  refine IsGreatest.csSup_eq ⟨⟨W, sat.le, ne, densest ▸ rfl⟩, ?_⟩
  rintro _ ⟨V, le, ne, rfl⟩
  exact one_div_le_one_div_of_le (h.isLat_dual.minNormalizedDet_pos h0) (h.isLat_dual.minNormalizedDet_le le ne)

theorem ndMax_eq_inv : .ofReal (determinantSmoothing L) = (extendedMinNormalizedDet (dual L))⁻¹ := by
  rcases eq_or_ne (dual L) ⊥ with h0 | h0
  · simp [h.etaDet_eq_inv, h0]
  rw [h.etaDet_eq_inv, one_div, ENNReal.ofReal_inv_of_pos (h.isLat_dual.minNormalizedDet_pos h0),
    ofReal_minNormalizedDet h0]

/-- A bound for all determinants gives a bound for the minimum normalized determinant. -/
theorem ndMin_linearImage_le {f : F →ₗ[ℝ] F'} {b : ℝ} (inj : Disjoint (linearSpan L) (LinearMap.ker f)) (hb : 0 < b)
    (le : ∀ W ≤ L, covolume (linearImage f W) ≤ b ^ latticeRank W * covolume W) :
    extendedMinNormalizedDet (linearImage f L) ≤ .ofReal b * extendedMinNormalizedDet L := by
  rw [extendedMinNormalizedDet.eq_def L]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun W ⟨sub, ne⟩ => ?_
  have hW := h.mono sub
  have image := hW.isLat_linearImage (inj.mono_left (Submodule.span_mono sub))
  have rank := hW.rk_linearImage (inj.mono_left (Submodule.span_mono sub))
  have image_ne := image.rk_eq_zero_iff.not.1 (rank ▸ hW.rk_eq_zero_iff.not.2 ne)
  rw [← ENNReal.ofReal_mul hb.le]
  refine (ndMin_le (W := linearImage f W) (Submodule.map_mono sub) image_ne).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [image.nd_le_iff image_ne (by positivity), rank, mul_pow, hW.nd_pow]
  exact le W sub

end IsDiscreteLattice

namespace BiLipschitz

section
variable {a b : ℝ} {L' : Submodule ℤ F'} (h : BiLipschitz a b L L')
include h

theorem ndMin_le : extendedMinNormalizedDet L' ≤ .ofReal b * extendedMinNormalizedDet L := by
  obtain ⟨hL, f, rfl, hf⟩ := h
  exact hL.ndMin_linearImage_le hf.disjoint_ker hf.upper_pos fun W sub =>
    (Distorts.biLipschitz (hf.mono (Submodule.span_mono sub)) (hL.mono sub)).covol_le

theorem minNormalizedDet_le : minNormalizedDet L' ≤ b * minNormalizedDet L := by
  obtain rfl | h0 := eq_or_ne L ⊥
  · obtain ⟨-, f, rfl, -⟩ := h
    simp
  have pos := h.pos.2.le
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul pos, ofReal_minNormalizedDet h0,
    ofReal_minNormalizedDet (h.ne_bot h0)]
  exact h.ndMin_le

theorem le_minNormalizedDet : a * minNormalizedDet L ≤ minNormalizedDet L' :=
  (le_inv_mul_iff₀ h.pos.1).1 h.symm.minNormalizedDet_le

end

variable {L' : Submodule ℤ F'} (h : BiLipschitz c c L L')
include h

theorem minNormalizedDet_eq : minNormalizedDet L' = c * minNormalizedDet L :=
  h.minNormalizedDet_le.antisymm h.le_minNormalizedDet

end BiLipschitz

theorem Isometric.minNormalizedDet_eq {L' : Submodule ℤ F'} (h : Isometric L L') :
    minNormalizedDet L' = minNormalizedDet L :=
  (BiLipschitz.minNormalizedDet_eq h).trans (one_mul _)

end QL.Euclid
