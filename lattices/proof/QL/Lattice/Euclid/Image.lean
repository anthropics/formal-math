/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Basic
public import QL.Analysis.Distort.Family
import QL.LinAlg.Field.Rank
public import QL.LinAlg.Field.Dimension

/-! # Images of lattices under linear maps; multiples; lattices that are bi-Lipschitz, similar or isometric -/

public section

namespace QL.Euclid

open Module Submodule
open scoped Pointwise

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
  {Λ : Submodule ℤ E} {Λ' : Submodule ℤ F} {f : E →ₗ[ℝ] F} {ι : Type} {a b c : ℝ} {x : E}

theorem tsum_linearImage {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (hf : Function.Injective f)
    (Λ : Submodule ℤ E) (g : F → α) : ∑' v : linearImage f Λ, g v = ∑' v : Λ, g (f v) :=
  (((Λ.equivMapOfInjective (f.restrictScalars ℤ) hf).toEquiv.tsum_eq fun v => g v).symm :)

/-! ## Multiples -/

theorem smul_eq_linearImage (c : ℝ) (Λ : Submodule ℤ E) : c • Λ = linearImage (LinearMap.lsmul ℝ E c) Λ := rfl

theorem mem_smul : x ∈ c • Λ ↔ ∃ y ∈ Λ, c • y = x := Iff.rfl

theorem mem_smul_iff (hc : c ≠ 0) : x ∈ c • Λ ↔ c⁻¹ • x ∈ Λ :=
  ⟨by rintro ⟨y, hy, rfl⟩; simpa [hc] using hy, fun h => ⟨_, h, by simp [hc]⟩⟩

theorem linearSpan_smul (hc : c ≠ 0) (Λ : Submodule ℤ E) : linearSpan (c • Λ) = linearSpan Λ := by
  rw [smul_eq_linearImage, linearSpan_linearImage]
  exact (Submodule.map_smul .id _ c hc).trans (Submodule.map_id _)

theorem _root_.QL.IsBasis.smul {b : ι → E} (hb : IsBasis b Λ) (hc : c ≠ 0) : IsBasis (fun i => c • b i) (c • Λ) :=
  hb.map (f := LinearMap.lsmul ℝ E c) (by simp [LinearMap.ker_lsmul hc])

/-! ## Images -/

/-- An upper bound alone is enough for an injective map. -/
theorem Distorts.exists_of_upper [FiniteDimensional ℝ F] (inj : Disjoint (linearSpan Λ) (LinearMap.ker f)) (hb : 0 < b)
    (upper : ∀ x ∈ linearSpan Λ, ‖f x‖ ≤ b * ‖x‖) : ∃ a, Distorts a b f (linearSpan Λ) := by
  obtain ⟨g, back, -⟩ := exists_linearImage_linearImage_eq inj
  obtain ⟨c, hc, bound⟩ := g.toContinuousLinearMap.bound
  exact ⟨c⁻¹, inv_pos.2 hc, hb, fun x hx => (inv_mul_le_iff₀ hc).2 ((congrArg _ (back x hx)).ge.trans (bound _)), upper⟩

section
variable [FiniteDimensional ℝ E]

/-- The rank-nullity theorem. -/
theorem IsDiscreteLattice.rk_linearImage_add (h : IsDiscreteLattice Λ) (f : E →ₗ[ℝ] F) :
    latticeRank (linearImage f Λ) + latticeRank (Λ ⊓ (LinearMap.ker f).restrictScalars ℤ) = latticeRank Λ := by
  let g := (f.restrictScalars ℤ).domRestrict Λ
  have ranks := (LinearMap.ker g).finrank_quotient_add_finrank
  rwa [g.quotKerEquivRange.finrank_eq, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← finrank_map_subtype_eq, map_comap_subtype] at ranks

/-- A map that is injective on `Λ` and has a discrete image is injective on `Λ_ℝ`. -/
theorem IsDiscreteLattice.disjoint_ker [FiniteDimensional ℝ F] (h : IsDiscreteLattice Λ)
    (h' : IsDiscreteLattice (linearImage f Λ)) (hf : ∀ x ∈ Λ, f x = 0 → x = 0) :
    Disjoint (linearSpan Λ) (LinearMap.ker f) := by
  have ranks := h.rk_linearImage_add f
  have zero : Λ ⊓ (LinearMap.ker f).restrictScalars ℤ = ⊥ := eq_bot_iff.2 fun x hx => hf x hx.1 hx.2
  rw [zero, latticeRank_bot, add_zero, h.rk_eq_finrank_linearSpan, h'.rk_eq_finrank_linearSpan,
    linearSpan_linearImage] at ranks
  rw [disjoint_iff, ← finrank_eq_zero]
  exact Nat.add_eq_left.1 ((f.finrank_map_add_finrank_inf_ker _).trans ranks.symm)

theorem IsDiscreteLattice.rk_linearImage (h : IsDiscreteLattice Λ) (hf : Disjoint (linearSpan Λ) (LinearMap.ker f)) :
    latticeRank (linearImage f Λ) = latticeRank Λ :=
  have ⟨_, hb⟩ := exists_isBasis h
  (hb.map hf).latticeRank_eq

theorem IsDiscreteLattice.rk_smul [h : IsDiscreteLattice Λ] (hc : c ≠ 0) : latticeRank (c • Λ) = latticeRank Λ :=
  have ⟨_, hb⟩ := exists_isBasis h
  (hb.smul hc).latticeRank_eq

/-- The image of a lattice under a map that is injective on its span is a lattice. -/
theorem IsDiscreteLattice.isLat_linearImage [FiniteDimensional ℝ F] (h : IsDiscreteLattice Λ)
    (hf : Disjoint (linearSpan Λ) (LinearMap.ker f)) : IsDiscreteLattice (linearImage f Λ) :=
  have ⟨_, hb⟩ := exists_isBasis h
  (hb.map hf).isLat

theorem IsDiscreteLattice.isLat_linearImage_of_injective [FiniteDimensional ℝ F] (h : IsDiscreteLattice Λ)
    (hf : Function.Injective f) : IsDiscreteLattice (linearImage f Λ) :=
  h.isLat_linearImage (LinearMap.ker_eq_bot.2 hf ▸ disjoint_bot_right)

instance IsDiscreteLattice.smul [h : IsDiscreteLattice Λ] (c : ℝ) : IsDiscreteLattice (c • Λ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact (inferInstance : IsDiscreteLattice (⊥ : Submodule ℤ E)).mono (by rintro _ ⟨x, -, rfl⟩; exact zero_smul ℝ x)
  · exact have ⟨_, hb⟩ := exists_isBasis h; (hb.smul hc).isLat

/-- It is enough to compare the norms of lattice points (P03, after Definition B.2). -/
theorem Distorts.of_lattice (hL : IsDiscreteLattice Λ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ Λ, a * ‖x‖ ≤ ‖f x‖ ∧ ‖f x‖ ≤ b * ‖x‖) : Distorts a b f (linearSpan Λ) := by
  let c := Module.finBasis ℤ Λ
  have onBasis : FamilyDistorts a b (fun i => (c i : E)) fun i => f (c i) := .of_rat ha hb fun q => by
    obtain ⟨⟨d, hd⟩, multiples⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
    choose z hz using multiples
    have coeff (i) : (z i : ℝ) = d * (q i : ℝ) := by exact_mod_cast (show (z i : ℚ) = d * q i by simpa using hz i)
    have point : c.equivFun.symm z = (d : ℝ) • ∑ i, (q i : ℝ) • (c i : E) := by
      simp only [coe_equivFun_symm, Finset.smul_sum, smul_smul, coeff]
    have pos : 0 < ‖(d : ℝ)‖ := norm_pos_iff.2 (mod_cast nonZeroDivisors.ne_zero hd)
    simpa only [point, map_smul, map_sum, norm_smul, mul_left_comm _ ‖(d : ℝ)‖, mul_le_mul_iff_right₀ pos]
      using h _ (c.equivFun.symm z).2
  refine ⟨ha, hb, fun x hx => ?_, fun x hx => ?_⟩ <;>
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 ((hL.isBasis c).linearSpan_eq ▸ hx)
  exacts [by simpa using onBasis.lower t, by simpa using onBasis.upper t]

end

/-! ## Bi-Lipschitz lattices -/

/-- The lattice `Λ'` is the image of `Λ` under a map that multiplies norms by factors between `a` and `b`. -/
@[expose] def BiLipschitz (a b : ℝ) (Λ : Submodule ℤ E) (Λ' : Submodule ℤ F) : Prop :=
  IsDiscreteLattice Λ ∧ ∃ f, linearImage f Λ = Λ' ∧ Distorts a b f (linearSpan Λ)

/-- The lattice `Λ'` is an isometric image of `Λ`. -/
abbrev Isometric (Λ : Submodule ℤ E) (Λ' : Submodule ℤ F) : Prop := BiLipschitz 1 1 Λ Λ'

theorem Distorts.biLipschitz (h : Distorts a b f (linearSpan Λ)) (hL : IsDiscreteLattice Λ) :
    BiLipschitz a b Λ (linearImage f Λ) := ⟨hL, f, rfl, h⟩

/-- A map that multiplies the norms on `Λ_ℝ` by `c`. -/
theorem IsDiscreteLattice.similar_linearImage (h : IsDiscreteLattice Λ) (hc : 0 < c)
    (hf : ∀ x ∈ linearSpan Λ, ‖f x‖ = c * ‖x‖) :
    BiLipschitz c c Λ (linearImage f Λ) := (Distorts.of_norm_eq hc hf).biLipschitz h

theorem IsDiscreteLattice.similar_smul (h : IsDiscreteLattice Λ) (hc : 0 < c) : BiLipschitz c c Λ (c • Λ) :=
  h.similar_linearImage (f := .lsmul ℝ E c) hc fun x _ => (norm_smul c x).trans (by rw [Real.norm_of_nonneg hc.le])

theorem IsDiscreteLattice.isometric_linearImage (h : IsDiscreteLattice Λ) (hf : ∀ x ∈ linearSpan Λ, ‖f x‖ = ‖x‖) :
    Isometric Λ (linearImage f Λ) := h.similar_linearImage one_pos (by simpa using hf)

theorem IsDiscreteLattice.isometric_map (h : IsDiscreteLattice Λ) (φ : E →ₗᵢ[ℝ] F) :
    Isometric Λ (linearImage φ.toLinearMap Λ) := h.isometric_linearImage fun x _ => φ.norm_map x

variable [FiniteDimensional ℝ E]

theorem FamilyDistorts.biLipschitz [Fintype ι] {v : ι → E} {w : ι → F} (h : FamilyDistorts a b v w)
    (hv : LinearIndependent ℝ v) : BiLipschitz a b (spannedLattice v) (spannedLattice w) := by
  obtain ⟨f, rfl, hf⟩ := h.exists_distorts hv
  exact ⟨isLat_span hv, f, linearImage_spannedLattice f v, hf.mono (span_span_of_tower ℤ ℝ _).le⟩

namespace BiLipschitz

variable (h : BiLipschitz a b Λ Λ')
include h

omit [FiniteDimensional ℝ E] in
theorem pos : 0 < a ∧ 0 < b :=
  have ⟨_, _, _, hf⟩ := h
  ⟨hf.lower_pos, hf.upper_pos⟩

theorem rk_eq : latticeRank Λ' = latticeRank Λ := by
  obtain ⟨hL, f, rfl, hf⟩ := h
  exact hL.rk_linearImage hf.disjoint_ker

variable [FiniteDimensional ℝ F]

theorem isLat : IsDiscreteLattice Λ' := by
  obtain ⟨hL, f, rfl, hf⟩ := h
  exact hL.isLat_linearImage hf.disjoint_ker

theorem eq_bot_iff : Λ' = ⊥ ↔ Λ = ⊥ := by rw [← h.isLat.rk_eq_zero_iff, h.rk_eq, h.1.rk_eq_zero_iff]

theorem ne_bot (h0 : Λ ≠ ⊥) : Λ' ≠ ⊥ := h.eq_bot_iff.not.2 h0

theorem symm : BiLipschitz b⁻¹ a⁻¹ Λ' Λ := by
  refine ⟨h.isLat, ?_⟩
  obtain ⟨-, f, rfl, hf⟩ := h
  obtain ⟨g, back, same⟩ := exists_linearImage_linearImage_eq hf.disjoint_ker
  exact ⟨g, same, linearSpan_linearImage f Λ ▸ hf.symm back⟩

end BiLipschitz

end QL.Euclid
