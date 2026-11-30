/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Product.Family
public import QL.Lattice.Hermitian.Degree.TopPower
import QL.Lattice.Hermitian.Degree.Scaling
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Positive.Tensor
import QL.NumberField.Ideal.Basic

/-! # (Tensor products) of P01 Lemma 10.5 -/

public section

namespace QL

open NumberField Module Matrix
open scoped Kronecker ComplexOrder

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ : Type} {δ g : ℕ} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] [NumberField E] [AllPlaces E 𝕜]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Proof of P01 Lemma 10.5 (Tensor products): `deg (M ⊗ M') = r' deg M + r deg M'`, by the Kronecker product. -/
theorem Metric.deg_tensorSpan (h : Metric E ι 𝕜) (h' : Metric E κ 𝕜) {X : Submodule (𝓞 E) (ι → E)}
    {Y : Submodule (𝓞 E) (κ → E)} (hX : X.FG) (hY : Y.FG) :
    (h.kron h').degree (tensorSpan X Y) = moduleRank Y * h.degree X + moduleRank X * h'.degree Y := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis hX
  obtain ⟨𝔟, f, b'⟩ := exists_isPseudoBasis hY
  have log_det (v) : Real.log ((h.kron h').gramDeterminant v fun p : _ × _ => tensorOfTwo (e p.1) (f p.2)) =
      moduleRank Y * Real.log (h.gramDeterminant v e) + moduleRank X * Real.log (h'.gramDeterminant v f) := by
    have kronecker : ((h.kron h').gramOf v fun p : _ × _ => tensorOfTwo (e p.1) (f p.2)) =
        h.gramOf v e ⊗ₖ h'.gramOf v f :=
      Matrix.ext fun _ _ => h.bilinearAt_kron h' v _ _ _ _
    rw [gramDeterminant_eq, kronecker, det_kronecker, ← coe_gramDeterminant, ← coe_gramDeterminant]
    norm_cast
    rw [Real.log_mul (pow_pos (h.gramDeterminant_pos v b.indep) _).ne'
      (pow_pos (h'.gramDeterminant_pos v b'.indep) _).ne']
    simp
  have log_norm (p : _ × _) : Real.log (FractionalIdeal.absNorm (𝔞 p.1 * 𝔟 p.2)) =
      Real.log (FractionalIdeal.absNorm (𝔞 p.1)) + Real.log (FractionalIdeal.absNorm (𝔟 p.2)) := by
    rw [map_mul, Rat.cast_mul, Real.log_mul (absNorm_pos (b.ne _)).ne' (absNorm_pos (b'.ne _)).ne']
  simp only [(b.tensor b').deg_eq, b.deg_eq, b'.deg_eq, log_det, log_norm, mean_add, mean_mul_left,
    Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Proof of P01 Lemma 10.5 (Tensor products): `deg ∧^g M = b deg M` with `b = binom(r - 1, g - 1)`. -/
theorem Metric.deg_exteriorPowerModule (h : Metric E (Fin δ) 𝕜) {X : Submodule (𝓞 E) (Fin δ → E)} (hX : X.FG)
    (hg : 1 ≤ g) : (h.wedge g).degree (exteriorPowerModule g X) = (moduleRank X - 1).choose (g - 1) * h.degree X := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis hX
  have log_det (v) :
      Real.log ((h.wedge g).gramDeterminant v fun S : IndexSubset _ g => QL.wedge fun s => e (S.increasingList s)) =
      (moduleRank X - 1).choose (g - 1) * Real.log (h.gramDeterminant v e) := by
    have power : ((h.wedge g).gramOf v fun S : IndexSubset _ g => QL.wedge fun s => e (S.increasingList s)) =
        compound g (h.gramOf v e) := Matrix.ext fun _ _ => h.bilinearAt_wedge v _ _
    rw [gramDeterminant_eq, power, det_compound (h.posDef_gramOf v b.indep).isHermitian hg, ← coe_gramDeterminant,
      ← RCLike.ofReal_pow,
      RCLike.ofReal_re, Real.log_pow]
  have log_norm : ∑ S : IndexSubset _ g, Real.log (FractionalIdeal.absNorm (∏ i ∈ S.1, 𝔞 i)) =
      (moduleRank X - 1).choose (g - 1) * ∑ i, Real.log (FractionalIdeal.absNorm (𝔞 i)) := by
    rw [← Real.log_prod fun i _ => (absNorm_pos (b.ne i)).ne', ← Real.log_pow, ← IndexSubset.prod_prod _ hg,
      Real.log_prod fun S _ => Finset.prod_ne_zero_iff.2 fun i _ => (absNorm_pos (b.ne i)).ne']
    simp
  simp only [(b.wedge g).deg_eq, b.deg_eq, log_det, log_norm, mean_mul_left]
  ring

theorem Metric.deg_exteriorPowerModule_zero (h : Metric E (Fin δ) 𝕜) (X : Submodule (𝓞 E) (Fin δ → E)) :
    (h.wedge 0).degree (exteriorPowerModule 0 X) = 0 := by
  have free : exteriorPowerModule 0 X =
      exteriorPowerModule 0 (directSumOfIdeals fun _ : Fin δ => (1 : FractionalIdealOf E)) := by
    simp [exteriorPowerModule, wedgeSpan, multiSpan]
  have gram_one (v) : (h.wedge 0).gram v = 1 := by
    rw [← compound_one (δ := δ)]
    ext
    simp [Metric.wedge, compound_apply]
  rw [free, exteriorPowerModule_directSumOfIdeals]
  simpa [gram_one, HermitianLattice.ofIdeals] using
    HermitianLattice.deg_ofIdeals (h.wedge 0) (𝔞 := fun S : IndexSubset δ 0 => ∏ _i ∈ S.1, 1) (by simp)

/-- `deg X = deg ∧^r X` for `r = rk X`, for the number `deg`; the printed definition is `HermitianLattice.degTop`. -/
theorem Metric.deg_exteriorPowerModule_top (h : Metric E (Fin δ) 𝕜) {X : Submodule (𝓞 E) (Fin δ → E)} (hX : X.FG)
    (hg : moduleRank X = g) :
    (h.wedge g).degree (exteriorPowerModule g X) = h.degree X := by
  subst hg
  rcases Nat.eq_zero_or_pos (moduleRank X) with h0 | h0
  · rw [h0, h.deg_exteriorPowerModule_zero, moduleRank_eq_zero_iff.1 h0, h.deg_bot]
  · simp [h.deg_exteriorPowerModule hX h0]

theorem HermitianLattice.deg_wedge_fin (M : HermitianLattice E (Fin δ) 𝕜) [M.Full] : (M.wedge δ).deg = M.deg :=
  M.metric.deg_exteriorPowerModule_top M.finitelyGenerated M.rk_fin

/-- PAPER. P01 Definition 10.4: `deg M` is the degree of the top exterior power. -/
theorem HermitianLattice.deg_wedge_top {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E (Fin δ) 𝕜) :
    (M.wedge M.rank).deg = M.deg := M.metric.deg_exteriorPowerModule_top M.finitelyGenerated rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- PAPER. (Tensor products) of P01 Lemma 10.5, first assertion. -/
theorem HermitianLattice.mu_tensor {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜)
    (M' : HermitianLattice E κ 𝕜) (h : M.carrierModule ≠ ⊥) (h' : M'.carrierModule ≠ ⊥) :
    (M.tensor M').slopeOfLattice = M.slopeOfLattice + M'.slopeOfLattice := by
  have rk_ne : (QL.moduleRank M.carrierModule : ℝ) ≠ 0 := by simpa [moduleRank_eq_zero_iff]
  have rk_ne' : (QL.moduleRank M'.carrierModule : ℝ) ≠ 0 := by simpa [moduleRank_eq_zero_iff]
  simp only [HermitianLattice.tensor, Metric.submoduleSlope,
    M.metric.deg_tensorSpan M'.metric M.finitelyGenerated M'.finitelyGenerated,
    rk_tensorSpan M.finitelyGenerated M'.finitelyGenerated, Nat.cast_mul]
  field_simp

/-- PAPER. (Tensor products) of P01 Lemma 10.5, second assertion. -/
theorem HermitianLattice.mu_wedge {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E (Fin δ) 𝕜) (hg : 1 ≤ g)
    (hr : g ≤ M.rank) :
    (M.wedge g).slopeOfLattice = g * M.slopeOfLattice := by
  have choose_ne : (M.rank.choose g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne'
  have rk_ne : (M.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have choose_mul : (M.rank : ℝ) * (M.rank - 1).choose (g - 1) = M.rank.choose g * g := by
    have succ_mul := Nat.add_one_mul_choose_eq (M.rank - 1) (g - 1)
    rw [Nat.sub_add_cancel hg, Nat.sub_add_cancel (hg.trans hr)] at succ_mul
    exact_mod_cast succ_mul
  simp only [HermitianLattice.wedge, Metric.submoduleSlope, M.metric.deg_exteriorPowerModule M.finitelyGenerated hg,
    rk_wedgeMod M.finitelyGenerated]
  field_simp
  linear_combination M.deg * choose_mul

namespace HermitianLattice

variable {J : Type} [Fintype J] [DecidableEq J] {σ : J → Type} [∀ j, Fintype (σ j)]
  {M : ∀ j, HermitianLattice E (σ j) 𝕜}

/-- (Tensor products) of P01 Lemma 10.5 for several factors. -/
theorem mu_pi (h : ∀ j, (M j).rank ≠ 0) :
    (HermitianLattice.pi M).slopeOfLattice = ∑ j, (M j).slopeOfLattice := by
  classical
  refine (pi_induction (P := fun M t => M.rank ≠ 0 ∧ M.slopeOfLattice = t) ?_ ?_ ?_ fun j => ⟨h j, rfl⟩).2
  · intro ι κ _ _ _ _ e M t h
    obtain ⟨hr, hd⟩ := M.rk_deg_reindex e
    exact ⟨hr.trans_ne h.1, (congrArg₂ (· / ·) hd (congrArg _ hr)).trans h.2⟩
  · intro ι _ _ _
    exact ⟨(rk_eq_card _).trans_ne Fintype.card_ne_zero, div_eq_zero_iff.2 (.inl deg_free_std)⟩
  · rintro ι κ _ _ _ _ M M' _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
    exact ⟨(rk_tensorSpan M.finitelyGenerated M'.finitelyGenerated).trans_ne (mul_ne_zero h h'),
      M.mu_tensor M' (moduleRank_eq_zero_iff.not.1 h) (moduleRank_eq_zero_iff.not.1 h')⟩

/-- The degree of a tensor product of lattices of rank one. -/
theorem deg_pi_of_rk_one (h : ∀ j, (M j).rank = 1) : (HermitianLattice.pi M).deg = ∑ j, (M j).deg := by
  have hr : QL.moduleRank (HermitianLattice.pi M).carrierModule = 1 :=
    (rk_tensorSpanOfFamily fun j => (M j).finitelyGenerated).trans (by simp [h])
  simpa [Metric.submoduleSlope, hr, h] using mu_pi (M := M) fun j => (h j).trans_ne one_ne_zero

end HermitianLattice

end QL
