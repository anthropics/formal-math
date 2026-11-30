/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Form.Integral
public import QL.Lattice.Slope.Hull
public import QL.P01.WeylLattice.Products
public import QLStatement.P01.Text.Three.Approx
import QL.P01.Shape.Dominance
import QL.NumberField.Place.Span
import QL.Lattice.Slope.PolygonOf

/-! # Weak duality and certificates (Theorem 15.12, Definition 15.13, Corollary 15.14) -/

public section

namespace QL

open Matrix NumberField Shape
open scoped MatrixOrder

variable {E : Type} [Field E] [NumberField E] {δ : ℕ} {ν : Shape δ} {U : HermitianLattice E (Fin δ)} [U.Full]
  {W : ℕ → U.Saturated}

/-- `x`, in the coordinates of `weylFull`, is a real unit flag vector for the metric `H` of `U_v` (Definition 15.10). -/
@[expose] def IsRealUnitFlag (ν : Shape δ) (H : Matrix (Fin δ) (Fin δ) ℝ) (x : SST ν → ℝ) : Prop :=
  IsUnitFlag ν.len H (castVec (algebraMap ℝ ℂ) ((yMat ν).map Int.cast *ᵥ x))

/-- The line `⨂_i ∧^(c_i) W_(c_i)` of Lemma 15.11 (b) in the coordinates of `weylFull`. -/
@[expose] noncomputable def flagLineFull (ν : Shape δ) (W : ℕ → U.Saturated) : Submodule (𝓞 E) (SST ν → E) :=
  preimageUnder ((yMat ν).map Int.cast) (flagLine ν W)

namespace IsFlagFor

variable (hW : IsFlagFor ν W)
include hW

theorem flagLineFull_le : flagLineFull ν W ≤ (weylFull ν U).carrierModule := fun _ hx => hW.isSat.le hx

theorem mapMat_flagLineFull : imageUnder ((yMat ν).map Int.cast) (flagLineFull ν W) = flagLine ν W :=
  le_antisymm (fun _ ⟨_, hx, e⟩ => e ▸ hx) fun _ hx =>
    have e := yMat_mulVec_coord (hW.isSat.le hx).2
    ⟨_, (e.symm ▸ hx : _ *ᵥ _ ∈ flagLine ν W), e⟩

theorem rk_flagLineFull : moduleRank (flagLineFull ν W) = 1 := by
  rw [← hW.rk_flagLine, ← hW.mapMat_flagLineFull, rk_imageUnder fun _ _ h => yMat_injective
    (h.trans (mulVec_zero _).symm)]

theorem deg_flagLineFull [IsTotallyReal E] :
    (weylFull ν U).metric.degree (flagLineFull ν W) = ν.eval fun g => U.metric.degree (W g).1 := by
  rw [← hW.deg_flagLine, ← hW.mapMat_flagLineFull]
  exact Metric.deg_pullBack _ yMat_injective ((weylFull ν U).fg_of_le hW.flagLineFull_le)

/-- The space `Y_v` is spanned by a real unit flag vector (proof of Theorem 15.12). -/
theorem exists_spanAt [IsTotallyReal E] (v : Place E) :
    ∃ x, IsRealUnitFlag ν (U.metric.gram v) x ∧ spanAt (flagLineFull ν W) v = Submodule.span ℝ {x} := by
  obtain ⟨p, hp, h0, e⟩ := hW.exists_line
  have hV : p ∈ V ν E := Submodule.subset_span hp
  obtain ⟨z, hz, hu⟩ := (hp.map v).exists_isUnitFlag (U.metric.posDef v) (mt (atPlace_eq_zero v).1 h0)
  have hY := yMat_mulVec_coord hV
  have hx : (yMat ν).map Int.cast *ᵥ (z • atPlace v fun Q : SST ν => p Q.1) = z • atPlace v p := by
    conv_rhs => rw [← hY, atPlace_mulVec, ← mulVec_smul]
    congr 1
    ext
    simp
  refine ⟨z • atPlace v fun Q => p Q.1, by rw [IsRealUnitFlag, hx]; exact hu, ?_⟩
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (atPlace_mem_spanAt ?_ v))) ?_
  · obtain ⟨n, hn, hm⟩ := exists_nsmul_mem (X := (weylLattice ν U).carrierModule) (span_weylLattice (U := U) ▸ hV :)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hn : (n : E) ≠ 0)]
    refine Submodule.subset_span (mem_preimageUnder.2 ?_)
    rw [mulVec_smul, hY, e]
    exact ⟨hm, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p)⟩
  · rw [finrank_spanAt, hW.rk_flagLineFull, finrank_span_singleton]
    exact fun h => smul_ne_zero hz.ne' (mt (atPlace_eq_zero v).1 h0) (by rw [← hx, h, mulVec_zero])

end IsFlagFor

omit [U.Full] in
theorem IsRealUnitFlag.form_eq_one {v : Place E} {x : SST ν → ℝ} (h : IsRealUnitFlag ν (U.metric.gram v) x) :
    x ⬝ᵥ (weylFull ν U).metric.gram v *ᵥ x = 1 := by
  have e : ((yMat ν).map (Int.cast : ℤ → E)).map v = (yMat ν).map Int.cast := by ext; simp
  have := h.2
  rw [hermitianProduct_ofReal, quad_apply] at this
  rwa [weylFull, HermitianLattice.pull, Metric.gram_pullBack_real, e, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

variable [IsTotallyReal E] {φ : Matrix (SST ν) (SST ν) E}

/-- Theorem 15.12, weak duality. -/
theorem weak_duality (hφ : (weylFull ν U).IsIntegralForm φ) {Ω : Place E → ℝ}
    (hΩ : ∀ v x, IsRealUnitFlag ν (U.metric.gram v) x → x ⬝ᵥ φ.map v *ᵥ x ≤ Real.exp (Ω v)) (hW : IsFlagFor ν W) :
    2 * ν.eval (fun g => U.metric.degree (W g).1) ≤ mean Ω := by
  have h1 := hW.rk_flagLineFull
  have := hφ.two_mul_mu_le hW.flagLineFull_le (fun e => by simp [e] at h1) (Ω := Ω) fun v y hy => ?_
  · rwa [Metric.submoduleSlope, h1, Nat.cast_one, div_one, hW.deg_flagLineFull] at this
  obtain ⟨x, hx, e⟩ := hW.exists_spanAt v
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (e ▸ hy : y ∈ Submodule.span ℝ {x})
  simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hx.form_eq_one]
  nlinarith [hΩ v x hx, mul_self_nonneg c]

/-- Theorem 15.12, last assertion. -/
theorem weak_duality_opNorm (hφ : (weylFull ν U).IsIntegralForm φ) (hW : IsFlagFor ν W) :
    2 * ν.eval (fun g => U.metric.degree (W g).1) ≤ Real.log ((weylFull ν U).formOperatorNorm φ) := by
  have h0 : (weylFull ν U).carrierModule ≠ ⊥ := fun e => by
    simpa [le_bot_iff.1 (e ▸ hW.flagLineFull_le)] using hW.rk_flagLineFull
  refine (weak_duality hφ (fun v x hx => ?_) hW).trans_eq (mean_const _)
  have := (weylFull ν U).leAt_opNorm φ v x (by
    simp [HermitianLattice.spaceAt_eq, HermitianLattice.fiber_eq_top])
  rwa [smul_mulVec, dotProduct_smul, hx.form_eq_one, smul_eq_mul, mul_one, ← Real.exp_log (hφ.opNorm_pos h0)] at this

/-- Definition 15.13 for the matrices of the forms in the bases `(y_Q)`; see `of_isCertificate` and
`exists_isCertificate`. -/
structure Certificate (U : HermitianLattice E (Fin δ)) (𝒲 : Finset U.Saturated) (η : ℝ) (m : ℕ)
    (φ : ∀ g : Inner δ, Matrix (SST (m • ω δ g.1)) (SST (m • ω δ g.1)) E) : Prop where
  two_le : 2 ≤ δ
  bot : ⊥ ∈ 𝒲
  top : ⊤ ∈ 𝒲
  η_pos : 0 < η
  η_le : η ≤ 1
  one_le : 1 ≤ m
  integral : ∀ g : Inner δ, (weylFull (m • ω δ g.1) U).IsIntegralForm (φ g)
  /-- (15.2) -/
  le : ∀ (g : Inner δ) (v : Place E),
    (φ g).map v ≤ Real.exp (2 * m * (U.polygonOf 𝒲 g.1 + η)) • (weylFull (m • ω δ g.1) U).metric.gram v

variable {𝒲 : Finset U.Saturated} {η : ℝ} {m : ℕ} {φ : ∀ g : Inner δ, Matrix (SST (m • ω δ g.1)) (SST (m • ω δ g.1)) E}

/-- Proof of Corollary 15.14: `deg W ≤ p_𝒲(g) + η` for a saturated submodule `W` of rank `g`; for `g ∈ {0, δ}`
the only ones are `0` and `U`. -/
theorem Certificate.deg_le (h : Certificate U 𝒲 η m φ) (W : U.Saturated) :
    U.degree.deg W ≤ U.polygonOf 𝒲 (U.degree.rk W) + η := by
  have hr : U.degree.rk ⊤ = δ := U.rk_fin
  have mem (hW : W ∈ 𝒲) : U.degree.deg W ≤ U.polygonOf 𝒲 (U.degree.rk W) + η := by
    linarith [U.degree.deg_le_polygonOf h.bot h.top hW, h.η_pos]
  obtain h0 | h0 := (moduleRank W.1).eq_zero_or_pos
  · exact mem (Sat.eq_bot_iff.2 (moduleRank_eq_zero_iff.1 h0) ▸ h.bot)
  obtain h1 | h1 := ((U.degree.rk_le_top W).trans_eq hr : moduleRank W.1 ≤ δ).eq_or_lt
  · exact mem (HermitianLattice.Saturated.eq_of_le_of_rk_le (le_top (a := W)) (hr.trans h1.symm).le ▸ h.top)
  have := weak_duality (ν := m • ω δ (moduleRank W.1)) (h.integral ⟨⟨_, h1⟩, h0⟩)
    (Ω := fun _ => 2 * m * (U.polygonOf 𝒲 (moduleRank W.1) + η))
    (fun v x hx => (quad_mono (h.le ⟨⟨_, h1⟩, h0⟩ v) x).trans_eq
      ((congrFun (map_smul ..) x).trans ((congrArg _ hx.form_eq_one).trans (mul_one _))))
    (isFlagFor_const m rfl)
  rw [mean_const, eval_smul, eval_ω_of_pos h0 h1.le, ← mul_assoc] at this
  exact le_of_mul_le_mul_left this (by have := h.one_le; positivity)

/-- Corollary 15.14: the lower bound holds because `𝒲` consists of saturated submodules; the concave function `p_𝒲 + η`
is an upper bound for all degrees, hence for `p_U`. -/
theorem Certificate.sound (h : Certificate U 𝒲 η m φ) {g : ℕ} (hg : g ≤ δ) :
    U.polygonOf 𝒲 g ≤ U.polygon g ∧ U.polygon g ≤ U.polygonOf 𝒲 g + η :=
  have le_rk : g ≤ U.degree.rk ⊤ := hg.trans U.rk_fin.ge
  have concave : ConcaveUpTo (U.degree.rk ⊤) fun g => U.polygonOf 𝒲 g + η := fun g hg => by
    linarith [U.degree.concave_polygonOf h.bot h.top g hg]
  ⟨U.degree.polygonOf_le_polygon h.bot h.top le_rk, U.degree.polygon_le concave h.deg_le le_rk⟩

/-! ## Certificates and their matrices in the bases `(y_Q)` -/

section
variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] (ν : Shape δ) (U : HermitianLattice E (Fin δ) 𝕜)

/-- PAPER. P01 Definition 15.10: `weylLattice` is the lattice of `IsWeyl`. -/
theorem isWeyl : IsWeyl ν U (weylLattice ν U) := ⟨rfl, fun _ => rfl⟩

theorem range_yMat_eq [U.Full] :
    LinearMap.range ((yMat ν).map (Int.cast : ℤ → E)).mulVecLin = (weylLattice ν U).span :=
  range_yMat.trans span_weylLattice.symm

theorem isWeyl_iff {ν : Shape δ} {U : HermitianLattice E (Fin δ) 𝕜} {L} : IsWeyl ν U L ↔ L = weylLattice ν U :=
  ⟨fun h => HermitianLattice.ext h.mod (Metric.ext (funext h.gram)), fun e => e ▸ isWeyl ν U⟩

end

/-- Theorem 15.12 for a form on `L_ν(U)` that is not written in the basis `(y_Q)`. -/
theorem weak_duality_weylLattice {ν : Shape δ} {φ} {W : ℕ → U.Saturated} (hφ : (weylLattice ν U).IsIntegralForm φ)
    (hW : IsFlagFor ν W) : let d : ℝ := ν.eval fun g => U.metric.degree (W g).1
    (∀ Ω : Place E → ℝ, (∀ v (p : Tab ν → ℝ), IsUnitFlag ν.len (U.metric.gram v) (fun A => p A) →
      p ⬝ᵥ φ.map v *ᵥ p ≤ Real.exp (Ω v)) → 2 * d ≤ mean Ω) ∧
        2 * d ≤ Real.log ((weylLattice ν U).formOperatorNorm φ) := by
  have inBasis : (weylFull ν U).IsIntegralForm ((yM ν _)ᵀ * φ * yM ν _) := hφ.pull yMat_injective fun _ => id
  have norm : (weylFull ν U).formOperatorNorm ((yM ν _)ᵀ * φ * yM ν _) = (weylLattice ν U).formOperatorNorm φ := by
    simp only [HermitianLattice.formOperatorNorm, weylFull, HermitianLattice.leAt_pull_iff (range_yMat_eq ν U)]
  refine ⟨fun Ω hΩ => weak_duality inBasis (fun v x hx => ?_) hW, norm ▸ weak_duality_opNorm inBasis hW⟩
  have entries : (yM ν E).map v = yM ν ℝ := by ext; simp
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, entries, form_pull]
  exact hΩ v _ hx

theorem Certificate.of_isCertificate {φ} (h : U.IsCertificate 𝒲 η m φ) :
    Certificate U 𝒲 η m fun g => (yM _ E)ᵀ * φ g.1 * yM _ E := by
  have forms (g : Inner δ) := h.forms g.1 g.2 g.1.2
  simp only [isWeyl_iff, exists_eq_left] at forms
  have integral (g : Inner δ) : (weylFull (m • ω δ g.1) U).IsIntegralForm ((yM _ E)ᵀ * φ g.1 * yM _ E) :=
    (forms g).1.pull yMat_injective fun _ => id
  refine ⟨h.rank, h.submodules.1, h.submodules.2, h.error.1, h.error.2, h.exponent, integral, fun g v => ?_⟩
  have bound := (HermitianLattice.leAt_pull_iff (hA := yMat_injective) (range_yMat_eq _ U)).2 ((forms g).2 v)
  exact (HermitianLattice.leAt_iff_le (weylFull _ U) ((integral g).symm.map v) ((Metric.isSymm _ rfl).smul _)).1
    bound

theorem Certificate.exists_isCertificate {ψ} (h : Certificate U 𝒲 η m ψ) :
    ∃ φ, U.IsCertificate 𝒲 η m φ ∧ ∀ g : Inner δ, ψ g = (yM _ E)ᵀ * φ g.1 * yM _ E := by
  choose! φ integral pull_eq using fun g (g₀ : 0 < g) (g₁ : g < δ) =>
    HermitianLattice.exists_pull_eq (range_yMat_eq (m • ω δ g) U) (h.integral ⟨⟨g, g₁⟩, g₀⟩)
  refine ⟨φ, ⟨h.two_le, ⟨h.bot, h.top⟩, ⟨h.η_pos, h.η_le⟩, h.one_le,
    fun g g₀ g₁ => ⟨_, isWeyl _ U, integral g g₀ g₁, fun v => ?_⟩⟩, fun g => (pull_eq g.1 g.2 g.1.2).symm⟩
  rw [← HermitianLattice.leAt_pull_iff (hA := yMat_injective) (range_yMat_eq _ U), pull_eq g g₀ g₁]
  exact fun x _ => quad_mono (h.le ⟨⟨g, g₁⟩, g₀⟩ v) x

end QL
