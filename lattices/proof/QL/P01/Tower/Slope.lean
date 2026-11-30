/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Tower.Restriction
import QL.Lattice.Hermitian.Degree.Extend
import QL.Lattice.Euclid.Basic
import QL.Num.Logs.Basic
import QL.NumberField.Ideal.Basic
import QL.Lattice.Hermitian.Degree.Laws

/-! # Slopes under restriction of scalars (Lemma 23.1 (b)-(d) and Lemma 23.2)

The statements hold for every pair of fields with the properties `FieldStep` of Lemma 23.1 (a); `fieldStep_theta` says
that E = E_N, E' = E_(N/2) and θ = θ₁ have them; the printed forms are `Tower.restriction` and `Tower.positiveSlope`.
The degree of E is N, and β is a basis of E^ι over E'. -/

namespace QL

open NumberField Module Matrix

variable {E' E : Type} [Field E'] [Field E] [Algebra E' E] {ι κ : Type} [Fintype κ] (β : Basis κ E' (ι → E)) (θ : E)

/-- The submodule θ₁ Y of Res M. -/
@[expose] public noncomputable def thetaMul (Y : Submodule (𝓞 E') (κ → E')) : Submodule (𝓞 E') (κ → E') :=
  imageUnder (mulMat β θ) Y

variable {θ} {s : E'} {Y : Submodule (𝓞 E') (κ → E')} {X : Submodule (𝓞 E) (ι → E)}

/-! ## Subspaces that θ₁ preserves -/

theorem span_thetaMul (Y : Submodule (𝓞 E') (κ → E')) : Submodule.span E' (thetaMul β θ Y : Set (κ → E')) =
    (Submodule.span E' (Y : Set (κ → E'))).map (mulMat β θ).mulVecLin := by
  rw [Submodule.map_span]
  rfl

section
variable (g : IsSqrtGen θ s)
include g

theorem mulMat_injective : Function.Injective (mulMat β θ).mulVec := fun c c' e => by
  obtain ⟨x, rfl⟩ := β.equivFun.surjective c
  obtain ⟨y, rfl⟩ := β.equivFun.surjective c'
  rw [mulMat_mulVec, mulMat_mulVec] at e
  rw [smul_right_injective _ g.ne_zero (β.equivFun.injective e)]

/-- A subspace over E' that θ₁ preserves is a subspace over E. -/
theorem resSpace_upSpan {S : Submodule E' (κ → E')} (hS : ∀ c ∈ S, mulMat β θ *ᵥ c ∈ S) :
    resSpace β (upSpan β S) = S := by
  refine le_antisymm ?_ fun c hc => ⟨_, Submodule.subset_span ⟨c, hc, rfl⟩, β.equivFun.apply_symm_apply c⟩
  rintro _ ⟨x, hx, rfl⟩
  change β.equivFun x ∈ S
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨c, hc, rfl⟩ := hx; rwa [LinearEquiv.apply_symm_apply]
  | zero => simp
  | add _ _ _ _ h h' => simpa using add_mem h h'
  | smul a x _ h =>
    obtain ⟨a, b, rfl⟩ := g.span a
    rw [add_smul, mul_smul, algebraMap_smul, algebraMap_smul, map_add, map_smul, map_smul, ← mulMat_mulVec]
    exact add_mem (S.smul_mem _ h) (S.smul_mem _ (hS _ h))

theorem mulMat_theta_sq (c : κ → E') :
    mulMat β θ *ᵥ mulMat β θ *ᵥ c = s • c := by
  obtain ⟨x, rfl⟩ := β.equivFun.surjective c
  rw [mulMat_mulVec, mulMat_mulVec, smul_smul, ← pow_two, ← g.sq, algebraMap_smul, map_smul]

/-- Y_E' ∩ θ₁ Y_E' is a vector space over E. -/
public theorem resSpace_upSpan_thetaInf (S : Submodule E' (κ → E')) :
    resSpace β (upSpan β (thetaInf β θ S)) = thetaInf β θ S :=
  resSpace_upSpan β g fun _ ⟨hc, d, hd, e⟩ => ⟨e ▸ (mulMat_theta_sq β g d).symm ▸ S.smul_mem _ hd, _, hc, rfl⟩

end

/-! ## Degrees -/

variable [NumberField E'] [NumberField E] [IsTotallyReal E'] [IsTotallyReal E] [Fintype ι] (h : Metric E ι)
  (M : HermitianLattice E ι) (g : FieldStep θ s)
include g

omit [IsTotallyReal E'] [IsTotallyReal E] [Fintype ι] in
public theorem rk_thetaMul (Y : Submodule (𝓞 E') (κ → E')) : moduleRank (thetaMul β θ Y) = moduleRank Y :=
  rk_imageUnder fun _ _ e => mulMat_injective β g.1 (e.trans (mulVec_zero _).symm)

omit [IsTotallyReal E'] [IsTotallyReal E] [Fintype ι] in
public theorem thetaMul_le (hY : Y ≤ resMod β X) : thetaMul β θ Y ≤ resMod β X := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hY hc
  exact ⟨_, X.smul_mem ⟨θ, g.integral⟩ hx, (mulMat_mulVec β _ x).symm⟩

public theorem Metric.deg_thetaMul (hY : Y.FG) :
    (h.res β).degree (thetaMul β θ Y) = (h.res β).degree Y - moduleRank Y * (Real.log 2 / finrank ℚ E) := by
  rw [thetaMul, (h.res β).deg_imageUnder_eq hY (h.res β) (u := fun v => v s), mul_div_assoc, g.mean_log]
  · intro v
    obtain ⟨w, rfl⟩ := g.exists_above v
    exact g.sq_place w ▸ sq_pos_iff.2 ((map_ne_zero w).2 g.ne_zero)
  · intro v x _
    simp only [Metric.squaredNormAt_real, atPlace_mulVec, h.dot_res_mulMat β g.1]

/-- Proof of 23.1 (b), last assertion: μ(θ₁ Y) = μ(Y) - (1 / N) log 2. -/
public theorem HermitianLattice.mu_thetaMul (hY : Y ≤ (M.res β).carrierModule) (h0 : Y ≠ ⊥) :
    (M.res β).metric.submoduleSlope (thetaMul β θ Y) =
      (M.res β).metric.submoduleSlope Y - Real.log 2 / finrank ℚ E := by
  have : (QL.moduleRank Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mt moduleRank_eq_zero_iff.1 h0)
  rw [Metric.submoduleSlope, Metric.submoduleSlope, rk_thetaMul β g, HermitianLattice.res_h,
    M.metric.deg_thetaMul β g ((M.res β).fg_of_le hY)]
  field_simp

/-- Proof of 23.1 (c): by Lemma 15.5 (a) over both rings, the normalized determinant of the common Euclidean lattice is
2^((1 - 1/N)/2) e^(-μ(M)) = 2^((1 - 2/N)/2) e^(-μ(Res M)). -/
private theorem nd_res (h0 : M.carrierModule ≠ ⊥) :
    (2 : ℝ) ^ ((1 - 1 / (finrank ℚ E : ℝ)) / 2) * Real.exp (-M.slopeOfLattice) =
    2 ^ ((1 - 2 / (finrank ℚ E : ℝ)) / 2) * Real.exp (-(M.res β).slopeOfLattice) := by
  have h2 := g.finrank
  have h' : (M.res β).carrierModule ≠ ⊥ := mt moduleRank_eq_zero_iff.2 (by
    have := mt moduleRank_eq_zero_iff.1 h0
    have := rk_resMod β h2 M.carrierModule
    change moduleRank (resMod β M.carrierModule) ≠ 0
    omega)
  have e : Euclid.normalizedDet (M.metric.euclid M.carrierModule) =
      Euclid.normalizedDet ((M.res β).metric.euclid (M.res β).carrierModule) := by
    rw [Euclid.normalizedDet, Euclid.normalizedDet, M.metric.rk_euclid, (M.res β).metric.rk_euclid, ← Metric.covol,
      ← Metric.covol, show (M.res β).metric.covol (M.res β).carrierModule = _ from
        M.metric.covol_res β h2 M.finitelyGenerated,
          show moduleRank (M.res β).carrierModule = _ from rk_resMod β h2 M.carrierModule,
          ← finrank_mul_finrank ℚ E' E, h2]
    ring_nf
  rwa [g.nd_up M.metric M.finitelyGenerated h0, g.nd_down (M.res β).metric (M.res β).finitelyGenerated h'] at e

/-- Proof of 23.1 (c): μ(Res M) = μ(M) - log 2 / (2N). -/
public theorem HermitianLattice.mu_res (h0 : M.carrierModule ≠ ⊥) :
    (M.res β).slopeOfLattice = M.slopeOfLattice - Real.log 2 / (2 * finrank ℚ E) := by
  logs [nd_res β M g h0]

variable {M}

omit [IsTotallyReal E'] g in
theorem upSpan_le_span {S : Submodule E' (κ → E')} (hS : S ≤ (M.res β).span) : upSpan β S ≤ M.span := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  have := hS hc
  rwa [HermitianLattice.span, HermitianLattice.res, span_resMod, ← β.equivFun.apply_symm_apply c,
    equivFun_mem_resSpace] at this

/-! ## Lines (Lemma 23.1 (d)) -/

omit [IsTotallyReal E'] [IsTotallyReal E] [Fintype ι] [Fintype κ] in
/-- Proof of 23.1 (d): Nm(𝔞' 𝓞) = Nm(𝔞')². -/
private theorem absNorm_extended (𝔞 : FractionalIdealOf E') :
    FractionalIdeal.absNorm (FractionalIdeal.extendedHom E (𝓞 E) 𝔞) = FractionalIdeal.absNorm 𝔞 ^ 2 :=
  g.finrank ▸ absNorm_extend 𝔞

omit [IsTotallyReal E'] in
/-- Proof of 23.1 (d): |y|_v'² = ½ (|y|_v₁² + |y|_v₂²) ≥ |y|_v₁ |y|_v₂. -/
private theorem normAt_mul_normAt_le {v₁ v₂ : Place E} (hv : v₁.below E' = v₂.below E') (hne : v₁ ≠ v₂) (y : ι → E) :
    h.normAt v₁ y * h.normAt v₂ y ≤ (h.res β).normAt (v₁.below E') (β.equivFun y) ^ 2 := by
  classical
  rw [Metric.normAt_sq, Metric.squaredNormAt_eq_bilinearAt, Metric.bil_res, g.above_eq hv hne, Finset.sum_pair hne,
    ← h.squaredNormAt_eq_bilinearAt, ← h.squaredNormAt_eq_bilinearAt, ← h.normAt_sq, ← h.normAt_sq]
  nlinarith [sq_nonneg (h.normAt v₁ y - h.normAt v₂ y)]

omit [IsTotallyReal E'] in
/-- Proof of 23.1 (d): mean_v log |y|_v ≤ mean_v' log |y|_v'. -/
private theorem mean_log_normAt_le {y : ι → E} (hy : y ≠ 0) : (mean fun v => Real.log (h.normAt v y)) ≤
    mean fun v' => Real.log ((h.res β).normAt v' (β.equivFun y)) := by
  classical
  have e (v' : Place E') : ∑ v ∈ v'.above E, Real.log (h.normAt v y) ≤
      2 * Real.log ((h.res β).normAt v' (β.equivFun y)) := by
    obtain ⟨v₁, rfl⟩ := g.exists_above v'
    obtain ⟨v₂, hv, hne⟩ := g.exists_other v₁
    rw [g.above_eq hv hne, Finset.sum_pair hne]
    logs [normAt_mul_normAt_le β h g hv hne y, h.normAt_pos v₁ hy, h.normAt_pos v₂ hy]
  rw [mean, mean, ← Place.sum_sum_above (E' := E'), ← finrank_mul_finrank ℚ E' E, g.finrank, Nat.cast_mul,
    Nat.cast_ofNat, mul_comm, ← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀' two_pos).2 ?_) degree_pos.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v' _ => e v'

/-- Proof of 23.1 (d): for a line ℓ' of Res M the line ℓ = M ∩ E ℓ' has deg ℓ ≥ deg ℓ'. -/
public theorem HermitianLattice.deg_le_deg_cut_upSpan (l : (M.res β).Saturated) (hl : QL.moduleRank l.1 = 1) :
    QL.moduleRank (M.intersection (upSpan β l.span)) = 1 ∧ (M.res β).metric.degree l.1 ≤
      M.metric.degree (M.intersection (upSpan β l.span)) := by
  obtain ⟨c, hc, h0⟩ := (Submodule.ne_bot_iff _).1
    (mt moduleRank_eq_zero_iff.2 (hl ▸ one_ne_zero : QL.moduleRank l.1 ≠ 0))
  obtain ⟨𝔞, h𝔞, eq_line⟩ := exists_eq_idealLine ((M.res β).fg_of_le l.2.le) hl (Submodule.subset_span hc) h0
  obtain ⟨y, rfl⟩ := β.equivFun.surjective c
  have hy : y ≠ 0 := fun h => h0 (h ▸ map_zero _)
  have hS : upSpan β l.span = Submodule.span E {y} := by
    refine le_antisymm (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.subset_span ⟨_, Submodule.subset_span hc, β.equivFun.symm_apply_apply y⟩))
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
      (Submodule.span_le.2 (fun _ h => idealLine_le_span 𝔞 (eq_line.le h)) hc)
    rw [map_smul, LinearEquiv.symm_apply_apply, ← algebraMap_smul E]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)
  have h1 : QL.moduleRank (M.intersection (upSpan β l.span)) = 1 := by
    rw [M.rk_intersection (upSpan_le_span β l.span_le), hS, finrank_span_singleton hy]
  have h𝔟 : FractionalIdeal.extendedHom E (𝓞 E) 𝔞 ≠ 0 := mt (FractionalIdeal.extendedHom_eq_zero_iff _ _).1 h𝔞
  have sublattice : idealLine (FractionalIdeal.extendedHom E (𝓞 E) 𝔞) y ≤ M.intersection (upSpan β l.span) := by
    refine le_inf ?_ fun _ hx => hS ▸ idealLine_le_span _ hx
    rw [idealLine, Submodule.map_le_iff_le_comap, FractionalIdeal.coe_extendedHom_eq_span, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    change algebraMap E' E a • y ∈ M.carrierModule
    rw [algebraMap_smul, ← equivFun_mem_resMod β, map_smul]
    exact l.2.le (eq_line.ge (smul_mem_idealLine ha _))
  have finite_index := M.metric.deg_le_of_rk_eq (M.fg_of_le (M.intersection_le _)) sublattice
    ((isPseudoBasis_idealLine h𝔟 hy).rk_eq.trans h1.symm)
  refine ⟨h1, ?_⟩
  calc (M.res β).metric.degree l.1
      = -(2 / finrank ℚ E) * Real.log (FractionalIdeal.absNorm 𝔞) -
          mean fun v' => Real.log ((M.metric.res β).normAt v' (β.equivFun y)) := by
        rw [eq_line, HermitianLattice.res_h, Metric.deg_idealLine _ h𝔞 h0, ← finrank_mul_finrank ℚ E' E, g.finrank]
        push_cast
        field_simp
    _ ≤ -(2 / finrank ℚ E) * Real.log (FractionalIdeal.absNorm 𝔞) - mean fun v => Real.log (M.metric.normAt v y) :=
        sub_le_sub_left (mean_log_normAt_le β M.metric g hy) _
    _ = M.metric.degree (idealLine (FractionalIdeal.extendedHom E (𝓞 E) 𝔞) y) := by
        rw [Metric.deg_idealLine _ h𝔟 hy, absNorm_extended g, Rat.cast_pow, Real.log_pow]
        ring
    _ ≤ _ := finite_index

/-! ## Saturated submodules of positive slope (Lemma 23.2)

Here Y' = `(M.res β).satOf (thetaMul β θ Y.1)` is the saturation of θ₁ Y, and Z = `thetaInf β θ Y.span`. -/

omit [IsTotallyReal E'] [IsTotallyReal E] in
/-- Proof of 23.2: Z is a vector space over E, and its dimension over E' is even. -/
private theorem finrank_thetaInf (S : Submodule E' (κ → E')) :
    finrank E' (thetaInf β θ S) = 2 * finrank E (upSpan β (thetaInf β θ S)) := by
  have : FiniteDimensional E' E := FiniteDimensional.right ℚ E' E
  rw [← g.finrank, ← finrank_resSpace β, resSpace_upSpan_thetaInf β g.1]

omit [IsTotallyReal E'] g in
/-- Proof of 23.2: Y ∩ Y' = Res M ∩ Z. -/
private theorem inf_satOf_thetaMul (Y : (M.res β).Saturated) :
    (Y ⊓ (M.res β).saturationOf (thetaMul β θ Y.1)).1 = (M.res β).intersection (thetaInf β θ Y.span) := by
  ext c
  rw [Sat.coe_inf, Submodule.mem_inf, mem_satOf, linearSpan, span_thetaMul]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, Submodule.subset_span a, c⟩, fun ⟨a, b, c⟩ => ⟨Y.2.mem _ a b, a, c⟩⟩

omit [IsTotallyReal E'] g in
private theorem upSpan_thetaInf_le (Y : (M.res β).Saturated) : upSpan β (thetaInf β θ Y.span) ≤ M.span :=
  upSpan_le_span β (inf_le_left.trans Y.span_le)

omit [IsTotallyReal E'] in
/-- Proof of 23.2: dim Z + rk (Y + Y') = rk Y + rk Y. -/
private theorem finrank_thetaInf_add (Y : (M.res β).Saturated) :
    finrank E' (thetaInf β θ Y.span) + moduleRank (Y.1 ⊔ ((M.res β).saturationOf (thetaMul β θ Y.1)).1) =
      moduleRank Y.1 + moduleRank Y.1 := by
  have e := moduleRank_inf_add_sup Y.1 ((M.res β).saturationOf (thetaMul β θ Y.1)).1
  rwa [← Sat.coe_inf, inf_satOf_thetaMul,
    (M.res β).rk_intersection (S := thetaInf β θ Y.span) (inf_le_left.trans Y.span_le),
    (M.res β).rk_satOf (thetaMul_le β g Y.2.le), rk_thetaMul β g] at e

/-- Proof of 23.2: deg Y' ≥ deg Y - (1 / N) rk Y log 2, by 23.1 (b) and (Index). -/
private theorem le_deg_satOf_thetaMul (Y : (M.res β).Saturated) (h0 : Y.1 ≠ ⊥) :
    (M.res β).metric.degree Y.1 - moduleRank Y.1 * (Real.log 2 / finrank ℚ E) ≤
      (M.res β).metric.degree ((M.res β).saturationOf (thetaMul β θ Y.1)).1 := by
  refine le_trans (le_of_eq ?_) ((M.res β).deg_le_satOf (thetaMul_le β g Y.2.le))
  have : (moduleRank Y.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mt moduleRank_eq_zero_iff.1 h0)
  have e := M.mu_thetaMul β g Y.2.le h0
  rw [Metric.submoduleSlope, Metric.submoduleSlope, rk_thetaMul β g, div_eq_iff this] at e
  rw [e]
  field_simp

/-- Proof of 23.2: deg Res M = -(2 / N) log 2, by 23.1 (c). -/
private theorem deg_res (hr : M.rank = 2) (hd : M.deg = 0) : (M.res β).deg = -(2 * (Real.log 2 / finrank ℚ E)) := by
  have e := M.mu_res β g (mt moduleRank_eq_zero_iff.2 (hr.trans_ne two_ne_zero))
  rw [HermitianLattice.slopeOfLattice, HermitianLattice.slopeOfLattice, Metric.submoduleSlope, Metric.submoduleSlope,
    ← HermitianLattice.deg, ← HermitianLattice.deg, ← HermitianLattice.rank, hd, M.rk_res β g.finrank, hr] at e
  push_cast at e
  linear_combination 4 * e

/-- Proof of 23.2, the display (23.1): if Y + Y' has rank four, then
deg (Y ∩ Y') ≥ deg Y + deg Y' - deg Res M ≥ 2 deg Y - (1 / N) (rk Y - 2) log 2. -/
private theorem HermitianLattice.res_plane (hr : M.rank = 2) (hd : M.deg = 0) (Y : (M.res β).Saturated) (h0 : Y.1 ≠ ⊥)
    {Y' : (M.res β).Saturated} (hY' : Y' = (M.res β).saturationOf (thetaMul β θ Y.1))
    (h4 : QL.moduleRank (Y.1 ⊔ Y'.1) = 4) :
    (M.res β).metric.degree Y.1 + (M.res β).metric.degree Y'.1 - (M.res β).deg ≤ (M.res β).metric.degree (Y ⊓ Y').1 ∧
      2 * (M.res β).metric.degree Y.1 - (QL.moduleRank Y.1 - 2) * (Real.log 2 / finrank ℚ E) ≤
        (M.res β).metric.degree Y.1 + (M.res β).metric.degree Y'.1 - (M.res β).deg := by
  have top : Y ⊔ Y' = ⊤ := HermitianLattice.Saturated.eq_of_le_of_rk_le le_top <| by
    rw [Sat.sup_eq, (M.res β).rk_satOf (sup_le Y.2.le Y'.2.le), h4]
    exact ((M.rk_res β g.finrank).trans (by rw [hr])).le
  have h₁ := (M.res β).deg_add_deg_le Y Y'
  have h₂ := le_deg_satOf_thetaMul β g Y h0
  rw [top] at h₁
  exact ⟨sub_le_iff_le_add.2 h₁, by rw [deg_res β g hr hd, hY']; linarith⟩

/-- Proof of 23.2: Lemma 23.1 (c) for a line ℓ in place of M. -/
private theorem deg_line {S : Submodule E (ι → E)} (hl : moduleRank (M.intersection S) = 1) :
    M.metric.degree (M.intersection S) = (M.res β).metric.submoduleSlope (resMod β (M.intersection S)) +
      Real.log 2 / (2 * finrank ℚ E) := by
  have e := (M.saturatedCut S).asLattice.mu_res β g (mt moduleRank_eq_zero_iff.2 (hl.trans_ne one_ne_zero))
  have e' : (M.saturatedCut S).asLattice.slopeOfLattice = M.metric.degree (M.intersection S) :=
    (congrArg (fun n : ℕ => M.metric.degree (M.intersection S) / n) hl).trans (by simp)
  exact e'.symm.trans (sub_eq_iff_eq_add.1 e.symm)

/-- Proof of 23.2, rk Y = 2: if Z were zero, (23.1) would give 0 ≥ 2 deg Y; hence Z = Y_E' has dimension one over E,
Y = Res ℓ, as Y is saturated, and deg ℓ > μ(Y). -/
private theorem HermitianLattice.mu_lt_deg_cut_of_rk_two (hr : M.rank = 2) (hd : M.deg = 0) (Y : (M.res β).Saturated)
    (two : QL.moduleRank Y.1 = 2) (hY : 0 < (M.res β).metric.submoduleSlope Y.1) :
    QL.moduleRank (M.intersection (upSpan β Y.span)) = 1 ∧
      (M.res β).metric.submoduleSlope Y.1 < M.metric.degree (M.intersection (upSpan β Y.span)) := by
  have h0 : Y.1 ≠ ⊥ := mt moduleRank_eq_zero_iff.2 (by omega)
  have deg_pos : 0 < (M.res β).metric.degree Y.1 := (div_pos_iff_of_pos_right (Nat.cast_pos.2 (by omega))).1 hY
  have even := finrank_thetaInf β g Y.span
  have dim := finrank_thetaInf_add β g Y
  have le : finrank E' (thetaInf β θ Y.span) ≤ QL.moduleRank Y.1 := Submodule.finrank_mono inf_le_left
  have ne_zero : finrank E' (thetaInf β θ Y.span) ≠ 0 := fun zero => by
    obtain ⟨upper, lower⟩ := res_plane β g hr hd Y h0 rfl (by omega)
    have plane := lower.trans upper
    rw [inf_satOf_thetaMul, Submodule.finrank_eq_zero.1 zero, show (M.res β).intersection ⊥ = ⊥ from inf_bot_eq _,
      Metric.deg_bot, two] at plane
    push_cast at plane
    linarith
  have eq_span : thetaInf β θ Y.span = Y.span :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (show QL.moduleRank Y.1 ≤ _ by omega)
  have line : QL.moduleRank (M.intersection (upSpan β Y.span)) = 1 := by
    rw [← eq_span, M.rk_intersection (upSpan_thetaInf_le β Y)]
    omega
  have res_line : resMod β (M.intersection (upSpan β Y.span)) = Y.1 := by
    rw [← M.res_cut, ← eq_span, resSpace_upSpan_thetaInf β g.1, eq_span]
    exact congrArg Subtype.val Y.saturatedCut_span
  refine ⟨line, ?_⟩
  rw [deg_line β g line, res_line]
  exact lt_add_of_pos_right _ (div_pos (Real.log_pos one_lt_two) (mul_pos two_pos degree_pos))

/-- Proof of 23.2, rk Y = 3: the dimension of Z over E' is at least 3 + 3 - 4 and at most three, so it is two; then Z
has dimension one over E, Y ∩ Y' = Res ℓ, Y + Y' has rank four, and deg ℓ ≥ μ(Y). -/
private theorem HermitianLattice.mu_le_deg_cut_of_rk_three (hr : M.rank = 2) (hd : M.deg = 0) (Y : (M.res β).Saturated)
    (three : QL.moduleRank Y.1 = 3) (hY : 0 < (M.res β).metric.submoduleSlope Y.1) :
    QL.moduleRank (M.intersection (upSpan β (thetaInf β θ Y.span))) = 1 ∧
      (M.res β).metric.submoduleSlope Y.1 ≤ M.metric.degree (M.intersection (upSpan β (thetaInf β θ Y.span))) := by
  have even := finrank_thetaInf β g Y.span
  have dim := finrank_thetaInf_add β g Y
  have le : finrank E' (thetaInf β θ Y.span) ≤ QL.moduleRank Y.1 := Submodule.finrank_mono inf_le_left
  have le_four : QL.moduleRank (Y.1 ⊔ ((M.res β).saturationOf (thetaMul β θ Y.1)).1) ≤ 4 :=
    (moduleRank_mono (sup_le Y.2.le ((M.res β).saturationOf _).2.le)).trans_eq
    ((M.rk_res β g.finrank).trans (by rw [hr]))
  have two : finrank E' (thetaInf β θ Y.span) = 2 := by omega
  have line : QL.moduleRank (M.intersection (upSpan β (thetaInf β θ Y.span))) = 1 := by
    rw [M.rk_intersection (upSpan_thetaInf_le β Y)]
    omega
  obtain ⟨upper, lower⟩ := res_plane β g hr hd Y (mt moduleRank_eq_zero_iff.2 (by omega)) rfl (by omega)
  have plane := lower.trans upper
  rw [inf_satOf_thetaMul, ← resSpace_upSpan_thetaInf β g.1, M.res_cut, three] at plane
  refine ⟨line, ?_⟩
  calc (M.res β).metric.submoduleSlope Y.1 ≤ 3 * (M.res β).metric.submoduleSlope Y.1 := by linarith
    _ = (M.res β).metric.degree Y.1 := by
      rw [Metric.submoduleSlope, three]
      push_cast
      ring
    _ ≤ 1 / 2 * (M.res β).metric.degree (resMod β (M.intersection (upSpan β (thetaInf β θ Y.span)))) +
        Real.log 2 / (2 * finrank ℚ E) := by
      rw [mul_comm 2, ← div_div]
      push_cast at plane
      linarith
    _ = _ := by
      rw [deg_line β g line, Metric.submoduleSlope, rk_resMod β g.finrank, line]
      push_cast
      ring

/-- Proof of 23.2, the three cases. The space `lineSpace β θ Y.span` has dimension one over E (for rk Y = 3 it is
Y_E' ∩ θ₁ Y_E', by `resSpace_upSpan_thetaInf`), and its intersection ℓ with M is a line with deg ℓ ≥ μ(Y). -/
public theorem HermitianLattice.mu_le_deg_cut_lineSpace (hr : M.rank = 2) (hd : M.deg = 0) (Y : (M.res β).Saturated)
    (h0 : Y ≠ ⊥) (h1 : Y ≠ ⊤) (hY : 0 < (M.res β).metric.submoduleSlope Y.1) :
    finrank E (lineSpace β θ Y.span) = 1 ∧ QL.moduleRank (M.intersection (lineSpace β θ Y.span)) = 1 ∧
      (M.res β).metric.submoduleSlope Y.1 ≤ M.metric.degree (M.intersection (lineSpace β θ Y.span)) := by
  have le_span : lineSpace β θ Y.span ≤ M.span := by
    unfold lineSpace
    split_ifs
    exacts [upSpan_le_span β Y.span_le, upSpan_thetaInf_le β Y]
  rw [← M.rk_intersection le_span, and_self_left]
  have lt_four : QL.moduleRank Y.1 < 4 :=
    ((M.res β).degree.rk_strictMono h1.lt_top).trans_eq ((M.rk_res β g.finrank).trans (by rw [hr]))
  have pos : 0 < QL.moduleRank Y.1 :=
    Nat.pos_of_ne_zero (mt moduleRank_eq_zero_iff.1 (mt Sat.eq_bot_iff.2 h0))
  rw [lineSpace, show finrank E' Y.span = QL.moduleRank Y.1 from rfl]
  obtain h | h | h : QL.moduleRank Y.1 = 1 ∨ QL.moduleRank Y.1 = 2 ∨ QL.moduleRank Y.1 = 3 := by omega
  · simpa [h, Metric.submoduleSlope] using HermitianLattice.deg_le_deg_cut_upSpan β g Y h
  · rw [ite_eq_left h.le]
    exact (mu_lt_deg_cut_of_rk_two β g hr hd Y h hY).imp_right le_of_lt
  · rw [ite_eq_right (by omega)]
    exact mu_le_deg_cut_of_rk_three β g hr hd Y h hY

end QL
