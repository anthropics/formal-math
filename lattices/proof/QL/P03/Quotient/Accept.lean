/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Background.Nu
import Mathlib.MeasureTheory.Function.Floor
public import QL.Prob.Test.Accept
import QL.Prob.Measure.Density
import QL.Prob.Uniform.Measure
import QL.Lattice.Gauss.Op.Modulo
public import QL.Lattice.Euclid.Integer.Columns
import QL.Lattice.Torus.Character
import QL.Prob.Measure.Interval

/-! # Paper 3, Section 6: acceptance functions, functions on tori, rounding to the grid

Functions on `V / Λ` are `Λ`-periodic functions on `V`; `unif Λ` is the law of a point that is uniform modulo `Λ`. -/

public section

namespace QL

open P02 Euclid MeasureTheory ProbabilityTheory Real Module Matrix
open scoped InnerProductSpace

namespace P03

export Euclid (IsFullRankLattice latM isFullRankLattice_latM dual_latM mem_latM_iff_mulVec)

instance {V : Type} {f : V → ℝ} {z : V} : IsFiniteMeasure (answerLaw f z) := ⟨by simp [answerLaw]⟩

theorem integral_answerLaw {V : Type} {f : V → ℝ} {z : V} (h0 : 0 ≤ f z) (h1 : f z ≤ 1) (g : Bool → ℝ) :
    ∫ χ, g χ ∂answerLaw f z = g true * f z + g false * (1 - f z) := by
  rw [integral_fintype .of_finite]
  simp [answerLaw, measureReal_def, h0, h1, mul_comm]

theorem cube_eq_pi (m : ℕ) : cube m = Measure.pi fun _ => volume.restrict (Set.Ico (0 : ℝ) 1) :=
  Measure.restrict_pi_pi ..

instance {m : ℕ} : IsProbabilityMeasure (cube m) := ⟨by simp [cube, volume_pi_Ico]⟩

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Λ : Submodule ℤ V} {d : V}

/-- The density of `ν_s` modulo `Λ`. -/
@[expose] noncomputable def wrapped (Λ : Submodule ℤ V) (s : ℝ) (z : V) : ℝ :=
  covolume Λ / s ^ finrank ℝ V * rhoCoset s Λ z

theorem chr_eq_cexp (d z : V) : chr d z = Complex.exp (2 * π * Complex.I * ⟪-d, z⟫_ℝ) := by
  rw [chr, inner_neg_left]
  congr 1
  push_cast
  ring

theorem chr_add_right (d x y : V) : chr d (x + y) = chr d x * chr d y := by
  rw [chr, chr, chr, ← Complex.exp_add, inner_add_right]
  congr 1
  push_cast
  ring

theorem chr_comm (d z : V) : chr d z = chr z d := by rw [chr, chr, real_inner_comm]

theorem chr_add_left (d d' z : V) : chr (d + d') z = chr d z * chr d' z := by simp only [chr_comm _ z, chr_add_right]

@[simp] theorem chr_zero_left (z : V) : chr 0 z = 1 := by simp [chr]

@[simp] theorem norm_chr (d z : V) : ‖chr d z‖ = 1 := by rw [chr, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem conj_chr (d z : V) : starRingEnd ℂ (chr d z) = chr (-d) z := by simp [chr, ← Complex.exp_conj, map_ofNat]

theorem re_chr (d z : V) : (chr d z).re = cos (2 * π * ⟪d, z⟫_ℝ) := by
  rw [chr, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, cos_neg]

@[fun_prop] theorem continuous_chr (d : V) : Continuous (chr d) := by
  unfold chr
  fun_prop

theorem chr_eq_one {z : V} {j : ℤ} (h : ⟪d, z⟫_ℝ = j) : chr d z = 1 := by
  rw [chr, h, Complex.exp_eq_one_iff]
  exact ⟨-j, by push_cast; ring⟩

theorem periodic_chr (hd : d ∈ dual Λ) : Periodic Λ (chr d) :=
  funext (chr_eq_cexp d) ▸ periodic_cexp (neg_mem hd)

theorem periodic_wrapped {s : ℝ} : Periodic Λ (wrapped Λ s) :=
  fun y hy x => congrArg (_ * ·) (periodic_tsum (gaussianWeight s) y hy x)

variable [FiniteDimensional ℝ V]

@[simp] theorem rowMap_apply {m : ℕ} (g : Fin m → V) (x : V) (i : Fin m) : rowMap g x i = ⟪g i, x⟫_ℝ := rfl

theorem spans_lat {ι : Type} [Finite ι] (b : Basis ι ℝ V) : IsFullRankLattice (spannedLattice b) :=
  ⟨isLat_span b.linearIndependent, (Submodule.span_span_of_tower ..).trans b.span_eq⟩

variable [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
theorem IsAcceptOn.comp_isometry {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [MeasurableSpace V'] [BorelSpace V'] {Λ' : Submodule ℤ V'} (e : V ≃ₗᵢ[ℝ] V') (he : ∀ v ∈ Λ, e v ∈ Λ') {a : V' → ℝ}
    (ha : IsAcceptOn Λ' a) : IsAcceptOn Λ (a ∘ e) :=
  ⟨ha.toIsAcceptanceFunction.comp e.continuous.measurable, fun y hy x => by simp only [Function.comp, map_add,
    ha.per _ (he y hy)]⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The law of a periodic function depends only on the law modulo `Λ`. -/
private theorem map_eq_of_map_pr {α : Type} [MeasurableSpace α] {g : V → α} (hg : Measurable g) (per : Periodic Λ g)
    {μ ν : Measure V} (h : μ.map (pr Λ) = ν.map (pr Λ)) : μ.map g = ν.map g := by
  have e := congrArg (Measure.map fun t : Torus Λ => g t.out) h
  simpa only [Measure.map_map (per.measurable_out hg) measurable_pr, Function.comp_def, per.out] using e

end

end P03

/-! ## Lattices of full rank: the density `wrapped`, uniform points -/

namespace Euclid.IsFullRankLattice

open P03

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Λ : Submodule ℤ V}

section
variable (h : IsFullRankLattice Λ) {s : ℝ} (hs : 0 < s)
include h hs

theorem summable_gaussianWeight_dual : Summable fun y : Euclid.dual Λ => gaussianWeight s⁻¹ (y : V) := by
  simpa using summable_rho h.dual.isLattice (inv_pos.2 hs) 0

/-- Poisson summation. -/
theorem wrapped_eq (z : V) :
    (wrapped Λ s z : ℂ) = ∑' y : Euclid.dual Λ, gaussianWeight s⁻¹ (y : V) * chr y.1 z := by
  have := h.isLattice.covol_pos
  rw [wrapped, Complex.ofReal_mul, rhoCoset_poisson h.isLattice hs (h.top ▸ Submodule.mem_top), ← mul_assoc,
    ← Complex.ofReal_mul, h.rk_eq, show covolume Λ / s ^ finrank ℝ V * (s ^ finrank ℝ V / covolume Λ) = 1 by field_simp,
    Complex.ofReal_one, one_mul, ← (Equiv.neg _).tsum_eq]
  exact tsum_congr fun y => by simp [chr_eq_cexp, gaussianWeight]

theorem wrapped_pos (z : V) : 0 < wrapped Λ s z :=
  mul_pos (div_pos h.isLattice.covol_pos (pow_pos hs _)) (rhoCoset_pos h.isLattice hs _)

theorem wrapped_le (z : V) : wrapped Λ s z ≤ gaussianMass s⁻¹ (Euclid.dual Λ : Set V) := by
  rw [← Complex.ofReal_re (wrapped Λ s z), h.wrapped_eq hs]
  refine (Complex.re_le_norm _).trans (tsum_of_norm_bounded (h.summable_gaussianWeight_dual hs).hasSum fun y => ?_)
  simp [abs_of_pos (gaussianWeight_pos _ _)]

theorem continuous_wrapped : Continuous (wrapped Λ s) := by
  have e : wrapped Λ s = fun z => (∑' y : Euclid.dual Λ, gaussianWeight s⁻¹ (y : V) * chr y.1 z).re :=
    funext fun z => by rw [← h.wrapped_eq hs, Complex.ofReal_re]
  rw [e]
  refine Complex.continuous_re.comp (continuous_tsum (fun y => by fun_prop)
    (h.summable_gaussianWeight_dual hs) fun y z => ?_)
  simp [abs_of_pos (gaussianWeight_pos _ _)]

end

variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ} {s : ℝ}

theorem exists_domain (h : IsFullRankLattice Λ) :
    ∃ F, IsAddFundamentalDomain Λ F volume ∧ unif Λ = volume[|F] := by
  obtain ⟨_, _⟩ := h.isZLattice
  have ex : ∃ F, IsAddFundamentalDomain Λ F volume := (exists_isAddFundamentalDomain Λ).imp fun _ hF => hF.2.2
  exact ⟨_, ex.choose_spec, dite_eq_left ex⟩

theorem isProbabilityMeasure_unif (h : IsFullRankLattice Λ) : IsProbabilityMeasure (unif Λ) := by
  obtain ⟨_, _⟩ := h.isZLattice
  obtain ⟨F, hF, e⟩ := h.exists_domain
  exact e ▸ isProbabilityMeasure_cond hF

/-- The image of `unif Λ` in `V / Λ` is the Haar probability measure `dz`. -/
theorem map_pr_unif (h : IsFullRankLattice Λ) : (unif Λ).map (pr Λ) = haar Λ := by
  obtain ⟨_, _⟩ := h.isZLattice
  obtain ⟨F, hF, e⟩ := h.exists_domain
  exact e ▸ map_pr_cond hF

/-- The uniform distribution modulo `Λ` is invariant under translations. -/
theorem map_unif_add (h : IsFullRankLattice Λ) {α : Type} [MeasurableSpace α] {g : V → α} (hg : Measurable g)
    (per : Periodic Λ g) (y : V) : (unif Λ).map (fun z => g (z + y)) = (unif Λ).map g := by
  obtain ⟨_, _⟩ := h.isZLattice
  have shift : ((unif Λ).map (· + y)).map (pr Λ) = ((unif Λ).map (pr Λ)).map (· + pr Λ y) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← Function.comp_def g, ← Measure.map_map hg (measurable_add_const y)]
  exact map_eq_of_map_pr hg per (by rw [shift, h.map_pr_unif, map_add_right_eq_self])

theorem integral_shift (h : IsFullRankLattice Λ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {g : V → E} (hg : Measurable g)
    (per : Periodic Λ g) (y : V) :
    ∫ z, g (z + y) ∂unif Λ = ∫ z, g z ∂unif Λ := by
  have := congrArg (∫ x, x ∂·) (h.map_unif_add hg per y)
  rwa [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at this

/-- An isometry `e` with `e Λ ⊆ Λ'` does not change the mean of an acceptance function on `V' / Λ'`. -/
theorem mean_comp {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    [MeasurableSpace V'] [BorelSpace V'] {Λ' : Submodule ℤ V'} (e : V ≃ₗᵢ[ℝ] V') (he : ∀ v ∈ Λ, e v ∈ Λ') {a : V' → ℝ}
    (ha : IsAcceptOn Λ' a) (h : IsFullRankLattice Λ) (h' : IsFullRankLattice Λ') :
    P03.mean Λ' a = P03.mean Λ (a ∘ e) := by
  have := h.isProbabilityMeasure_unif
  have := h'.isProbabilityMeasure_unif
  have inΛ (w : V') : ∫ v, a (e v + w) ∂unif Λ = P03.mean Λ (a ∘ e) := by
    simpa [P03.mean] using h.integral_shift (ha.comp_isometry e he).measurable (ha.comp_isometry e he).per (e.symm w)
  have inΛ' (v : V) : ∫ w, a (e v + w) ∂unif Λ' = P03.mean Λ' a := by
    simpa only [add_comm (e v), P03.mean] using h'.integral_shift ha.measurable ha.per (e v)
  simpa [inΛ, inΛ'] using integral_integral_swap (f := fun v w => a (e v + w)) (μ := unif Λ) (ν := unif Λ')
    (ha.toIsAcceptanceFunction.comp (by fun_prop)).integrable

/-- A periodic map onto a finite group that turns some shifts into all translations has the uniform distribution. -/
theorem map_unif_eq_uniformOn (h : IsFullRankLattice Λ) {G : Type} [AddGroup G] [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {φ : V → G} (hφ : Measurable φ) (per : Periodic Λ φ)
    (shift : ∀ g, ∃ y, ∀ z, φ (z + y) = φ z + g) : (unif Λ).map φ = uniformOn Set.univ := by
  have := h.isProbabilityMeasure_unif
  set μ := (unif Λ).map φ
  have same (g : G) : μ {g} = μ {0} := by
    obtain ⟨y, hy⟩ := shift g
    have e := h.map_unif_add hφ per y
    simp only [hy] at e
    conv_lhs => rw [← show _ = μ from e]
    rw [Measure.map_apply (by fun_prop) (.singleton _), Measure.map_apply hφ (.singleton _)]
    congr 1
    ext
    simp
  exact μ.eq_uniformOn_univ fun g g' => (same g).trans (same g').symm

/-- A character that is not trivial has mean zero. -/
theorem integral_chr (h : IsFullRankLattice Λ) {d : V} (hd : d ∈ Euclid.dual Λ) (h0 : d ≠ 0) :
    ∫ z, chr d z ∂unif Λ = 0 := by
  obtain ⟨_, _⟩ := h.isZLattice
  have := h.isProbabilityMeasure_unif
  simpa only [chr_eq_cexp] using map_pr_eq_haar_iff.1 h.map_pr_unif (-d) (neg_mem hd) (neg_ne_zero.2 h0)

/-- The image of `ν_s` in the torus has the density `wrapped Λ s`. -/
theorem map_pr_gaussianMeasure (h : IsFullRankLattice Λ) (hs : 0 < s) :
    (gaussianMeasure V s).map (pr Λ) = (haar Λ).withDensity fun z => .ofReal (wrapped Λ s z.out) := by
  obtain ⟨_, _⟩ := h.isZLattice
  exact gaussianMeasure_map_pr hs

/-- The Gaussian, unfolded over the lattice. -/
theorem integral_unfold (h : IsFullRankLattice Λ) (hs : 0 < s) (hf : Measurable f)
    (per : Periodic Λ f) : ∫ z, f z ∂gaussianMeasure V s = ∫ z, f z * wrapped Λ s z ∂unif Λ := by
  have hw := (h.continuous_wrapped hs).measurable
  have per' : Periodic Λ fun z => f z * wrapped Λ s z := fun y hy x => by
    simp only [per y hy, periodic_wrapped y hy]
  rw [← per.integral_map_pr hf, ← per'.integral_map_pr (hf.mul hw), h.map_pr_unif, h.map_pr_gaussianMeasure hs,
    integral_withDensity_ofReal (periodic_wrapped.measurable_out hw) fun _ => (h.wrapped_pos hs _).le]
  simp only [smul_eq_mul, mul_comm]

end Euclid.IsFullRankLattice

namespace P03

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {Λ : Submodule ℤ V} {a f : V → ℝ} {τ t : ℝ}

/-- The uniform distribution on the parallelepiped of a basis. -/
@[expose] noncomputable def cell {ι : Type} (b : Basis ι ℝ V) : Measure V := volume[|ZSpan.fundamentalDomain b]

/-- Periodic functions may be integrated over the parallelepiped of any basis. -/
theorem map_unif_eq_cell {ι α : Type} [Fintype ι] [MeasurableSpace α] (b : Basis ι ℝ V) {g : V → α} (hg : Measurable g)
    (per : Periodic (spannedLattice b) g) : (unif (spannedLattice b)).map g = (cell b).map g := by
  obtain ⟨_, _⟩ := (spans_lat b).isZLattice
  exact map_eq_of_map_pr hg per
    ((spans_lat b).map_pr_unif.trans (map_pr_cond (ZSpan.isAddFundamentalDomain b volume)).symm)

/-- The coordinates of a point of the parallelepiped are independent and uniform in `[0, 1)`. -/
theorem map_cell {ι : Type} [Fintype ι] (b : Basis ι ℝ V) :
    (cell b).map b.equivFun = volume.restrict (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) := map_equivFun_cond b

/-- A point with uniform coordinates is uniform modulo the lattice. -/
theorem map_unif_eq_cube {m : ℕ} {α : Type} [MeasurableSpace α] (b : Basis (Fin m) ℝ V) {g : V → α} (hg : Measurable g)
    (per : Periodic (spannedLattice b) g) :
    (unif (spannedLattice b)).map g = (cube m).map fun x => g (b.equivFun.symm x) := by
  have h : Measurable b.equivFun := b.equivFunL.continuous.measurable
  have h' : Measurable b.equivFun.symm := b.equivFunL.symm.continuous.measurable
  rw [map_unif_eq_cell b hg per, cube, ← map_cell b, Measure.map_map (g := fun x => g _) (hg.comp h') h]
  simp only [Function.comp_def, LinearEquiv.symm_apply_apply]

theorem integral_unif_eq_cube {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (b : Basis (Fin m) ℝ V) {g : V → E} (hg : Measurable g)
    (per : Periodic (spannedLattice b) g) : ∫ z, g z ∂unif (spannedLattice b) = ∫ x, g (b.equivFun.symm x) ∂cube m := by
  have h' : Measurable b.equivFun.symm := b.equivFunL.symm.continuous.measurable
  have := congrArg (∫ x, x ∂·) (map_unif_eq_cube b hg per)
  rwa [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at this

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem isAcceptOn_indicator {S : Set V} (hS : MeasurableSet S) (per : ∀ y ∈ Λ, ∀ x, x + y ∈ S ↔ x ∈ S) :
    IsAcceptOn Λ (S.indicator 1) := by
  classical
  exact ⟨IsAcceptanceFunction.indicator hS, fun y hy x => if_congr (per y hy x) rfl rfl⟩

theorem coef_zero : coef Λ f 0 = mean Λ f := by
  simp [coef, mean, integral_complex_ofReal]

theorem coef_eq_cube {m : ℕ} (b : Basis (Fin m) ℝ V) (hf : Measurable f) (per : Periodic (spannedLattice b) f) {y : V}
    (hy : y ∈ dual (spannedLattice b)) :
    coef (spannedLattice b) f y = ∫ x, f (b.equivFun.symm x) * chr y (b.equivFun.symm x) ∂cube m :=
  integral_unif_eq_cube b (by fun_prop) fun z hz x => by rw [per z hz, periodic_chr hy z hz]

theorem integral_chr_gaussianMeasure (τ : ℝ) (d : V) :
    ∫ z, chr d z ∂gaussianMeasure V τ = exp (-π * τ ^ 2 * ‖d‖ ^ 2) := by
  simp only [chr_eq_cexp, integral_cexp_gaussianMeasure, norm_neg, mul_assoc (-π)]

/-- PAPER. P03 Definition 6.1: the advantage at width `τ` is the advantage under the image of `ν_τ`. -/
theorem adv_eq_advUnder (ha : IsAcceptOn Λ a) : adv Λ a τ = advUnder Λ a ((gaussianMeasure V τ).map (pr Λ)) := by
  rw [adv, advUnder, ha.per.integral_map_pr ha.measurable]

/-- PAPER. P03 Equation 6.1. -/
theorem hasSum_coef (h : IsFullRankLattice Λ) (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b) (per : Periodic Λ f)
    (ht : 0 < t) :
    HasSum (fun y : dual Λ => coef Λ f y * exp (-π * t * ‖(y : V)‖ ^ 2)) (∫ z, f z ∂gaussianMeasure V √t : ℝ) := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have := h.isProbabilityMeasure_unif
  obtain ⟨_, _⟩ := h.isZLattice
  have hr (y : dual Λ) : gaussianWeight (√t)⁻¹ (y : V) = exp (-π * t * ‖(y : V)‖ ^ 2) := by
    rw [gaussianWeight, inv_pow, sq_sqrt ht.le, div_inv_eq_mul]
    ring_nf
  have hsum := h.summable_gaussianWeight_dual hs
  let F (y : dual Λ) (z : V) : ℂ := f z * chr y.1 z * gaussianWeight (√t)⁻¹ (y : V)
  have hF (y : dual Λ) (z : V) : ‖F y z‖ ≤ b * gaussianWeight (√t)⁻¹ (y : V) := by
    simp only [F, norm_mul, norm_chr, Complex.norm_real, mul_one, norm_eq_abs, abs_of_pos (gaussianWeight_pos _ _)]
    exact mul_le_mul_of_nonneg_right (hb z) (gaussianWeight_pos _ _).le
  have key := hasSum_integral_of_dominated_convergence (μ := unif Λ) (F := F) (f := fun z => ∑' y, F y z)
    (fun y _ => b * gaussianWeight (√t)⁻¹ (y : V)) (fun y => Measurable.aestronglyMeasurable (by fun_prop))
    (fun y => .of_forall (hF y)) (.of_forall fun _ => hsum.mul_left b) (integrable_const _)
    (.of_forall fun z => (Summable.of_norm_bounded (hsum.mul_left b) (hF · z)).hasSum)
  convert key using 1
  · ext y
    rw [coef, integral_mul_const, hr]
  · rw [h.integral_unfold hs hf per, ← integral_complex_ofReal]
    congr 1
    ext z
    rw [Complex.ofReal_mul, h.wrapped_eq hs, ← tsum_mul_left]
    exact tsum_congr fun y => by ring

end

/-! ## The grid -/

variable {n p : ℕ}

/-- Section 5.1: the advantage at width `τ` of a distinguisher that accepts `y` with probability `acc y`. -/
@[expose] noncomputable def gridAdv (B : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) (acc : Grid p n → ℝ) (τ : ℝ) : ℝ :=
  |∫ z, acc (roundP p (B⁻¹ *ᵥ z.ofLp)) ∂gaussianMeasure (Vec (Fin n)) τ - (∑ y, acc y) / (2 ^ p) ^ n|

variable {B : Matrix (Fin n) (Fin n) ℝ} {acc : Grid p n → ℝ}

/-- The columns of an invertible matrix are a basis of its lattice. -/
theorem exists_basis_latM (hB : IsUnit B.det) : ∃ b : Basis (Fin n) ℝ (Vec (Fin n)), spannedLattice b = latM B ∧
    ∀ y, b.equivFun.symm y = WithLp.toLp 2 (B *ᵥ y) := by
  let e := (B.toLinearEquiv' (B.invertibleOfIsUnitDet hB)).trans (WithLp.linearEquiv 2 ℝ _).symm
  refine ⟨(Pi.basisFun ℝ (Fin n)).map e, ?_, fun y => ?_⟩
  · unfold latM
    congr 1
    ext i j
    rw [Basis.map_apply, Pi.basisFun_apply]
    exact congrFun (B.mulVec_single_one i) j
  · rw [Basis.map_equivFun, Pi.basisFun_equivFun]
    rfl

theorem measurable_roundP : Measurable (roundP p : (Fin n → ℝ) → Grid p n) := by
  refine .of_eval fun i => (measurable_of_countable (Int.cast : ℤ → ZMod (2 ^ p))).comp ?_
  simp only [round_eq]
  fun_prop

/-- PAPER. P03 Definition 6.1, the text after it: the map `z ↦ ⌊B⁻¹ z⌉_p` is `L`-periodic. -/
theorem periodic_roundP (hB : IsUnit B.det) : Periodic (latM B) fun z => roundP p (B⁻¹ *ᵥ z.ofLp) := by
  intro y hy x
  obtain ⟨z, hz⟩ := mem_latM_iff_mulVec.1 hy
  ext i
  have e : (2 : ℝ) ^ p * ((B⁻¹ *ᵥ x.ofLp) i + z i) = 2 ^ p * (B⁻¹ *ᵥ x.ofLp) i + ((2 ^ p * z i : ℤ) : ℝ) := by
    push_cast; ring
  have e' : (2 : ZMod (2 ^ p)) ^ p = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ p)
  simp only [roundP, WithLp.ofLp_add, mulVec_add, hz, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec, Pi.add_apply, e,
    round_add_intCast]
  simp [e']

/-- PAPER. P03 Definition 6.1, the text after it: the map `z ↦ ⌊B⁻¹ z⌉_p` is Borel. -/
theorem measurable_roundP_inv : Measurable fun z : Vec (Fin n) => roundP p (B⁻¹ *ᵥ z.ofLp) :=
  measurable_roundP.comp (Continuous.measurable (by fun_prop))

/-- Close acceptance probabilities give close advantages. -/
theorem abs_gridAdv_sub_gridAdv_le {a a' : Grid p n → ℝ} {e τ : ℝ} (h : ∀ y, |a y - a' y| ≤ e) :
    |gridAdv B p a τ - gridAdv B p a' τ| ≤ 2 * e := by
  let grid (z : Vec (Fin n)) := roundP p (B⁻¹ *ᵥ z.ofLp)
  have int (a : Grid p n → ℝ) : Integrable (fun z => a (grid z)) (gaussianMeasure _ τ) :=
    (Integrable.of_finite (μ := .map _ _)).comp_measurable measurable_roundP_inv
  have noise : |∫ z, a (grid z) ∂gaussianMeasure _ τ - ∫ z, a' (grid z) ∂gaussianMeasure _ τ| ≤ e := by
    rw [← integral_sub (int a) (int a')]
    simpa using norm_integral_le_of_norm_le_const (μ := gaussianMeasure _ τ)
      (.of_forall fun z => (norm_eq_abs _).trans_le (h (grid z)))
  have uniform : |(∑ y, a y) / (2 ^ p) ^ n - (∑ y, a' y) / (2 ^ p) ^ n| ≤ e := by
    grw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Finset.abs_sum_le_sum_abs,
      Finset.sum_le_card_nsmul _ _ _ fun y _ => h y]
    simp [field]
  refine (abs_abs_sub_abs_le ..).trans ?_
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub ..).trans (add_le_add noise uniform)

/-- PAPER. P03 Definition 6.1, the text after it: a uniform point of `ℝ^n / L` is mapped to a uniform point of the
grid. -/
theorem map_unif_roundP (hB : IsUnit B.det) :
    (unif (latM B)).map (fun z => roundP p (B⁻¹ *ᵥ z.ofLp)) = uniformOn Set.univ := by
  refine (isFullRankLattice_latM hB.ne_zero).map_unif_eq_uniformOn measurable_roundP_inv (periodic_roundP hB) fun y =>
    ⟨WithLp.toLp 2 (B *ᵥ fun i => ((y i).val : ℝ) / 2 ^ p), fun z => funext fun i => ?_⟩
  have e (x : ℝ) : (2 : ℝ) ^ p * (x + (y i).val / 2 ^ p) = 2 ^ p * x + (y i).val := by field_simp
  simp [roundP, mulVec_add, nonsing_inv_mul _ hB, e, -ZMod.natCast_val, ZMod.natCast_zmod_val]

theorem isAcceptOn_accFn (hB : IsUnit B.det) (h : ∀ y, 0 ≤ acc y ∧ acc y ≤ 1) :
    IsAcceptOn (latM B) (accFn B p acc) :=
  ⟨⟨(measurable_of_countable acc).comp measurable_roundP_inv, fun _ => (h _).1, fun _ => (h _).2⟩,
    fun y hy x => congrArg acc (periodic_roundP hB y hy x)⟩

/-- A distinguisher and its acceptance function have the same advantage, for a real basis matrix. -/
theorem adv_accFn (hB : IsUnit B.det) (τ : ℝ) : adv (latM B) (accFn B p acc) τ = gridAdv B p acc τ := by
  rw [adv, gridAdv, mean]
  simp only [accFn]
  rw [← integral_map (μ := unif _) measurable_roundP_inv.aemeasurable
    (measurable_of_countable acc).aestronglyMeasurable, map_unif_roundP hB, integral_fintype (f := acc) .of_finite]
  simp [measureReal_def, uniformOn_univ, ← Finset.mul_sum, div_eq_inv_mul]

end P03

end QL
