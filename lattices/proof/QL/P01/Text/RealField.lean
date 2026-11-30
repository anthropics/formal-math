/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Main.Slopes
import QL.P01.Main.HermitianSlopes
public import QL.P01.Zero.Trusted.Filtration
import QL.P01.Claims.Forms
import Mathlib.NumberTheory.NumberField.CMField
import QL.P01.Boot.Params
import QL.NumberField.RealSubfield.PrimeTwo
import QL.P01.MaxSlope.Main
import QL.P01.MaxSlope.SymPow
import QL.P01.Rank2.Basic
import QL.P01.Claims.Lattices.Modules
import QL.P01.Major.SpecialShapes
import QL.P01.WeylLattice.Text
import QL.Lattice.Hermitian.Isometry
public import QLStatement.P01.Side.Slopes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! # Paper 1, the running text of Sections 14 and 15: the field `E_N`, norms, Weyl modules, the outline of Part 3 -/

public section

namespace QL.Text

open NumberField Module Shape Matrix Polynomial
open scoped TensorProduct

variable {k δ : ℕ}

/-! ## The field `E_N` -/

/-- PAPER. P01 Section 14.1, first sentence, and the Overview: `E_N = ℚ(z + z⁻¹)` is the maximal real subfield of the
`4N`-th cyclotomic field. -/
theorem fieldRange_eq_maximalRealSubfield {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {4 * 2 ^ k} ℚ K] {z : K} (hz : IsPrimitiveRoot z (4 * 2 ^ k)) :
    ∃ f : EN k →+* K, f (theta k 1) = z + z⁻¹ ∧ f.fieldRange = maximalRealSubfield K := by
  obtain ⟨f, hf, -⟩ := existsUnique_hom k hz
  have order : 4 * 2 ^ k = 2 ^ (k + 1 + 1) := by ring
  have degree : finrank ℚ K = 2 * 2 ^ k := by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (n := 4 * 2 ^ k) (by positivity)),
      order, Nat.totient_prime_pow_succ Nat.prime_two]
    ring
  have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4 * 2 ^ k) K (by have := Nat.two_pow_pos k; omega)
  have := IsTotallyReal.ofRingEquiv f.rangeRestrictFieldEquiv
  have range_degree : finrank ℚ f.fieldRange = 2 ^ k :=
    (f.rangeRestrictFieldEquiv.toRatAlgEquiv.toLinearEquiv.finrank_eq).symm.trans (finrank_EN k)
  have : Algebra.IsQuadraticExtension f.fieldRange K := ⟨by
    have tower := finrank_mul_finrank ℚ f.fieldRange K
    rw [range_degree, degree, mul_comm 2] at tower
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) tower⟩
  exact ⟨f, by simpa using hf 1 one_ne_zero, CMExtension.eq_maximalRealSubfield K _⟩

/-- PAPER. P01, after Definition 15.1: `E` is totally real of degree `N`, `ℤ[θ_1]` is its ring of integers, `𝓞_1 = ℤ`,
there are `N` real places, and `tr x = mean_v x_v = (1/N) ∑_v x_v`. -/
theorem field_and_ring : IsTotallyReal (EN k) ∧ finrank ℚ (EN k) = 2 ^ k ∧
    (∀ x : EN k, IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ {theta k 1}) ∧ (∀ x : EN 0, IsIntegral ℤ x ↔ ∃ z : ℤ, x = z) ∧
    Fintype.card (Place (EN k)) = 2 ^ k ∧ (∀ x : Place (EN k) → ℝ, mean x = 1 / 2 ^ k * ∑ v, x v) ∧
    ∀ x : EN k, (tr x : ℝ) = mean fun v : Place (EN k) => v x :=
  ⟨inferInstance, finrank_EN k, fun _ => isIntegral_iff_mem_adjoin, fun _ => Rank2.isIntegral_iff,
    card_place.trans (finrank_EN k), fun x => by simp [mean, div_eq_inv_mul], tr_eq_mean⟩

/-- PAPER. P01, after Lemma 15.3: `C_N(2x) = 2 T_N(x)` for the Chebyshev polynomial `T_N` of the first kind, and
`C_N(2 cos x) = 2 cos N x`. -/
theorem cN_chebyshev : (cN ℤ k).comp (2 * X) = 2 * Chebyshev.T ℤ (2 ^ k : ℕ) ∧
    ∀ x : ℝ, aeval (2 * Real.cos x) (cN ℤ k) = 2 * Real.cos (2 ^ k * x) :=
  ⟨Chebyshev.C_comp_two_mul_X .., fun x => by simp [cN, Chebyshev.aeval_C, Chebyshev.C_two_mul_real_cos]⟩

/-- PAPER. P01, after Definition 15.1: `E_ℝ = E ⊗ ℝ` is `ℝ^V`. -/
theorem exists_algEquiv_places :
    ∃ e : ℝ ⊗[ℚ] EN k ≃ₐ[ℝ] (Place (EN k) → ℝ), ∀ r x v, e (r ⊗ₜ x) v = r * v x := by
  let f : ℝ ⊗[ℚ] EN k →ₐ[ℝ] (Place (EN k) → ℝ) := Algebra.TensorProduct.lift (Algebra.ofId ℝ _)
    (AlgHom.pi fun v : Place (EN k) => v.toRatAlgHom) fun _ _ => .all ..
  have apply (r x v) : f (r ⊗ₜ x) v = r * v x := by simp [f]
  have onto : Function.Surjective f := fun y =>
    ⟨∑ j, coordR y j ⊗ₜ theta k j, funext fun v => by simp [apply, sum_coordR]⟩
  have injective := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
    (by simp [card_place])).2 onto
  exact ⟨.ofBijective f ⟨injective, onto⟩, apply⟩

/-! ## Norms and metrics -/

/-- PAPER. P01, after Definition 15.4: the Euclidean norm is `N^(-1/2) (∑_v h_v(x, x))^(1/2)`; for `𝓞^r` with the metric
`∑ x_i y_i` the second factor is the norm induced by the canonical embedding. -/
theorem norm_eq_sqrt_sum {ι : Type} [Fintype ι] [DecidableEq ι] (h : Metric (EN k) ι) (x : ι → EN k) :
    √(mean fun v => h.squaredNormAt v x) = (2 ^ k : ℝ) ^ (-1 / 2 : ℝ) * √(∑ v, h.squaredNormAt v x) ∧
      √(∑ v, (Metric.std : Metric (EN k) ι).squaredNormAt v x) =
        √(∑ i, ∑ σ : EN k →+* ℂ, ‖canonicalEmbedding _ (x i) σ‖ ^ 2) := by
  constructor
  · rw [mean, finrank_EN, Real.sqrt_div' _ (by positivity), neg_div, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat]
  · rw [Finset.sum_comm, ← bijective_ofReal_comp.sum_comp]
    simp [Metric.squaredNormAt_real, Metric.std, dotProduct, sq]

section
variable {ι : Type} [Fintype ι]

/-- PAPER. P01 Definition 15.4, last clause: the metric of the dual gives the norm on `M_v^*` that is dual to `h_v`. -/
theorem isLeast_dual_norm [DecidableEq ι] (h : Metric (EN k) ι) (v : Place (EN k)) (u : ι → ℝ) :
    IsLeast {c | 0 ≤ c ∧ ∀ x, |u ⬝ᵥ x| ≤ c * h.normOver v x} (h.dualMetric.normOver v u) := by
  refine ⟨⟨Real.sqrt_nonneg _, h.norm_dotProduct_le v u⟩, fun c ⟨nonneg, bound⟩ => ?_⟩
  obtain ⟨x, norm, value, -⟩ := h.exists_norm_dotProduct_eq v u
  have attained := (le_abs_self _).trans (bound x)
  rw [norm, value, RCLike.ofReal_real_eq_id, id, ← Metric.normOver_sq] at attained
  nlinarith [show 0 ≤ h.dualMetric.normOver v u from Real.sqrt_nonneg _]

/-- PAPER. P01, after Definition 15.4: if `h` is defined over `E`, so are the metrics of duals, quotients, tensor
products and exterior powers. -/
theorem over_constructions [DecidableEq ι] {M : HermitianLattice (EN k) (Fin δ)} {M' : HermitianLattice (EN k) ι}
    (h : ∃ G, M.metric.Over G) (h' : ∃ G, M'.metric.Over G) :
    (∀ N, M.IsDual N → ∃ G, N.metric.Over G) ∧ (∀ W, ∃ G, (M.quotient W).metric.Over G) ∧
      (∃ G, (M.tensor M').metric.Over G) ∧ ∀ g, ∃ G, (M.wedge g).metric.Over G :=
  have ⟨_, over⟩ := h
  have ⟨_, over'⟩ := h'
  ⟨fun _ dual => ⟨_, dual.2.2 ▸ over.dualMetric⟩, fun _ => ⟨_, over.pushForward _ (quotientMatrix_surjective _)⟩,
    ⟨_, over.kron over'⟩,
    fun g => ⟨_, over.wedge g⟩⟩

/-- PAPER. P01 Section 15, first paragraph: `deg W ≤ p_U(rk W)`. -/
theorem deg_le_polygon (U : HermitianLattice (EN k) ι) (W : U.Saturated) :
    U.metric.degree W.1 ≤ U.polygon (moduleRank W.1) :=
  U.deg_le_polygon W.2.le

/-- PAPER. P01, after Lemma 15.9: its last assertion in (a), for `𝓞_N = ℤ` and `φ = h`. -/
theorem muMax_nonpos {M : HermitianLattice (EN 0) ι} {φ} (over : M.metric.Over φ) (integral : M.IsIntegralForm φ) :
    M.muMax ≤ 0 := by
  have norm : M.formOperatorNorm φ ≤ 1 := HermitianLattice.opNorm_le zero_le_one fun v x _ => by rw [one_smul, over v]
  exact integral.muMax_le.trans
    (EReal.coe_nonpos.2 (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos HermitianLattice.opNorm_nonneg norm)
      zero_le_two))

/-- PAPER. P01, after Definition 15.13: dual vectors `w_i` that span the space define the integral form `∑_i ⟨w_i,
·⟩²`. -/
theorem isIntegralForm_sum_sq [DecidableEq ι] {σ : Type} [Fintype σ] {M : HermitianLattice (EN 0) ι} {w : σ → ι → EN 0}
    (dual : ∀ i, w i ∈ dualModule M.carrierModule) (spans : Submodule.span (EN 0) (Set.range w) = ⊤) :
    M.IsIntegralForm (∑ i, vecMulVec (w i) (w i)) := by
  have value {R : Type} [CommRing R] (u : σ → ι → R) (x y : ι → R) :
      x ⬝ᵥ (∑ i, vecMulVec (u i) (u i)) *ᵥ y = ∑ i, u i ⬝ᵥ x * u i ⬝ᵥ y := by
    simp [sum_mulVec, vecMulVec_mulVec, dotProduct_comm x, sum_dotProduct, mul_comm]
  refine ⟨by ext; simp [Matrix.sum_apply, vecMulVec_apply, mul_comm], fun x hx y hy => ?_, fun v x _ ne => ?_⟩
  · exact value w x y ▸ .sum _ fun i _ => (dual i x hx).mul (dual i y hy)
  have at_place : (∑ i, vecMulVec (w i) (w i)).map v = ∑ i, vecMulVec (atPlace v (w i)) (atPlace v (w i)) := by
    ext; simp [Matrix.sum_apply, vecMulVec_apply]
  rw [at_place, value]
  refine (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne' fun zero => ne (funext fun a => ?_)
  have vanish (i) : atPlace v (w i) ⬝ᵥ x = 0 :=
    mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 zero i (Finset.mem_univ i))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (spans.ge (Submodule.mem_top (x := Pi.single a 1)))
  simpa [map_sum, map_smulₛₗ, sum_dotProduct, vanish, atPlace_single, eq_comm]
    using congrArg (atPlace v · ⬝ᵥ x) hc

end

/-! ## Weyl modules: the text after Definition 15.10 -/

section
variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜]

/-- PAPER. P01 Definition 15.10: `p_U(ν) = ∑_g a_g p_U(g)`. -/
theorem eval_polygon [AllPlaces E 𝕜] (U : HermitianLattice E (Fin δ) 𝕜) (ν : Shape δ) :
    ν.eval U.polygon = ∑ g ∈ .Icc 1 δ, ν.mult g * U.polygon g := ν.eval_eq _

/-- PAPER. P01 Definition 15.10: the lengths `c_1 ≤ … ≤ c_l` of the columns, from right to left; `a_g` of them are equal
to `g`. -/
theorem len_spec (ν : Shape δ) : Monotone ν.len ∧ ∀ g ≠ 0, Finset.card {i | ν.len i = g} = ν.mult g :=
  ⟨ν.monotone_len, fun _ => ν.card_len_eq⟩

/-- PAPER. P01 Definition 15.10: `L_ν` is a saturated submodule of `𝒯_ν(U)`; products of the same factors in another
order are identified with `𝒯_ν(U)` by the permutation of the factors. -/
theorem word_matching (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (ν : Shape δ) :
    (U.word ν.len).IsSaturated (weylLattice ν U).carrierModule ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (σ : Matching ν.len d),
      (∀ y, y ∘ σ.word δ ∈ (U.word ν.len).carrierModule ↔ y ∈ (U.word d).carrierModule) ∧
        ∀ v, (U.word ν.len).metric.gram v = ((U.word d).metric.gram v).submatrix (σ.word δ) (σ.word δ) :=
  ⟨isSat_weylLattice, fun _ σ => ⟨fun _ => by rw [← HermitianLattice.mem_reindex, U.reindex_word], fun v => by
    simp [← U.reindex_word σ, HermitianLattice.reindex, Metric.reindex]⟩⟩

/-- PAPER. P01, after Definition 15.10: `L_(m,g)` is the intersection of `(∧^g U)^(⊗ m)` with the span over `E` of the
powers `w^m` of the decomposable vectors `w`; `σ` matches the columns with the factors. -/
theorem weylLattice_smul_ω (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] {g : ℕ} (hg : g ≤ δ) (m : ℕ)
    (σ : Matching (m • ω δ g).len fun _ : Fin m => g) (y : Word δ (fun _ : Fin m => g) → E) :
    y ∘ σ.word δ ∈ (weylLattice (m • ω δ g) U).carrierModule ↔ y ∈ (U.word fun _ : Fin m => g).carrierModule ∧
      y ∈ Submodule.span E {z | ∃ x : Fin g → Fin δ → E, z = tensorOfFamily fun _ : Fin m => wedge x} := by
  rw [← HermitianLattice.mem_reindex, U.reindex_weyl_smul_ω hg]
  rfl

/-- PAPER. P01, after Definition 15.10: `L_(m,δ) = (∧^δ U)^(⊗ m)` has rank one. -/
theorem weylLattice_top (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (m : ℕ) :
    (∀ (σ : Matching (m • ω δ δ).len fun _ : Fin m => δ) y,
      y ∘ σ.word δ ∈ (weylLattice (m • ω δ δ) U).carrierModule ↔ y ∈ (U.word fun _ : Fin m => δ).carrierModule) ∧
    (weylLattice (m • ω δ δ) U).rank = 1 :=
  ⟨fun σ _ => by rw [← HermitianLattice.mem_reindex, (U.weyl_top m).1 σ], (U.weyl_top m).2⟩

private theorem isometric_weylRow (U : HermitianLattice E (Fin δ) ℂ) (hδ : 0 < δ) (m : ℕ) :
    (U.weylRow hδ m).Isometric (weylLattice (m • ω δ 1) U) := by
  obtain ⟨inj, e⟩ := (weylLattice (m • ω δ 1) U).reindex_eq_pull (letters hδ m).symm
  have onto : LinearMap.range ((1 : Matrix _ _ E).submatrix (letters hδ m).symm id).mulVecLin = ⊤ :=
    eq_top_iff.2 fun y _ => ⟨y ∘ letters hδ m, by ext; simp [mulVec, dotProduct, one_apply]⟩
  rw [HermitianLattice.weylRow, e]
  refine ⟨_, le_antisymm (fun _ ⟨_, mem, e⟩ => e ▸ mem) fun y mem => ?_,
    fun v x _ => (Metric.squaredNormAt_pullBack _ _ inj v x).symm⟩
  obtain ⟨x, rfl⟩ := onto.ge (Submodule.mem_top (x := y))
  exact ⟨x, mem, rfl⟩

/-- PAPER. P01, after Definition 15.10: `L_(m,1)` is the `m`-th divided power `(Sym^m U^∨)^∨` of `U`. -/
theorem isometric_dividedPower {U U' : HermitianLattice E (Fin δ) ℂ} (hδ : 0 < δ) (m : ℕ) (dual : U.IsDual U') {D}
    (dual' : (U'.symPow m).IsDual D) : D.Isometric (weylLattice (m • ω δ 1) U) := by
  have := dual.1
  obtain rfl : U' = U.dual := HermitianLattice.ext dual.2.1 dual.2.2
  obtain rfl : D = (U.dual.symPow m).dual := HermitianLattice.ext dual'.2.1 dual'.2.2
  exact .trans ⟨_, U.isIsometryOnto_weylRow hδ m⟩ (isometric_weylRow U hδ m)

/-- PAPER. P01, after Definition 15.10: in general `L_(m,1)` is not the symmetric power. For `U = 𝓞^δ` with `δ, m ≥ 2`
the two lattices are not isometric. -/
theorem not_isometric_symPow (hδ : 2 ≤ δ) {m : ℕ} (hm : 2 ≤ m) :
    let U := HermitianLattice.free (.std : Metric E (Fin δ) ℂ)
    ¬(weylLattice (m • ω δ 1) U).Isometric (U.symPow m) := fun h =>
  (HermitianLattice.not_isometric_symPow hδ hm).2.2 ((isometric_weylRow _ _ m).trans h)

end

/-! ## Section 14 -/

/-- PAPER. P01 Section 14.1: in general the canonical filtration of a lattice over `𝓞_N` differs from that of its
Euclidean lattice. -/
theorem exists_semistable_not_euclid :
    ∃ (M : HermitianLattice (EN 1) Unit) (φ : _ →+ EuclideanSpace ℝ (Place (EN 1) × Unit)),
    (∀ x, ‖φ x‖ = √(M.metric.inner x x)) ∧ M.Semistable ∧ ¬Euclid.Semistable (imageZ φ M.carrierModule) :=
  have ⟨_, _, _, over_ring, _, φ, isometry, over_int⟩ := ringTwo_not_semistable
  ⟨_, φ, isometry, over_ring, over_int⟩

/-- PAPER. P01 Section 14.2: `φ ≤ G` does not imply `Tr(G⁻¹ φ) ≤ 1` if `rk L_ν ≥ 2`. -/
theorem exists_le_not_trace_le_weyl (U : LatData (EN k) (Fin δ)) (ν : Shape δ) (rank : 2 ≤ (U.weyl ν).lat.rank) :
    ∃ φ G, (U.weyl ν).lat.IsIntegralForm φ ∧ TotPos G ∧ TotLe φ G ∧
      ∀ v : Place (EN k), ¬((G.map v)⁻¹ * φ.map v).trace ≤ 1 := by
  obtain ⟨pos, valued⟩ := U.lat.denScale_spec U.T
  have integral := U.isIntegralForm_ssForm (U.isIntegralForm_smul pos valued) ν
  refine ⟨_, _, integral, integral.totPos, .refl _, fun v => ?_⟩
  rw [nonsing_inv_mul _ (integral.totPos v).isUnit_det, trace_one, not_le]
  exact_mod_cast rank.trans_eq (U.weyl ν).lat.rk_eq_card

/-- PAPER. P01, after Theorem 14.1: `U` need not arise from a module lattice. For `N ≥ 2` no lattice of odd rank
does. -/
theorem not_isLatticeOver (hk : 1 ≤ k) (hδ : Odd δ) (U : LatData (EN k) (Fin δ)) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n r : ℕ} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F}
    (h : Euclid.IsModLat n r Λ ζ) (φ : (Fin δ → EN k) →+ F) : ¬IsLatticeOver n Λ ζ U.lat φ := fun o => by
  have rank := (o.rk_eq h).1
  obtain ⟨a, rfl⟩ := h.pow_two
  obtain rfl : a = k + 1 := by
    have := o.level
    rw [halfLog, Nat.log_pow one_lt_two] at this
    omega
  rw [U.lat.rk_fin, pow_succ', ← mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos k)] at rank
  exact (Nat.not_even_iff_odd.2 hδ) (rank ▸ even_two.mul_left r)

/-- PAPER. P01 Section 14.2, the bootstrap argument: `2m ω_g` does not occur among the `ν(α)` of the weighted bound. -/
theorem nuOf_ne {g j : ℕ} (hg : g < δ) {α : Shape δ} (hα : α ∈ Pset δ g j) :
    nuOf g (2 * j) α ≠ (2 * (2 * j)) • ω δ g := fun e =>
  (mem_Pset.1 hα).2.1 (nuOf_injOn hg (mem_Pset.1 hα).1 zero_mem_Aset (e.trans nuOf_zero.symm))

/-- PAPER. P01 Section 14.2, the bootstrap argument: the coefficient of `m` in the bounds (16.10), which hold for
`H(m ω_g)` by `Boot.Setting.Properties.gBound`, is smaller than `2 p(g) + A t_g`. -/
theorem coefficient_lt {K : Boot.Consts} {N g : ℕ} {η A : ℝ} (P : Boot.Setting K N δ η) (p : ℕ → ℝ) (hA : 0 < A)
    (g_pos : 0 < g) (hg : g < δ) : 2 * p g + P.A' A * tg δ g < 2 * p g + A * tg δ g := by
  have τ_pos := P.tau_pos
  rw [Boot.Setting.A']
  gcongr
  exact mul_lt_of_lt_one_left hA (sub_lt_self _ (by positivity))

/-- PAPER. P01 Section 14.2, determination of the filtration: for a term `W` the canonical filtrations of `W + 𝔭U` and
of `U` have the same terms of rank at most `rk W`. -/
theorem terms_modif_prime2 {U : HermitianLattice (EN k) (Fin δ)} {W : U.Saturated} {t} (term : U.IsGe t W)
    {Y : Submodule (ON k) (Fin δ → EN k)} (le : moduleRank Y ≤ moduleRank W.1) :
    let V := U.modif (prime2 k) (U.image (prime2 k) W)
    (∃ X s, V.IsGe s X ∧ X.1 = Y) ↔ ∃ X s, U.IsGe s X ∧ X.1 = Y := by
  simpa only [HermitianLattice.IsTerm, Degree.IsTerm, HermitianLattice.IsGe, ← HermitianLattice.eq_ge_iff,
    exists_and_right] using!
    HermitianLattice.IsTerm.isTerm_modif_iff_of_rk_le (p := prime2 k) ⟨t, (U.eq_ge_iff W).2 term⟩ le

/-- PAPER. P01 Section 14.2, determination of the filtration: `μ_j(W + 𝔭U) = μ_j(U) - (1/N) log 2` for a term `W` and
`j > rk W`. -/
theorem succSlope_modif_prime2 {U : HermitianLattice (EN k) (Fin δ)} {W : U.Saturated} {t} (term : U.IsGe t W) {j : ℕ}
    (lt : moduleRank W.1 < j) (hj : j ≤ U.rank) : let p := (U.modif (prime2 k) (U.image (prime2 k) W)).polygon
    p j - p (j - 1) = U.polygon j - U.polygon (j - 1) - 1 / 2 ^ k * Real.log 2 := by
  have slope := HermitianLattice.IsTerm.succSlope_modif (p := prime2 k) ⟨t, (U.eq_ge_iff W).2 term⟩ (by omega) hj
  rwa [ite_eq_right lt.not_ge, varpi_prime2] at slope

/-- PAPER. P01 Section 14.2, determination of the filtration: certificates for the lattices between `𝔭U` and `U`, with
`η < (1 / 2N) log 2`, determine the canonical filtration of `U`. -/
theorem isDeterminedBy_of_certificates (U : HermitianLattice (EN k) (Fin δ)) [U.Full] (hδ : 2 ≤ δ) {η : ℝ} (h₀ : 0 ≤ η)
    (hη : η < 1 / (2 * 2 ^ k) * Real.log 2) {𝒲 : ∀ S, Finset (U.modif (prime2 k) S).Saturated}
    (h : ∀ S, S ≠ ⊥ → S ≠ ⊤ → ∃ m φ, (U.modif (prime2 k) S).IsCertificate (𝒲 S) η m φ) :
    U.IsDeterminedBy {Y | U.IsCandidate (prime2 k) 𝒲 Y} := by
  refine HermitianLattice.isDeterminedBy_candidates (hδ.trans_eq U.rk_fin.symm) h₀
    (hη.trans_eq (by rw [varpi_prime2]; ring)) fun S h₁ h₂ => ?_
  obtain ⟨m, φ, certificate⟩ := h S h₁ h₂
  have full : (U.modif (prime2 k) S).Full := ⟨(HermitianLattice.span_modif S).symm.trans HermitianLattice.Full.span_eq⟩
  exact ⟨certificate.submodules.1, certificate.submodules.2, fun g hg =>
    (HermitianLattice.integralForms.sound k δ m _ _ η φ full certificate g (hg.trans U.rk_fin.le)).2⟩

/-- PAPER. P01 Section 14.2, last item: if the lengths of the columns of `ν` are ranks of terms of the canonical
filtration, the least `log |φ|` lies between `2 p_U(ν)` and `2 p_U(ν)` plus a term that is logarithmic in `ν_1`. -/
theorem duality_of_isTerm (U : HermitianLattice (EN k) (Fin δ)) [U.Full] {ν : Shape δ} (hν : ν ≠ 0)
    (terms : ∀ g, ν.mult g ≠ 0 → ∃ W : U.Saturated, (∃ t, U.IsGe t W) ∧ moduleRank W.1 = g) :
    ∃ t, IsLeast {x | ∃ φ, (weylLattice ν U).IsIntegralForm φ ∧ x = Real.log ((weylLattice ν U).formOperatorNorm φ)} t ∧
      2 * ν.eval U.polygon ≤ t ∧
      t ≤ 2 * ν.eval U.polygon + (3 * Real.log (2 * 2 ^ k) + 2 * δ ^ 2 * Real.log (ν.cols + δ)) := by
  choose! W term rank using terms
  have isTerm g (hg : ν.mult g ≠ 0) : U.IsTerm (W g) := (term g hg).imp fun _ => (U.eq_ge_iff _).2
  have flag : IsFlagFor ν W := ⟨rank, fun g g' hg hg' => (isTerm g hg).le_total (isTerm g' hg')⟩
  obtain ⟨t, least, lower, le_t, upper⟩ := duality_forms hν flag
  rw [HermitianLattice.eval_deg_eq_of_isTerm flag term] at lower
  refine ⟨t, least, mod_cast lower.trans le_t, upper.trans ?_⟩
  gcongr
  exact U.log_error_le ν (by positivity)

/-- PAPER. P01 Section 14.2, the improvement procedure: `K = q + χ²/𝗄²` need not be `𝓞`-valued. It is not if `χ` takes
the value `1` on the lattice. -/
theorem not_oValued {ι : Type} [Fintype ι] {M : HermitianLattice (EN k) ι} {q : Matrix ι ι (EN k)}
    (hq : M.HasIntegralValues q) {χ x : ι → EN k} (hx : x ∈ M.carrierModule) (one : χ ⬝ᵥ x = 1) {κ : ℚ} (hκ : 1 < κ) :
    ¬M.HasIntegralValues (q + ((1 / κ ^ 2 : ℚ) : EN k) • vecMulVec χ χ) := fun h => by
  have integral : IsIntegral ℤ (algebraMap ℚ (EN k) (1 / κ ^ 2)) := by
    simpa [add_mulVec, smul_mulVec, vecMulVec_mulVec, one, dotProduct_comm x χ] using (h x hx x hx).sub (hq x hx x hx)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 integral)
  have value : (n : ℚ) = 1 / κ ^ 2 := hn
  have pos : (0 : ℚ) < n := by rw [value]; positivity
  have lt : (n : ℚ) < 1 := by rw [value, div_lt_one (by positivity)]; exact one_lt_pow₀ hκ two_ne_zero
  exact (Int.add_one_le_iff.2 (show 0 < n from mod_cast pos)).not_gt (mod_cast lt)

end QL.Text
