/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Peel.Peeling
public import QL.P02.Background.Basic
import QL.LinAlg.Span.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import QL.Lattice.Haar.Primitive
import QL.Lattice.Gauss.Law.Basic
import QL.Lattice.Haar.Short
import QL.Num.Logs.Basic
import QL.Num.Series.Harmonic
import QL.Num.Special.Zeta
import QL.Lattice.Euclid.Sub.Multiples
import QL.Lattice.Euclid.Flag.Blocks

/-! # Paper 3, Section 17.1: unfolding over primitive vectors (Lemmas 17.1 and 17.2) -/

public section

namespace QL.P03

open MeasureTheory Module Euclid P02 Haar Submodule
open scoped ENNReal

/-! ## Sums over the positive integers -/

/-- `∑_(j ≥ 2) j^(-r) ≤ 2^(1-r)`: the first term, and an integral for the others. -/
private theorem tsum_inv_pow_le {r : ℕ} (hr : 3 ≤ r) :
    ∑' j : ℕ, ENNReal.ofReal ((j + 2 : ℝ) ^ r)⁻¹ ≤ 2⁻¹ ^ (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have shifted := (summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.2 (show 1 < k + 1 by omega))
  have summable : Summable fun j : ℕ => ((j + 2 : ℝ) ^ (k + 1))⁻¹ := mod_cast shifted
  have tail : ∑' j : ℕ, (((j + 1 : ℕ) + 2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 / (k * 2 ^ k) := by
    simpa [add_comm (2 : ℝ), add_right_comm _ (2 : ℝ)] using Real.tsum_one_div_pow_le two_pos (k := k) (by omega)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable, summable.tsum_eq_zero_add,
    ← ofReal_inv_two_pow]
  exact ENNReal.ofReal_le_ofReal ((add_le_add_right tail _).trans (by logs))

/-- `1/ζ(r) ≤ 1` -/
private theorem coeff_le {r : ℕ} {v s t : ℝ} (hr : 2 ≤ r) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) :
    ENNReal.ofReal (1 / ((riemannZeta r).re * v)) * .ofReal (v / s ^ r * t) ≤ .ofReal (s⁻¹ ^ r * t) := by
  rw [← ENNReal.ofReal_mul (by positivity [Real.one_le_re_zeta hr])]
  exact ENNReal.ofReal_le_ofReal (by logs [Real.one_le_re_zeta hr])

/-! ## Lattices in coordinates -/

variable {E : Type} [NormedAddCommGroup E] {r k n : ℕ} {b : Fin r → E} {M : Submodule ℤ E} {s v : ℝ}

theorem mem_lat_iff {x : E} : x ∈ spannedLattice b ↔ ∃ z, latticePoint b z = x := mem_span_range_iff_exists_fun ℤ

/-- The expectation of `f` under `D_(M,s)`, for a positive width. -/
@[expose] noncomputable def gaussEx (M : Submodule ℤ E) (s : ℝ) (f : E → ℝ≥0∞) : ℝ≥0∞ :=
  if 0 < s then ∑' x, cosetLaw M s 0 x * f x else 0

variable [InnerProductSpace ℝ E] {W : Submodule ℝ E}

/-- The linearly independent families. -/
abbrev Bases (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℕ) : Type :=
  {b : Fin r → E // LinearIndependent ℝ b}

theorem tsum_lat (hb : LinearIndependent ℝ b) (f : E → ℝ≥0∞) :
    ∑' y : spannedLattice b, f y = ∑' z, f (latticePoint b z) := by
  let point (z : Fin r → ℤ) : spannedLattice b := ⟨latticePoint b z, mem_lat_iff.2 ⟨z, rfl⟩⟩
  have injective : Function.Injective point := fun z z' eq =>
    funext (Fintype.linearIndependent_iffₛ.1 (hb.restrict_scalars' ℤ) _ _ (congrArg Subtype.val eq))
  have surjective : Function.Surjective point := fun y => (mem_lat_iff.1 y.2).imp fun _ => Subtype.ext
  exact ((Equiv.ofBijective point ⟨injective, surjective⟩).tsum_eq fun y => f y).symm

/-- A linear map that sends one independent family to another. -/
private theorem exists_map_eq {b₀ : Fin r → E} (h₀ : LinearIndependent ℝ b₀) (hb : LinearIndependent ℝ b) :
    ∃ T : E →ₗ[ℝ] E, (∀ i, T (b₀ i) = b i) ∧ Disjoint (linearSpan (spannedLattice b₀)) T.ker := by
  obtain ⟨T, hT⟩ := h₀.exists_comp_eq b
  have apply (i) : T (b₀ i) = b i := congrFun hT i
  refine ⟨T, apply, disjoint_def.2 fun x mem zero => ?_⟩
  rw [spannedLattice, linearSpan, span_span_of_tower, mem_span_range_iff_exists_fun] at mem
  obtain ⟨t, rfl⟩ := mem
  simp only [LinearMap.mem_ker, map_sum, map_smul, apply] at zero
  simp [Fintype.linearIndependent_iff.1 hb t zero]

variable [FiniteDimensional ℝ E]

/-- A primitive vector and the quotient, in coordinates that do not depend on the basis. -/
private theorem exists_quot {b₀ : Fin r → E} (h₀ : LinearIndependent ℝ b₀) {z : Fin r → ℤ}
    (hz : IsPrim (spannedLattice b₀) (latticePoint b₀ z)) :
    ∃ (l : ℕ) (U : Fin l → Fin r → ℤ), ∀ b : Fin r → E, LinearIndependent ℝ b →
      IsPrim (spannedLattice b) (latticePoint b z) ∧
        IsBasis (fun j => projAlong (span ℤ {latticePoint b z}) (latticePoint b (U j)))
        (quotientLattice (span ℤ {latticePoint b z}) (spannedLattice b)) := by
  obtain ⟨l, c, hc, first⟩ := hz.exists_basis_first (isBasis_spannedLattice h₀).isLat
  choose U hU using fun j => mem_lat_iff.1 (hc.mem j)
  refine ⟨l, fun j => U j.succ, fun b hb => ?_⟩
  obtain ⟨T, apply, injective⟩ := exists_map_eq h₀ hb
  have map_pt (u) : T (latticePoint b₀ u) = latticePoint b u := by simp [latticePoint_apply, apply]
  have map_first : T (c 0) = latticePoint b z := first ▸ map_pt z
  have map_rest (j : Fin l) : T (c j.succ) = latticePoint b (U j.succ) := hU j.succ ▸ map_pt _
  have map_lat : linearImage T (spannedLattice b₀) = spannedLattice b :=
    by simp only [linearImage_spannedLattice, apply]
  simpa only [map_lat, map_first, map_rest] using first_spec (hc.map injective)

private theorem one_le_finrank (hW : 2 ≤ finrank ℝ W) (u : W) :
    1 ≤ finrank ℝ (W ⊓ (span ℝ {u.1})ᗮ : Submodule ℝ E) := by
  have split : finrank ℝ (span ℝ {u.1}) + finrank ℝ (W ⊓ (span ℝ {u.1})ᗮ : Submodule ℝ E) = finrank ℝ W :=
    inf_comm W _ ▸ finrank_add_inf_finrank_orthogonal ((span_singleton_le_iff_mem _ _).2 u.2)
  have line : finrank ℝ (span ℝ {u.1}) ≤ 1 := by simpa using finrank_span_le_card (R := ℝ) ({u.1} : Set E)
  omega

/-! ## Discrete Gaussians -/

private theorem tsum_ofReal_gaussianWeight (hM : IsDiscreteLattice M) (hs : 0 < s) :
    ∑' y : M, ENNReal.ofReal (gaussianWeight s (y : E)) = .ofReal (gaussianMass s (M : Set E)) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun y : M => (gaussianWeight_pos s (y : E)).le)
    (by simpa using summable_rho hM hs 0)).symm

theorem tsum_dgauss (hM : IsDiscreteLattice M) (hs : 0 < s) (f : E → ℝ≥0∞) : ∑' x, cosetLaw M s 0 x * f x =
    (∑' y : M, .ofReal (gaussianWeight s (y : E)) * f y) / ∑' y : M, .ofReal (gaussianWeight s (y : E)) := by
  rw [cosetLaw_zero, PMF.tsum_map_mul, tsum_ofReal_gaussianWeight hM hs, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [← PMF.ofReal_real _ y, latticeGaussian_real hM hs, sub_zero, neg_zero,
    rhoCoset_zero, ENNReal.ofReal_div_of_pos (gaussianMass_pos hM hs), div_eq_mul_inv, mul_right_comm]

/-- A vector has probability at most `(v / s^r) ρ_s(x)`. -/
private theorem tsum_dgauss_le (hM : IsDiscreteLattice M) (hs : 0 < s) (f : E → ℝ≥0∞) :
    ∑' x, cosetLaw M s 0 x * f x ≤ ∑' y : M, .ofReal (covolume M / s ^ latticeRank M * gaussianWeight s (y : E)) *
      f y := by
  have mass : (ENNReal.ofReal (gaussianMass s (M : Set E)))⁻¹ ≤ .ofReal (covolume M / s ^ latticeRank M) := by
    rw [← inv_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (pow_div_covol_le_gaussianMass hM hs))
  simp only [ENNReal.ofReal_mul (show 0 ≤ covolume M / s ^ latticeRank M by positivity), mul_assoc]
  rw [tsum_dgauss hM hs, tsum_ofReal_gaussianWeight hM hs, ENNReal.tsum_mul_left, ENNReal.div_eq_inv_mul]
  exact mul_le_mul_left mass _

open Classical in
private theorem tsum_prim_le (hM : IsDiscreteLattice M) (hs : 0 < s) (f : E → ℝ≥0∞) :
    (∑' x, cosetLaw M s 0 x * if IsPrim M x then f x else 0) ≤
      ∑' u : {u // IsPrim M u}, .ofReal (covolume M / s ^ latticeRank M * gaussianWeight s u.1) * f u := by
  let g (y : E) := ENNReal.ofReal (covolume M / s ^ latticeRank M * gaussianWeight s y) * f y
  calc _ ≤ ∑' y : M, {y | IsPrim M y}.indicator g y :=
        (tsum_dgauss_le hM hs _).trans_eq (tsum_congr fun y => by simp [g, Set.indicator])
    _ ≤ ∑' y, {y | IsPrim M y}.indicator g y := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
    _ = _ := (tsum_subtype _ g).symm

/-- The vectors that are not primitive are the multiples `j u` with `j ≥ 2`. -/
private theorem prob_not_prim_le (hM : IsDiscreteLattice M) (hs : 0 < s) :
    (cosetLaw M s 0).toOuterMeasure {x | x ≠ 0 ∧ ¬IsPrim M x} ≤
      ∑' (u : {u // IsPrim M u}) (j : ℕ),
        .ofReal (covolume M / s ^ latticeRank M * gaussianWeight s ((j + 2 : ℝ) • u.1)) := by
  let f (y : E) :=
    ENNReal.ofReal (covolume M / s ^ latticeRank M * gaussianWeight s y) * {x | x ≠ 0 ∧ ¬IsPrim M x}.indicator 1 y
  have drop_zero : (M : Set E).indicator f = {y | y ∈ M ∧ y ≠ 0}.indicator f := by
    funext y
    rcases eq_or_ne y 0 with rfl | ne_zero
    · simp [Set.indicator, f]
    · by_cases mem : y ∈ M <;> simp [mem, ne_zero]
  calc _ = ∑' x, cosetLaw M s 0 x * {x | x ≠ 0 ∧ ¬IsPrim M x}.indicator 1 x := by
        simp only [PMF.toOuterMeasure_apply, Set.indicator, mul_ite, Pi.one_apply, mul_one, mul_zero]
    _ ≤ ∑' y : M, f y := tsum_dgauss_le hM hs _
    _ = ∑' y, {y | y ∈ M ∧ y ≠ 0}.indicator f y := drop_zero ▸ tsum_subtype (M : Set E) f
    _ = ∑' y : {y // y ∈ M ∧ y ≠ 0}, f y := (tsum_subtype _ f).symm
    _ = ∑' (u : {u // IsPrim M u}) (j : ℕ), f ((j + 1 : ℝ) • u.1) := hM.tsum_ne_zero f
    _ ≤ _ := ENNReal.tsum_le_tsum fun u => ?_
  have first : f (((0 : ℕ) + 1 : ℝ) • u.1) = 0 := by simp [f, u.2]
  rw [tsum_eq_zero_add' ENNReal.summable, first, zero_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [Nat.cast_succ, add_assoc, one_add_one_eq_two]
  exact mul_le_of_le_one_right' (Set.indicator_le_self _ _ _)

/-! ## Measurable functions of a lattice and of its points -/

variable [MeasurableSpace E] {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- `G` is a measurable function of a point, a lattice and a vector of this lattice. -/
@[expose] def PtMeas (G : α → Submodule ℤ E → E → ℝ≥0∞) : Prop :=
  ∀ r (z : Fin r → ℤ), Measurable fun p : α × Bases E r => G p.1 (spannedLattice p.2.1) (latticePoint p.2.1 z)

variable [BorelSpace E]

section
variable {F : α → Submodule ℤ E → ℝ≥0∞}

@[fun_prop] theorem measurable_latPoint {b : α → Fin r → E} (hb : Measurable b) (z : Fin r → ℤ) :
    Measurable fun a => latticePoint (b a) z := by
  simp only [latticePoint_apply]
  fun_prop

@[fun_prop] theorem measurable_projAlong {a b : α → E} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => projAlong (span ℤ {a x}) (b x) := by
  simp only [projAlong_apply, linearSpan_span_singleton, starProjection_singleton, RCLike.ofReal_real_eq_id, id]
  fun_prop

private theorem measurable_gram {f : Matrix (Fin r) (Fin r) ℝ → ℝ} (hf : Continuous f) :
    Measurable fun b : Fin r → E => f (gramOn (innerₗ E) b) := by
  refine (hf.comp (continuous_matrix fun i j => ?_)).measurable
  simp only [gramOn_apply, innerₗ_apply_apply]
  fun_prop

private theorem measurable_dualFamily : Measurable fun b : Fin r → E => dualFamily b := by
  refine measurable_pi_iff.2 fun j => Finset.measurable_fun_sum _ fun i _ => Measurable.smul ?_ (measurable_pi_apply i)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (measurable_gram continuous_id.matrix_det).inv.mul
    (measurable_gram (continuous_id.matrix_adjugate.matrix_elem j i))

theorem latMeas_side (hF : LatMeas F) (ς : Bool) : LatMeas fun a M => F a (side M ς) := by
  cases ς
  · intro r
    have basis (p : α × Bases E r) : IsBasis (dualFamily p.2.1) (dual (spannedLattice p.2.1)) :=
      (isBasis_spannedLattice p.2.2).dual
    simp only [side, Bool.cond_false, ← (basis _).spannedLattice_eq]
    exact hF.comp measurable_fst (measurable_dualFamily.comp (by fun_prop)) fun p => (basis p).indep
  · exact hF

theorem measurable_covol : Measurable fun b : Bases E r => covolume (spannedLattice b.1) := by
  have formula (b : Bases E r) : covolume (spannedLattice b.1) = √(Matrix.gram ℝ b.1).det := by
    rw [← covol_sq_span b.2, Real.sqrt_sq (isLat_span b.2).covol_pos.le, spannedLattice]
  simp only [formula]
  exact (measurable_gram continuous_id.matrix_det.sqrt).comp measurable_subtype_coe

theorem measurable_nd : Measurable fun b : Bases E r => normalizedDet (spannedLattice b.1) := by
  simp only [normalizedDet, fun b : Bases E r => (isBasis_spannedLattice b.2).latticeRank_eq]
  exact measurable_covol.pow_const _

open Classical in
theorem ptMeas_along {F : α → E → Submodule ℤ E → ℝ≥0∞} (hF : LatMeas fun p : α × E => F p.1 p.2) :
    PtMeas fun a M x => if IsPrim M x then F a x (quotientLattice (span ℤ {x}) M) else 0 := by
  intro r z
  by_cases some_prim : ∃ b₀ : Bases E r, IsPrim (spannedLattice b₀.1) (latticePoint b₀.1 z)
  · obtain ⟨b₀, prim⟩ := some_prim
    obtain ⟨l, U, quot⟩ := exists_quot b₀.2 prim
    simp only [fun b : Bases E r => (quot b.1 b.2).1, ite_true,
      fun b : Bases E r => (quot b.1 b.2).2.spannedLattice_eq.symm]
    exact hF.comp (a := fun p : α × Bases E r => (p.1, latticePoint p.2.1 z)) (by fun_prop) (by fun_prop)
      fun ⟨_, b⟩ => (quot b.1 b.2).2.indep
  · simp [not_exists.1 some_prim]

open Classical in
theorem measurableSet_isPrim (z : Fin r → ℤ) :
    MeasurableSet {b : Bases E r | IsPrim (spannedLattice b.1) (latticePoint b.1 z)} := by
  have indicator : PtMeas fun (_ : Unit) (M : Submodule ℤ E) x => if IsPrim M x then 1 else 0 :=
    ptMeas_along (F := fun _ _ _ => 1) fun _ => measurable_const
  simpa [Set.preimage] using measurable_prodMk_left (x := ()) (indicator r z (measurableSet_singleton 1))

theorem latMeas_gaussEx {G : α → Submodule ℤ E → E → ℝ≥0∞} (hG : PtMeas G) {s : α → ℝ} (hs : Measurable s) :
    LatMeas fun a M => gaussEx M (s a) (G a M) := by
  intro r
  have formula (p : α × Bases E r) : gaussEx (spannedLattice p.2.1) (s p.1) (G p.1 (spannedLattice p.2.1)) =
      if 0 < s p.1 then
      (∑' z, .ofReal (gaussianWeight (s p.1) (latticePoint p.2.1 z)) * G p.1 (spannedLattice p.2.1)
        (latticePoint p.2.1 z)) /
        ∑' z, .ofReal (gaussianWeight (s p.1) (latticePoint p.2.1 z)) else 0 := by
    obtain ⟨a, b, hb⟩ := p
    refine if_ctx_congr Iff.rfl (fun pos => ?_) fun _ => rfl
    rw [tsum_dgauss (isBasis_spannedLattice hb).isLat pos,
      tsum_lat hb fun y => .ofReal (gaussianWeight (s a) y) * G a (spannedLattice b) y,
      tsum_lat hb fun y => .ofReal (gaussianWeight (s a) y)]
  have weight (z) :
      Measurable fun p : α × Bases E r => ENNReal.ofReal (gaussianWeight (s p.1) (latticePoint p.2.1 z)) := by
    unfold gaussianWeight
    fun_prop
  simp only [formula]
  exact .ite (measurableSet_lt measurable_const (by fun_prop))
    ((Measurable.tsum fun z => (weight z).mul (hG r z)).div (.tsum weight)) measurable_const

theorem latMeas_place (hF : LatMeas F) (ι : Vec (Fin k) →ₗᵢ[ℝ] E) {g : β → α} (hg : Measurable g) {v : β → ℝ}
    (hv : Measurable v) (pos : ∀ p, 0 < v p) {x : β → LatticeSpace k} (hx : Measurable x) :
    Measurable fun p => F (g p) (place ι (v p) (x p)) := by
  obtain ⟨σ, hσ, lifts⟩ := exists_section k
  have basis (p) : IsBasis (fun j => (v p ^ (k : ℝ)⁻¹ • ι.toLinearMap) (vecs (σ (x p)) j)) (place ι (v p) (x p)) := by
    simpa only [lifts, place] using
      isBasis_vecs (ker_smul_isometry ι (Real.rpow_pos_of_pos (pos p) (k : ℝ)⁻¹).ne') (σ (x p))
  simp only [← (basis _).spannedLattice_eq]
  refine hF.comp hg (.of_eval fun j => (hv.pow_const _).smul ?_) fun p => (basis p).indep
  exact (measurable_map_vecs ι.toLinearMap).eval.comp (hσ.comp hx)

/-- A measurable function of a lattice that is Haar-random up to scaling is a random variable. -/
theorem measurable_of_upToScaling {P : Measure β} {Y : β → Submodule ℤ E} (h : UpToScaling P Y)
    {F : Submodule ℤ E → ℝ≥0∞} (hF : LatMeas fun _ : Unit => F) : Measurable fun ω => F (Y ω) := by
  obtain ⟨_, ι, v, x, -, hv, hx, place_eq, -⟩ := h
  simp only [fun ω => (place_eq ω).2]
  exact latMeas_place hF ι (g := fun _ => ()) measurable_const hv (fun ω => (place_eq ω).1) hx

end

/-! ## Lemma 17.1 -/

variable {μ : ∀ k, Measure (LatticeSpace k)} {F : E → Submodule ℤ E → ℝ≥0∞}

/-- The lattices `c g'' ℤ^n`, for a basis `c` of `M`, have the distribution `μ_(M_ℝ, det M)`. -/
private theorem mean_eq_basis (hμ : Family μ) (hn : 1 ≤ n) {G : Submodule ℤ E → ℝ≥0∞}
    (hG : LatMeas fun _ : Unit => G) {c : Fin n → E} (hc : IsBasis c M) :
    mean μ (linearSpan M) (covolume M) G = ∫⁻ y, G (spannedLattice fun j => ∑ i, y.out i j • c i) ∂μ n := by
  let L : Vec (Fin n) →ₗ[ℝ] E := Fintype.linearCombination ℝ c ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap
  have image (g : SL n) : linearImage L (lattice (g : LatticeSpace n)) = spannedLattice fun j => ∑ i, g i j • c i :=
    linearImage_lattice_mk L g
  have ker : L.ker = ⊥ := LinearMap.ker_eq_bot.2
    (hc.indep.fintypeLinearCombination_injective.comp (WithLp.linearEquiv 2 ℝ _).injective)
  have range : L.range = linearSpan M :=
    by rw [hc.linearSpan_eq, LinearEquiv.range_comp, Fintype.range_linearCombination]
  rw [mean_eq_linearImage hμ hn hG L ker range (by simp [image, Matrix.one_apply, hc.spannedLattice_eq])]
  exact lintegral_congr fun y => by rw [← image, QuotientGroup.out_eq']

/-- Lemma 17.1 up to the constant, in coordinates. -/
private theorem exists_const (hμ : Family μ) (hk : 2 ≤ k) {L : Vec (Fin k) →ₗ[ℝ] E} (hL : L.ker = ⊥)
    (hW : ∀ x, linearSpan (linearImage L (lattice x)) = W) (hv : ∀ x, covolume (linearImage L (lattice x)) = v) :
    ∃ c : ℝ≥0∞, ∀ F, LatMeas F →
    ∫⁻ x, ∑' u : {u // IsPrim (linearImage L (lattice x)) u},
      F u (quotientLattice (span ℤ {u.1}) (linearImage L (lattice x))) ∂μ k =
      c * ∫⁻ u, mean μ (W ⊓ (span ℝ {L u})ᗮ) (v / ‖L u‖) (F (L u)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨c, sec, -, first, unfolding⟩ := exists_unfold_stab hn (hμ _ (by omega)) (hμ _ hn)
  refine ⟨c, fun F hF => ?_⟩
  let φ (x : LatticeSpace (n + 1)) (u : E) := F u (quotientLattice (span ℤ {u}) (linearImage L (lattice x)))
  let quot (g : SL (n + 1)) (j : Fin n) := projAlong (span ℤ {L (vecs g 0)}) (L (vecs g j.succ))
  have basis (g : SL (n + 1)) :
      IsBasis (quot g) (quotientLattice (span ℤ {L (vecs g 0)}) (linearImage L (lattice (g : LatticeSpace _)))) :=
    (first_spec (isBasis_vecs hL g)).2
  have column (j) : Measurable fun g : SL (n + 1) => L (vecs g j) := (measurable_map_vecs L).eval
  have meas : Measurable fun g => F (L (vecs g 0)) (spannedLattice (quot g)) :=
    hF.comp (column 0) (.of_eval fun j => measurable_projAlong (column 0) (column j.succ)) fun g => (basis g).indep
  have invariant (g w) : F (L (vecs (g * par w 1) 0)) (spannedLattice (quot (g * par w 1))) =
      F (L (vecs g 0)) (spannedLattice (quot g)) := by
    simp only [quot, vecs_mul_par_zero, vecs_mul_par_succ, map_add, map_smul,
      projAlong_of_mem (mem_span_singleton_self _)]
    simp [Matrix.one_apply]
  calc _ = ∫⁻ x, ∑' u : {u // ∃ g : SL (n + 1), QuotientGroup.mk g = x ∧ vecs g 0 = u}, φ x (L u) ∂μ (n + 1) :=
        lintegral_congr fun x => (tsum_congr_set_coe (φ x) (isPrim_eq hn hL x)).trans
          (tsum_image (φ x) (LinearMap.ker_eq_bot.1 hL).injOn)
    _ = _ := unfolding (fun x u => φ x (L u)) _ meas (fun g => congrArg _ (basis g).spannedLattice_eq) invariant
    _ = _ := congrArg _ (lintegral_congr_ae ?_)
  filter_upwards [Measure.ae_ne _ 0] with u ne_zero
  have hG : LatMeas fun _ : Unit => F (L u) := fun r => LatMeas.comp hF measurable_const (by fun_prop) fun p => p.2.2
  obtain ⟨-, -, space, det⟩ := along_line_spec (isBasis_vecs hL _).isLat (isBasis_vecs hL (sec u)).isPrim_first
  have mean_eq := mean_eq_basis hμ hn hG (basis (sec u))
  rw [space, det, hW, hv] at mean_eq
  simp only [quot, first u ne_zero] at mean_eq
  simp [quot, mean_eq, vecs_mul_par_zero, vecs_mul_par_succ, first u ne_zero]

private theorem lintegral_tsum_smul {f : E → ℝ≥0∞} (hf : Measurable f) {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) :
    ∫⁻ u : W, ∑' j, f (a j • u.1) = (∑' j, .ofReal (a j ^ finrank ℝ W)⁻¹) * ∫⁻ u : W, f u := by
  rw [lintegral_tsum fun j => by fun_prop, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [← abs_of_pos (inv_pos.2 (pow_pos (ha j) _)), ← smul_eq_mul, ← lintegral_smul_measure,
    ← Measure.map_addHaar_smul _ (ha j).ne', (measurableEmbedding_const_smul₀ (ha j).ne').lintegral_map]
  rfl

/-- The constant is found by comparing with Siegel's mean value theorem for the indicator of a ball. -/
private theorem const_mul_zeta (hμ : Family μ) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) {c : ℝ≥0∞}
    (unfolds : ∀ F : E → Submodule ℤ E → ℝ≥0∞, LatMeas F →
      mean μ W v (fun M => ∑' u : {u // IsPrim M u}, F u (quotientLattice (span ℤ {u.1}) M)) =
        c * (.ofReal v⁻¹ * ∫⁻ u : W, mean μ (W ⊓ (span ℝ {u.1})ᗮ) (v / ‖u‖) (F u))) :
    c * .ofReal (riemannZeta (finrank ℝ W)).re = 1 := by
  let ball : E → ℝ≥0∞ := (Metric.ball 0 1).indicator 1
  have meas : Measurable ball := measurable_one.indicator measurableSet_ball
  have volume_ball : ∫⁻ u : W, ball u = volume (Metric.ball (0 : W) 1) := by
    rw [← lintegral_indicator_one measurableSet_ball]
    exact lintegral_congr fun y => by simp [ball, Set.indicator]
  have compare : ENNReal.ofReal v⁻¹ * ∫⁻ u : W, ball u =
      .ofReal v⁻¹ * (c * .ofReal (riemannZeta (finrank ℝ W)).re * ∫⁻ u : W, ball u) :=
    calc _ = mean μ W v fun M => ∑' y : {y // y ∈ M ∧ y ≠ 0}, ball y := (mean_tsum hμ hW hv meas).symm
      _ = mean μ W v fun M => ∑' (u : {u // IsPrim M u}) (j : ℕ), ball ((j + 1 : ℝ) • u.1) :=
          lintegral_congr fun x => (isLat_place _ hv x).tsum_ne_zero _
      _ = c * (.ofReal v⁻¹ * ∫⁻ u : W, ∑' j : ℕ, ball ((j + 1 : ℝ) • u.1)) := by
          simpa only [mean_const hμ (one_le_finrank hW _)] using
            unfolds (fun u _ => ∑' j : ℕ, ball ((j + 1 : ℝ) • u)) fun r => .tsum fun j => by fun_prop
      _ = _ := by
        rw [lintegral_tsum_smul meas fun j => by positivity, Real.ofReal_zeta hW, mul_left_comm, mul_assoc]
        simp only [one_div]
  rwa [ENNReal.mul_right_inj (by simp [hv]) (by simp), volume_ball, eq_comm,
    ENNReal.mul_eq_right (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne] at compare

/-- PAPER. P03 Lemma 17.1, for the Euclidean space `W`. -/
theorem unfold (hμ : Family μ) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) (hF : LatMeas F) :
    mean μ W v (fun M => ∑' u : {u // IsPrim M u}, F u (quotientLattice (span ℤ {u.1}) M)) =
      .ofReal (1 / ((riemannZeta (finrank ℝ W)).re * v)) *
        ∫⁻ u : W, mean μ (W ⊓ (span ℝ {u.1})ᗮ) (v / ‖u‖) (F u) := by
  obtain ⟨c, coordinates⟩ := exists_const hμ hW
    (ker_smul_isometry (frame W) (Real.rpow_pos_of_pos hv (finrank ℝ W : ℝ)⁻¹).ne') (linearSpan_place_frame hv)
    (covol_place (by omega) _ hv)
  have unfolds (F : E → Submodule ℤ E → ℝ≥0∞) (hF : LatMeas F) :
      mean μ W v (fun M => ∑' u : {u // IsPrim M u}, F u (quotientLattice (span ℤ {u.1}) M)) =
        c * (.ofReal v⁻¹ * ∫⁻ u : W, mean μ (W ⊓ (span ℝ {u.1})ᗮ) (v / ‖u‖) (F u)) :=
    (coordinates F hF).trans
      (congrArg _ (lintegral_frame (by omega) hv fun u => mean μ (W ⊓ (span ℝ {u})ᗮ) (v / ‖u‖) (F u)))
  have zeta_pos : 0 < (riemannZeta (finrank ℝ W)).re := one_pos.trans_le (Real.one_le_re_zeta hW)
  rw [unfolds F hF, ← mul_assoc, ENNReal.eq_inv_of_mul_eq_one_left (const_mul_zeta hμ hW hv unfolds),
    ← ENNReal.ofReal_inv_of_pos zeta_pos, ← ENNReal.ofReal_mul (by positivity), one_div, mul_inv]

/-! ## Lemma 17.2 -/

open Classical in
/-- PAPER. P03 Lemma 17.2 (a). -/
theorem gaussVector_le (hμ : Family μ) (hW : 3 ≤ finrank ℝ W) (hv : 0 < v) (hs : 0 < s) (hF : LatMeas F) :
    mean μ W v (fun M => ∑' x, cosetLaw M s 0 x * if IsPrim M x then F x (quotientLattice (span ℤ {x}) M) else 0) ≤
      ∫⁻ x : W, mean μ (W ⊓ (span ℝ {x.1})ᗮ) (v / ‖x‖) (F x) ∂gaussianMeasure W s := by
  let weight (u : E) := ENNReal.ofReal (v / s ^ finrank ℝ W * gaussianWeight s u)
  calc _ ≤ mean μ W v fun M => ∑' u : {u // IsPrim M u}, weight u * F u (quotientLattice (span ℤ {u.1}) M) := by
        refine mean_mono hv (by omega) fun M hM space det => (tsum_prim_le hM hs _).trans_eq ?_
        rw [hM.rk_eq_finrank_linearSpan, space, det]
    _ = .ofReal (1 / ((riemannZeta (finrank ℝ W)).re * v)) *
          ∫⁻ u : W, mean μ (W ⊓ (span ℝ {u.1})ᗮ) (v / ‖u‖) fun M => weight u * F u M :=
        unfold hμ (by omega) hv (F := fun u M => weight u * F u M) fun r => .mul (by fun_prop) (hF r)
    _ ≤ _ := ?_
  rw [gaussianMeasure_eq_withDensity_inv hs,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop) (by simp),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun u => ?_
  rw [mean, lintegral_const_mul' _ _ (by simp [weight]), ← mul_assoc]
  exact mul_le_mul_left (coeff_le (by omega) hv hs (gaussianWeight_pos s u.1)) _

/-- PAPER. P03 Lemma 17.2 (b). The vector is `j` times a primitive vector with probability at most `j^(-r)/ζ(r)`. -/
theorem gaussVector_prim (hμ : Family μ) (hW : 3 ≤ finrank ℝ W) (hv : 0 < v) (hs : 0 < s) :
    mean μ W v (fun M => (cosetLaw M s 0).toOuterMeasure {x | x ≠ 0 ∧ ¬IsPrim M x}) ≤ 2⁻¹ ^ (finrank ℝ W - 1) := by
  let weight (u : E) := ENNReal.ofReal (v / s ^ finrank ℝ W * gaussianWeight s u)
  let c := ENNReal.ofReal (1 / ((riemannZeta (finrank ℝ W)).re * v))
  have two_le : 2 ≤ finrank ℝ W := by omega
  have zeta := Real.one_le_re_zeta two_le
  have mass : ∫⁻ u : W, .ofReal (s⁻¹ ^ finrank ℝ W * gaussianWeight s u) = 1 := by
    rw [← measure_univ (μ := gaussianMeasure W s), gaussianMeasure_eq_withDensity_inv hs, withDensity_apply _ .univ,
      Measure.restrict_univ]
  have total : c * ∫⁻ u : W, weight u = .ofReal (1 / (riemannZeta (finrank ℝ W)).re) := by
    rw [← mul_one (ENNReal.ofReal _), ← mass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), inv_pow]
    congr 1
    field_simp
    rfl
  calc _ ≤ mean μ W v fun M => ∑' (u : {u // IsPrim M u}) (j : ℕ), weight ((j + 2 : ℝ) • u.1) := by
        refine mean_mono hv (by omega) fun M hM space det => (prob_not_prim_le hM hs).trans_eq ?_
        rw [hM.rk_eq_finrank_linearSpan, space, det]
    _ = c * ∫⁻ u : W, ∑' j : ℕ, weight ((j + 2 : ℝ) • u.1) := by
        simpa only [mean_const hμ (one_le_finrank two_le _)] using
          unfold hμ two_le hv (F := fun u _ => ∑' j : ℕ, weight ((j + 2 : ℝ) • u)) fun r => .tsum fun j => by fun_prop
    _ = (∑' j : ℕ, .ofReal ((j + 2 : ℝ) ^ finrank ℝ W)⁻¹) * (c * ∫⁻ u : W, weight u) := by
        rw [lintegral_tsum_smul (by fun_prop) fun j => by positivity, mul_left_comm]
    _ = ∑' j : ℕ, .ofReal ((j + 2 : ℝ) ^ finrank ℝ W)⁻¹ * .ofReal (1 / (riemannZeta (finrank ℝ W)).re) := by
        rw [total, ENNReal.tsum_mul_right]
    _ ≤ ∑' j : ℕ, .ofReal ((j + 2 : ℝ) ^ finrank ℝ W)⁻¹ := ENNReal.tsum_le_tsum fun j =>
        mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ zeta (by positivity)))
    _ ≤ _ := tsum_inv_pow_le hW

end QL.P03
