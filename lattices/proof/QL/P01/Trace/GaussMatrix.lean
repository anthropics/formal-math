/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import QL.Gauss.RandomMatrix.Independent
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import QL.Num.Interval.Tactic

/-! # The cited tools of the proof of Lemma 29.11: Gaussian matrices -/

public section

namespace QL.NumberFields.Dev

open MeasureTheory ProbabilityTheory Real
open scoped NNReal Matrix.Norms.L2Operator Matrix

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Independent variables, filled up by zeros. -/
theorem iIndepFun_of_zero [IsProbabilityMeasure μ] {P β : Type} [MeasurableSpace β] [Zero β] {X : P → Ω → β}
    (S : Set P) (ind : iIndepFun (fun p : S => X p) μ) (h0 : ∀ p ∉ S, X p = 0) : iIndepFun X μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at ind ⊢
  intro F sets hs
  by_cases h : ∀ p ∈ F, p ∉ S → 0 ∈ sets p
  · have hu (p) (hp : p ∈ F) (hS : p ∉ S) : X p ⁻¹' sets p = Set.univ :=
      Set.eq_univ_of_forall fun a => by simpa [h0 p hS] using h p hp hS
    have := ind (F.subtype (· ∈ S)) (sets := fun p => sets p) fun p hp => hs p (Finset.mem_subtype.1 hp)
    rw [Finset.prod_subtype_eq_prod_filter (fun p => μ (X p ⁻¹' sets p)), Finset.prod_filter_of_ne fun p hp hne => by
      by_contra hS; simp [hu p hp hS] at hne] at this
    rw [← this]
    congr 1
    ext a
    simp only [Set.mem_iInter, Finset.mem_subtype, Subtype.forall]
    exact ⟨fun H p _ hp => H p hp, fun H p hp => if hS : p ∈ S then H p hS hp else (hu p hp hS).ge trivial⟩
  · obtain ⟨p, hp, hS, hn⟩ : ∃ p ∈ F, p ∉ S ∧ 0 ∉ sets p := by simpa using h
    have : X p ⁻¹' sets p = ∅ := Set.eq_empty_of_forall_notMem fun a => by simpa [h0 p hS] using hn
    rw [Finset.prod_eq_zero hp (by simp [this])]
    exact measure_mono_null ((Set.biInter_subset_of_mem hp).trans this.le) measure_empty

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem measurable_norm {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {X : Ω → Matrix ι ι 𝕜}
    (mX : ∀ i j, Measurable fun a => X a i j) : Measurable fun a => ‖X a‖ :=
  (Matrix.ofLinearEquiv 𝕜 (m := ι) (n := ι) (α := 𝕜)).toLinearMap.continuous_of_finiteDimensional.norm.measurable.comp
    (.of_eval fun i => .of_eval (mX i))

private theorem norm_le {𝕜 : Type} [RCLike 𝕜] {X : Matrix ι ι 𝕜} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : ι → 𝕜, ∑ i, ‖(X *ᵥ x) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖x i‖ ^ 2) : ‖X‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h x

private theorem sum_mulVec_le {𝕜 : Type} [RCLike 𝕜] (X : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    ∑ i, ‖(X *ᵥ x) i‖ ^ 2 ≤ ‖X‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (X.l2_opNorm_mulVec (.toLp 2 x)) 2
  rwa [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this

private theorem norm_map_ofReal_le (X : Matrix ι ι ℝ) : ‖X.map Complex.ofReal‖ ≤ ‖X‖ :=
  norm_le (norm_nonneg _) fun x => by
    have := add_le_add (sum_mulVec_le X fun i => (x i).re) (sum_mulVec_le X fun i => (x i).im)
    simpa [← mul_add, ← Finset.sum_add_distrib, Complex.sq_norm, Complex.normSq_apply, ← sq, Matrix.mulVec, dotProduct]
      using this

/-- The variances are at most `1` and add up to at most `k` in each row and column. -/
structure Variances (k : ℝ) (v : ι → ι → ℝ≥0) : Prop where
  le_one : ∀ i j, v i j ≤ 1
  row : ∀ i, ∑ j, (v i j : ℝ) ≤ k
  col : ∀ j, ∑ i, (v i j : ℝ) ≤ k

/-- A matrix whose entries are independent centered Gaussian variables `Z x`, with `Z (e i j)` at the place `(i, j)`,
has the law of the matrix `(b_ij g_ij)` of [BvH16]. -/
private theorem lintegral_norm_eq {E : Type} [Fintype E] (e : ι → ι → E) {Z : E → Ω → ℝ} {w : E → ℝ≥0}
    (ind : iIndepFun Z μ) (law : ∀ x, HasLaw (Z x) (gaussianReal 0 (w x)) μ) :
    ∫⁻ a, .ofReal ‖Matrix.of fun i j => Z (e i j) a‖ ∂μ = .ofReal (∫ g : E → ℝ,
      ‖Matrix.of fun i j => √(w (e i j)) * g (e i j)‖ ∂.pi fun _ => gaussianReal 0 1) := by
  let L : (E → ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun g := .of fun i j => g (e i j)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hL : Continuous fun g => ‖L g‖ := L.continuous_of_finiteDimensional.norm
  have scaled (x) : HasLaw (fun g : E → ℝ => √(w x) * g x) (gaussianReal 0 (w x)) (.pi fun _ => gaussianReal 0 1) := by
    convert gaussianReal_const_mul (measurePreserving_eval (fun _ : E => gaussianReal 0 1) x).hasLaw √(w x) using 2
    · simp
    · ext; simp
  have given := ind.hasLaw_pi law
  have standard := (iIndepFun_pi (X := fun x y => √(w x) * y) fun _ => by fun_prop).hasLaw_pi scaled
  have integrable : Integrable (fun g : E → ℝ => ‖L fun x => √(w x) * g x‖) (.pi fun _ => gaussianReal 0 1) :=
    (L.toContinuousLinearMap.integrable_comp (.of_eval fun p =>
      (integrable_eval IsGaussian.integrable_id).const_mul _)).norm
  exact ((given.lintegral_comp hL.measurable.ennreal_ofReal.aemeasurable).trans
    (standard.lintegral_comp hL.measurable.ennreal_ofReal.aemeasurable).symm).trans
      (ofReal_integral_eq_lintegral_ofReal integrable (.of_forall fun _ => norm_nonneg _)).symm

variable [Nonempty ι] {k : ℝ} {v v' : ι → ι → ℝ≥0}

/-- The second term in the bounds of [BvH16] for `ε = 1/2` and `σ_* ≤ 1`. -/
private theorem log_term_le {E : Type} [Nonempty E] {w : E → ℝ≥0} (hw : ∀ x, w x ≤ 1) {c y : ℝ} (hc : 0 ≤ c) :
    c / √(log (1 + 1 / 2)) * (⨆ x, |√(w x)|) * √y ≤ 8 / 5 * c * √y := by
  have entry_le : ⨆ x, |√(w x : ℝ)| ≤ 1 := ciSup_le fun x => by
    rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_one]
    exact hw x
  have root_ge : 5 / 8 ≤ √(log (1 + 1 / 2)) := by interval
  calc _ ≤ c / (5 / 8) * 1 * √y := by
        gcongr
        exact Real.iSup_nonneg fun _ => abs_nonneg _
    _ = _ := by ring

/-- [BvH16, Theorem 3.1] with `ε = 1/2`. -/
theorem norm_indep {X : Ω → Matrix ι ι ℝ} (ind : iIndepFun (fun (p : ι × ι) a => X a p.1 p.2) μ)
    (law : ∀ i j, HasLaw (fun a => X a i j) (gaussianReal 0 (v i j)) μ) (hv : Variances k v) :
    ∫⁻ a, .ofReal ‖X a‖ ∂μ ≤ .ofReal (3 * √k + 12 * √(log (Fintype.card ι))) := by
  refine (lintegral_norm_eq Prod.mk ind fun p => law p.1 p.2).trans_le (ENNReal.ofReal_le_ofReal
    ((gaussianMatrix (fun p : ι × ι => √(v p.1 p.2)) one_half_pos le_rfl).trans ?_))
  have row : ⨆ i, √(∑ j, √(v i j) ^ 2) ≤ √k := ciSup_le fun i => sqrt_le_sqrt <| by simpa using hv.row i
  have col : ⨆ j, √(∑ i, √(v i j) ^ 2) ≤ √k := ciSup_le fun j => sqrt_le_sqrt <| by simpa using hv.col j
  rw [min_self]
  linarith [log_term_le (fun p : ι × ι => hv.le_one p.1 p.2) (c := 5) (y := log (Fintype.card ι)) (by norm_num)]

/-- [BvH16, Theorem 1.1] with `ε = 1/2`. The rows are numbered by `pos`. -/
theorem norm_symm {pos : ι → ℕ} {X : Ω → Matrix ι ι ℝ} (sym : ∀ a, (X a).IsSymm)
    (ind : iIndepFun (fun (p : {p : ι × ι // pos p.1 ≤ pos p.2}) a => X a p.1.1 p.1.2) μ)
    (law : ∀ i j, HasLaw (fun a => X a i j) (gaussianReal 0 (v i j)) μ) (hv : Variances k v) :
    ∫⁻ a, .ofReal ‖X a‖ ∂μ ≤ .ofReal (3 * √k + 15 * √(log (Fintype.card ι))) := by
  have upper (x : Sym2 ι) : ∃ p : {p : ι × ι // pos p.1 ≤ pos p.2}, s(p.1.1, p.1.2) = x := by
    induction x using Sym2.ind with | _ i j =>
    exact (le_total (pos i) (pos j)).elim (fun h => ⟨⟨(i, j), h⟩, rfl⟩) fun h => ⟨⟨(j, i), h⟩, Sym2.eq_swap⟩
  choose place hplace using upper
  have : Nonempty (Sym2 ι) := ⟨.diag (Classical.arbitrary ι)⟩
  have entry (i j) : (fun a => X a (place s(i, j)).1.1 (place s(i, j)).1.2) = fun a => X a i j := by
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := Sym2.eq_iff.1 (hplace s(i, j)) <;> simp only [h, h', (sym _).apply i j]
  have variance (i j) : v (place s(i, j)).1.1 (place s(i, j)).1.2 = v i j :=
    (gaussianReal_ext_iff.1 ((law _ _).map_eq.symm.trans (entry i j ▸ (law i j).map_eq))).2
  have independent := ind.precomp (g := place) fun x y h => by rw [← hplace x, h, hplace y]
  have transfer := lintegral_norm_eq (fun i j => s(i, j)) independent fun x => law _ _
  simp only [fun i j a => congrFun (entry i j) a] at transfer
  refine transfer.trans_le (ENNReal.ofReal_le_ofReal
    ((gaussianSymmetric (fun x => √(v (place x).1.1 (place x).1.2)) one_half_pos le_rfl).trans ?_))
  have row : ⨆ i, √(∑ j, √(v (place s(i, j)).1.1 (place s(i, j)).1.2) ^ 2) ≤ √k :=
    ciSup_le fun i => sqrt_le_sqrt <| by simpa [variance] using hv.row i
  linarith [log_term_le (fun x => hv.le_one (place x).1.1 (place x).1.2) (c := 6) (y := log (Fintype.card ι))
    (by norm_num), sqrt_nonneg (log (Fintype.card ι))]

/-- The strictly upper triangular part; the rows are numbered by `pos`. -/
private def upperPart (pos : ι → ℕ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  .of fun i j => if pos i < pos j then X i j else 0

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- Proof of 29.11, Step 3: `Im H = U - Uᵀ` for the strictly upper triangular part `U` of `Im H`. -/
private theorem im_eq_sub {pos : ι → ℕ} (hpos : Function.Injective pos) {H : Matrix ι ι ℂ} (herm : H.IsHermitian) :
    H.map Complex.im = upperPart pos (H.map Complex.im) - (upperPart pos (H.map Complex.im))ᵀ := by
  ext i j
  have skew : (H i j).im = -(H j i).im := by simp [← herm.apply i j]
  rcases lt_trichotomy (pos i) (pos j) with h | h | h
  · simp [upperPart, h, h.not_gt]
  · obtain rfl := hpos h
    simpa [upperPart] using (by linarith : (H i i).im = 0)
  · simp [upperPart, h, h.not_gt, skew]

omit [Nonempty ι] in
/-- Proof of 29.11, Step 3: `‖H‖ ≤ ‖Re H‖ + 2 ‖U‖`. -/
private theorem norm_le_re_add {pos : ι → ℕ} (hpos : Function.Injective pos) {H : Matrix ι ι ℂ} (herm : H.IsHermitian) :
    ‖H‖ ≤ ‖H.map Complex.re‖ + 2 * ‖upperPart pos (H.map Complex.im)‖ := by
  set U := upperPart pos (H.map Complex.im)
  have parts : H = (H.map Complex.re).map Complex.ofReal + Complex.I • (U - Uᵀ).map Complex.ofReal := by
    rw [← im_eq_sub hpos herm]
    ext i j
    simp [mul_comm Complex.I]
  have transposed : ‖Uᵀ‖ = ‖U‖ := Matrix.l2_opNorm_conjTranspose U
  calc ‖H‖ ≤ ‖(H.map Complex.re).map Complex.ofReal‖ + ‖(U - Uᵀ).map Complex.ofReal‖ := by
        simpa [norm_smul] using (congrArg norm parts).trans_le (norm_add_le _ _)
    _ ≤ ‖H.map Complex.re‖ + (‖U‖ + ‖Uᵀ‖) := by grw [norm_map_ofReal_le, norm_map_ofReal_le, norm_sub_le]
    _ = _ := by rw [transposed, two_mul]

variable [IsProbabilityMeasure μ]

/-- The strictly upper triangular part of a matrix with independent entries on and above the diagonal. -/
private theorem norm_upper {pos : ι → ℕ} {X : Ω → Matrix ι ι ℝ}
    (ind : iIndepFun (fun (p : {p : ι × ι // pos p.1 ≤ pos p.2}) a => X a p.1.1 p.1.2) μ)
    (law : ∀ i j, pos i < pos j → HasLaw (fun a => X a i j) (gaussianReal 0 (v i j)) μ) (hv : Variances k v) :
    ∫⁻ a, .ofReal ‖upperPart pos (X a)‖ ∂μ ≤ .ofReal (3 * √k + 12 * √(log (Fintype.card ι))) := by
  have le (i j) : (if pos i < pos j then v i j else 0) ≤ v i j := by split_ifs <;> simp
  refine norm_indep (v := fun i j => if pos i < pos j then v i j else 0)
    (iIndepFun_of_zero {p | pos p.1 < pos p.2} ?_ ?_) (fun i j => ?_) ⟨fun i j => (le i j).trans (hv.le_one i j),
      fun i => (Finset.sum_le_sum fun j _ => by exact le i j).trans (hv.row i),
      fun j => (Finset.sum_le_sum fun i _ => by exact le i j).trans (hv.col j)⟩
  · convert ind.precomp (g := fun p : {p : ι × ι | pos p.1 < pos p.2} => ⟨p.1, le_of_lt p.2⟩)
      fun _ _ h => Subtype.ext (by simpa using h) using 3 with p a
    exact ite_eq_left p.2
  · exact fun p hp => funext fun a => ite_eq_right hp
  · by_cases h : pos i < pos j
    · simpa [upperPart, h] using law i j h
    · simpa [upperPart, h] using hasLaw_dirac_of_ae_eq (P := μ) (x := (0 : ℝ)) .rfl

/-- Proof of 29.11, Step 3: a Hermitian matrix with independent entries on and above the diagonal. Its real part is
symmetric, with independent centered Gaussian entries on and above the diagonal ([BvH16, Theorem 1.1]); the strictly
upper triangular part `U` of its imaginary part has independent centered Gaussian entries ([BvH16, Theorem 3.1]). -/
theorem norm_hermitian {pos : ι → ℕ} (hpos : Function.Injective pos) {H : Ω → Matrix ι ι ℂ}
    (mH : ∀ i j, Measurable fun a => H a i j) (herm : ∀ a, (H a).IsHermitian)
    (ind : iIndepFun (fun (p : {p : ι × ι // pos p.1 ≤ pos p.2}) a => H a p.1.1 p.1.2) μ)
    (re : ∀ i j, HasLaw (fun a => (H a i j).re) (gaussianReal 0 (v i j)) μ) (hv : Variances k v)
    (im : ∀ i j, pos i < pos j → HasLaw (fun a => (H a i j).im) (gaussianReal 0 (v' i j)) μ) (hv' : Variances k v') :
    ∫⁻ a, .ofReal ‖H a‖ ∂μ ≤ .ofReal (9 * √k + 39 * √(log (Fintype.card ι))) := by
  have mR (i j) : Measurable fun a => (H a).map Complex.re i j := Complex.measurable_re.comp (mH i j)
  have real_part := norm_symm (X := fun a => (H a).map Complex.re)
    (fun a => .ext fun i j => by simp [← (herm a).apply i j])
    (ind.comp (fun _ => Complex.re) fun _ => Complex.measurable_re) re hv
  have upper_part := norm_upper (X := fun a => (H a).map Complex.im)
    (ind.comp (fun _ => Complex.im) fun _ => Complex.measurable_im) im hv'
  calc _ ≤ ∫⁻ a, .ofReal ‖(H a).map Complex.re‖ + .ofReal 2 * .ofReal ‖upperPart pos ((H a).map Complex.im)‖ ∂μ :=
        lintegral_mono fun a => by
          rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (norm_le_re_add hpos (herm a))
    _ ≤ .ofReal (3 * √k + 15 * √(log (Fintype.card ι))) +
      .ofReal 2 * .ofReal (3 * √k + 12 * √(log (Fintype.card ι))) := by
        rw [lintegral_add_left (measurable_norm mR).ennreal_ofReal, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end QL.NumberFields.Dev
