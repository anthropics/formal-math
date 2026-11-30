/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Trace.Space
import QL.Gauss.Subgauss.Discrete
import QL.Gauss.Process.Majorizing
import QL.P01.Trace.GaussForm
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Law.Basic
import QL.Lattice.Gauss.Tail.Quadratic
import QL.NumberField.Real.Span
public import QL.Gauss.Subgauss.Basic

/-! # The deviation bound for random coefficients (Lemma 29.11, Remark 29.12); Step 3 is in `QL.P01.Trace.GaussForm` -/

public section

namespace QL.NumberFields

open NumberField Module Real Euclid InnerProductSpace MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Classical

section Product

variable {ι α : Type} [Fintype ι] {p : ι → α → Prop}

/-- The Gaussian mass of an orthogonal sum is the product of the masses, and the components are independent. -/
private theorem gauss_pi [∀ i, Nonempty (Subtype (p i))] {q : ι → α → ℝ}
    (hq : GaussSummable fun x : ∀ i, Subtype (p i) => ∑ i, q i (x i)) :
    (∀ i, GaussSummable fun a : Subtype (p i) => q i a) ∧
      gaussianSum (fun x : ∀ i, Subtype (p i) => ∑ i, q i (x i)) = ∏ i, gaussianSum (fun a : Subtype (p i) => q i a) ∧
      (PMF.pi fun i => (gaussianLaw fun a : Subtype (p i) => q i a).map (↑)) =
        (gaussianLaw fun x : ∀ i, Subtype (p i) => ∑ i, q i (x i)).map fun x i => (x i : α) := by
  have summable (i) : GaussSummable fun a : Subtype (p i) => q i a := by
    let x : ∀ i, Subtype (p i) := fun _ => Classical.arbitrary _
    refine ((hq.comp_injective (Function.update_injective x i)).mul_right
      (exp (π * ∑ j ∈ Finset.univ \ {i}, q j (x j)))).congr fun a => ?_
    have := funext (Function.apply_update (fun j (b : Subtype (p j)) => q j b) x i a)
    simp only [Function.comp_apply]
    rw [this, Finset.sum_update_of_mem (Finset.mem_univ i), ← exp_add]
    congr 1; ring
  set ν := PMF.pi fun i => (gaussianLaw fun a : Subtype (p i) => q i a).map Subtype.val
  set val := fun (x : ∀ i, Subtype (p i)) i => (x i : α)
  have inj : val.Injective := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  have inside (x) : ν.real (val x) = exp (-π * ∑ i, q i (x i)) / ∏ i, gaussianSum fun a : Subtype (p i) => q i a := by
    simp only [ν, val, PMF.real_pi, PMF.real_map_of_injective _ Subtype.val_injective, gaussianLaw_real (summable _),
      Finset.prod_div_distrib, Finset.mul_sum, exp_sum]
  have outside (z) (hz : z ∉ Set.range val) : ν.real z = 0 := ν.real_eq_zero fun mem => by
    choose x _ hx using fun i => (PMF.mem_support_map_iff ..).1 (PMF.mem_support_pi.1 mem i)
    exact hz ⟨x, funext hx⟩
  have total := ((inj.hasSum_iff outside).2 ν.hasSum_real).tsum_eq
  simp only [Function.comp_def, inside, tsum_div_const] at total
  replace total := (div_eq_one_iff_eq (Finset.prod_pos fun i _ => gaussianSum_pos (summable i)).ne').1 total
  refine ⟨summable, total, PMF.ext_real fun z => ?_⟩
  by_cases hz : z ∈ Set.range val
  · obtain ⟨x, rfl⟩ := hz
    rw [inside, PMF.real_map_of_injective _ inj, gaussianLaw_real hq, gaussianSum, total]
  · rw [outside z hz, PMF.real_eq_zero fun mem => hz ((PMF.support_map ..).le.trans (Set.image_subset_range ..) mem)]

end Product

variable {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {ω : Conjugation K → RealAlgebra K} (h : IsOmega ω)

/-! ## Step 1: the lattice `L = ⨁_c Λ_c^*` in `V` -/

section Lattice

variable (Λ : Conjugation K → Submodule ℤ K)

/-- `L = ⨁_c Λ_c^*`. -/
@[expose] noncomputable def sumDual : Submodule ℤ (VAt h) :=
  (Submodule.pi .univ fun c => dualAt ω c (Λ c)).comap (VAt.val.restrictScalars ℤ)

/-- `⨁_c Λ_c`. -/
@[expose] noncomputable def sumLat : Submodule ℤ (VAt h) :=
  (Submodule.pi .univ fun c => (Λ c).map (algebraMap K _).toIntAlgHom.toLinearMap).comap (VAt.val.restrictScalars ℤ)

variable {Λ} (hΛ : ∀ c : Conjugation K, c.IsLattice (Λ c)) {s : ℝ} (hs : 0 < s)
include hΛ

private theorem isLat_sumLat : IsDiscreteLattice (sumLat h Λ) ∧ linearSpan (sumLat h Λ) = ⊤ := by
  choose m e li sp he using fun c => (hΛ c).exists_basis
  let b (c : Conjugation K) : Basis _ ℝ c.fixR :=
    (Basis.span (linearIndependent_emb.2 (li c))).map (.ofEq _ _ (c.span_emb_fix (sp c)))
  let β : Basis _ ℝ (VAt h) := Pi.basis b
  have mem (c) (y : c.fixR) : y.1 ∈ (Λ c).map (algebraMap K _).toIntAlgHom.toLinearMap ↔
      y ∈ Submodule.span ℤ (Set.range (b c)) := by
    rw [← he, ← Submodule.apply_mem_span_image_iff_mem_span (f := c.fixR.subtype.restrictScalars ℤ)
      Subtype.val_injective, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    simp [b, Function.comp_def]
  have eq_span : sumLat h Λ = Submodule.span ℤ (Set.range β) := by
    ext y
    simp only [Basis.mem_span_iff_repr_mem, Sigma.forall] at mem ⊢
    exact forall_congr' fun c => (forall_true_left ..).trans (mem c (y c))
  rw [eq_span, linearSpan, Submodule.span_span_of_tower]
  exact ⟨isLat_span β.linearIndependent, β.span_eq⟩

private theorem dual_sumLat : dual (sumLat h Λ) = sumDual h Λ := by
  refine Submodule.ext fun y => ⟨fun hy c _ => ⟨y.inV c, fun x hx => ?_⟩,
    fun hy => mem_dual.2 ⟨?_, fun z hz => ?_⟩⟩
  · let z : VAt h := Pi.single c ⟨_, (hΛ c).emb_mem hx⟩
    have e : z.val = Pi.single c (ι₀ x) :=
      funext fun c' => Pi.apply_single (fun (c : Conjugation K) (y : c.fixR) => y.1) (fun _ => rfl) ..
    refine ((mem_dual.1 hy).2 z fun c' _ => ?_).imp fun n hn => ?_
    · rcases eq_or_ne c' c with rfl | ne
      exacts [⟨x, hx, by simp [e]⟩, ⟨0, zero_mem _, by simp [e, ne]⟩]
    · rwa [VAt.inner_eq, e, Finset.sum_eq_single c (fun c' _ ne => by simp [ne]) (by simp), Pi.single_eq_same] at hn
  · rw [(isLat_sumLat h hΛ).2]; trivial
  · choose x hx e using fun c => hz c trivial
    choose n hn using fun c => (hy c trivial).2 _ (hx c)
    exact ⟨∑ c, n c, by rw [Int.cast_sum, VAt.inner_eq]; exact Finset.sum_congr rfl fun c _ => e c ▸ hn c⟩

/-- Proof of 29.11, Step 1: `L` is a lattice in `V`. -/
theorem isLat_sumDual : IsDiscreteLattice (sumDual h Λ) ∧ linearSpan (sumDual h Λ) = ⊤ :=
  have ⟨lattice, spans⟩ := isLat_sumLat h hΛ
  dual_sumLat h hΛ ▸ ⟨lattice.isLat_dual, lattice.linearSpan_dual.trans spans⟩

/-- Proof of 29.11, Step 1: the dual of `L` is `⨁_c Λ_c`. -/
theorem dual_sumDual : dual (sumDual h Λ) = sumLat h Λ := by
  rw [← dual_sumLat h hΛ, (isLat_sumLat h hΛ).1.dual_dual]

include hs

/-- Proof of 29.11, Step 1: the family `y = (y_c)_c` has distribution `D_(L,s,u)`. -/
theorem pi_lawAt_eq (u : VAt h) :
    (PMF.pi fun c => lawAt ω c (Λ c) s (u.val c)) = (latticeGaussian (sumDual h Λ) s u).map fun y => y.1.val := by
  let e : sumDual h Λ ≃ ∀ c, dualAt ω c (Λ c) :=
    { toFun y c := ⟨y.1.val c, y.2 c trivial⟩
      invFun x := ⟨fun c => ⟨x c, (x c).2.1⟩, fun c _ => (x c).2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let q (c) (x : RealAlgebra K) := innAt ω c (x - u.val c) (x - u.val c) / s ^ 2
  have hq (y : sumDual h Λ) : ‖y.1 - u‖ ^ 2 / s ^ 2 = ∑ c, q c (e y c) := by
    rw [VAt.norm_sq, omegaSq, Finset.sum_div]; rfl
  have summable := gaussSummable_lattice (isLat_sumDual h hΛ).1 hs u
  simp only [hq] at summable
  rw [gaussSummable_equiv e (q := fun x => ∑ c, q c (x c))] at summable
  refine (gauss_pi (p := fun c x => x ∈ dualAt ω c (Λ c)) summable).2.2.trans ?_
  same_draws [← gaussianLaw_map_equiv e summable, latticeGaussian, funext hq]

/-- Proof of 29.11, Step 1: `δ = ρ_(1/s)(L^* ∖ 0) ≤ e^(1/100) - 1`. -/
theorem delta_le (hδ : ∑ c, massAt ω c (Λ c) s ≤ 1 / 100) :
    gaussianMass s⁻¹ ((dual (sumDual h Λ) : Set (VAt h)) \ {0}) ≤ exp (1 / 100) - 1 := by
  have hM := (isLat_sumLat h hΛ).1
  let g (x : ∀ c, Λ c) : sumLat h Λ :=
    ⟨fun c => ⟨_, (hΛ c).emb_mem (x c).2⟩, fun c _ => ⟨_, (x c).2, rfl⟩⟩
  have onto : Function.Bijective g := by
    refine ⟨fun x x' e => funext fun c => Subtype.ext (emb_injective ?_), fun y => ?_⟩
    · exact congrFun (congrArg (fun y : sumLat h Λ => y.1.val) e) c
    · choose x hx e using fun c => y.2 c trivial
      exact ⟨fun c => ⟨x c, hx c⟩, Subtype.ext (VAt.val_injective (funext e))⟩
  let q (c) (x : K) := s ^ 2 * innAt ω c (ι₀ x) (ι₀ x)
  have split (x) : ‖(g x).1‖ ^ 2 / s⁻¹ ^ 2 = ∑ c, q c (x c) := by
    rw [VAt.norm_sq, omegaSq, inv_pow, div_inv_eq_mul, mul_comm, Finset.mul_sum]; rfl
  have total : GaussSummable fun y : sumLat h Λ => ‖y.1‖ ^ 2 / s⁻¹ ^ 2 :=
    summable_gaussianWeight_subset hM (inv_pos.2 hs) subset_rfl
  have hL' := (gaussSummable_equiv (.ofBijective g onto)).2 total
  simp only [Equiv.ofBijective_apply, split] at hL'
  obtain ⟨summable, product, -⟩ := gauss_pi (p := fun c x => x ∈ Λ c) (q := q) hL'
  have mass_eq : gaussianMass s⁻¹ (sumLat h Λ : Set (VAt h)) = ∏ c, (1 + massAt ω c (Λ c) s) := by
    refine ((gaussianSum_equiv (.ofBijective g onto) fun y : sumLat h Λ => ‖y.1‖ ^ 2 / s⁻¹ ^ 2).symm.trans ?_).trans
      (product.trans (Finset.prod_congr rfl fun c _ => ?_))
    · simp only [Equiv.ofBijective_apply, split]
    · rw [gaussianSum, ← (summable c).sum_add_tsum_subtype_compl {0}, massAt,
        ← gaussianSum_equiv (Equiv.subtypeEquivRight fun _ => Finset.notMem_singleton)]
      simp [q, gaussianSum]
  rw [dual_sumDual h hΛ, gaussianMass_diff_zero hM (inv_pos.2 hs), mass_eq]
  gcongr
  exact (prod_one_add_le_exp_sum _ fun c => gaussianSum_nonneg _).trans (exp_le_exp.2 hδ)

private theorem delta_le_rat (hδ : ∑ c, massAt ω c (Λ c) s ≤ 1 / 100) :
    gaussianMass s⁻¹ ((dual (sumDual h Λ) : Set (VAt h)) \ {0}) ≤ 1 / 99 := by
  linarith [delta_le h hΛ hs hδ, exp_bound_div_one_sub_of_interval (x := 1 / 100) (by norm_num) (by norm_num)]

/-- Lemma A.2(a) for `L`. -/
private theorem mass_ratio_le {δ : ℝ} (hδ : δ = gaussianMass s⁻¹ ((dual (sumDual h Λ) : Set (VAt h)) \ {0}))
    (h1 : δ < 1) (u : VAt h) :
    gaussianMass s (sumDual h Λ : Set (VAt h)) / rhoCoset s (sumDual h Λ) u ≤ (1 + δ) / (1 - δ) := by
  obtain ⟨hL, hsp⟩ := isLat_sumDual h hΛ
  exact gaussianMass_div_rhoCoset_le hL hs (hδ ▸ (flatness_eq ..).le) h1 (hsp ▸ Submodule.mem_top)

/-- Proof of 29.11, Step 1: the moment generating function, by Lemmas A.4 and A.2(a) for `L`. -/
theorem ex_exp_sumDual_le {δ : ℝ} (hδ : δ = gaussianMass s⁻¹ ((dual (sumDual h Λ) : Set (VAt h)) \ {0})) (small : δ < 1)
    (u a : VAt h) : (latticeGaussian (sumDual h Λ) s u).expectation (fun y => exp ⟪a, y.1 - u⟫_ℝ) ≤
      (1 + δ) / (1 - δ) * exp (s ^ 2 * ‖a‖ ^ 2 / (4 * π)) := by
  obtain ⟨hL, hsp⟩ := isLat_sumDual h hΛ
  have mem (x) : x ∈ linearSpan (sumDual h Λ) := hsp ▸ Submodule.mem_top
  grw [(latticeLaw_ex_exp hL hs (mem u) (mem a)).2, mul_div_assoc, mass_ratio_le h hΛ hs hδ small (-u), mul_comm]

/-- The same with `(1 + δ)/(1 - δ) ≤ 1.03`. -/
private theorem subgauss_sumDual (hδ : ∑ c, massAt ω c (Λ c) s ≤ 1 / 100) (u : VAt h) :
    PSubgaussUpTo 1.03 (latticeGaussian (sumDual h Λ) s u) (fun y => y.1 - u) s := .of_hasSum fun a => by
  obtain ⟨hL, hsp⟩ := isLat_sumDual h hΛ
  have mem (x) : x ∈ linearSpan (sumDual h Λ) := hsp ▸ Submodule.mem_top
  have small := delta_le_rat h hΛ hs hδ
  have summable := (latticeLaw_ex_exp hL hs (mem u) (mem ((2 * π) • a))).1
  have moment := ex_exp_sumDual_le h hΛ hs rfl (by linarith) u ((2 * π) • a)
  simp only [real_inner_smul_left] at summable moment
  refine ⟨_, moment.trans ?_, summable.hasSum⟩
  rw [norm_smul, norm_of_nonneg two_pi_pos.le]
  gcongr
  · exact (div_le_iff₀ (by linarith)).2 (by linarith)
  · exact le_of_eq (by field)

end Lattice

/-! ## Steps 1 and 2: linear forms, comparison with a Gaussian process -/

/-- `θ - t = ι(y - u)`. -/
private theorem form_iota_sub {h : IsOmega ω} (y u : VAt h) (x) :
    form (fun c => iota ω c (y.val c)) x x - form (fun c => iota ω c (u.val c)) x x =
      form (iotaV h (y - u)).val x x := by
  simp [val_iotaV]

section Steps

/-- (29.2): `‖ι‖² ≤ 9/8 ≤ (17/16)²`. -/
private theorem norm_iotaV : ‖(iotaV h).toContinuousLinearMap‖ ≤ 17 / 16 := by
  obtain ⟨-, -, bound, -⟩ := h.maps
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => le_of_sq_le_sq ?_ (by positivity)
  calc ‖iotaV h y‖ ^ 2 ≤ 9 / 8 * ‖y‖ ^ 2 := by simpa only [VNorm.norm_sq, VAt.norm_sq y, val_iotaV] using bound _ y.inV
    _ ≤ (17 / 16 * ‖y‖) ^ 2 := by nlinarith [sq_nonneg ‖y‖]

/-- The linear form `v_x : θ' ↦ b_θ'(x, x)` on `V`. -/
private noncomputable def formAt (x : RealAlgebra K) : StrongDual ℝ (VNorm K) :=
  ((form.flip x).flip x ∘ₗ VAt.val).toContinuousLinearMap

/-- Proof of 29.11, Step 2: `v_x(g) ≤ ‖H_g‖` for `x` in the unit ball `B`. -/
private theorem formAt_le {x} (hx : ‖x‖ ≤ 1) (g : VNorm K) : formAt x g ≤ ‖hermMat g.val‖ :=
  calc form g.val x x ≤ ‖(form g.val x x : ℂ)‖ := Complex.re_le_norm (form g.val x x)
    _ ≤ ‖hermMat g.val‖ * ‖x‖ ^ 2 := (trace_matrix g.inV).quad x ▸ norm_quad_le ..
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

variable {Λ : Conjugation K → Submodule ℤ K} (hΛ : ∀ c : Conjugation K, c.IsLattice (Λ c)) {s : ℝ} (hs : 0 < s)
  (hδ : ∑ c, massAt ω c (Λ c) s ≤ 1 / 100) (u : VAt h)
include hΛ hs hδ

/-- Proof of 29.11, Step 1: the `ψ₂`-norm `inf {r > 0 | E exp(X²/r²) ≤ 2}` of `X = ℓ(y - u)` is at most `2 s` times the
norm of the linear form `ℓ` with respect to `‖·‖_ω`. -/
private theorem psi_two_linear (ℓ : StrongDual ℝ (VAt h)) {r : ℝ} (hr : 2 * s * ‖ℓ‖ < r) :
    ∑' y, latticeGaussian (sumDual h Λ) s u y * .ofReal (exp (ℓ (y.1 - u) ^ 2 / r ^ 2)) ≤ 2 := by
  have := FiniteDimensional.complete ℝ (VAt h)
  obtain ⟨a, rfl⟩ := (InnerProductSpace.toDual ℝ (VAt h)).surjective ℓ
  rw [LinearIsometryEquiv.norm_map] at hr
  exact (subgauss_sumDual h hΛ hs hδ u).psi_two hs (by norm_num) a (hr.trans_le' (by gcongr; norm_num))

/-- Proof of 29.11, Step 2: the `ψ₂`-norm of `X_x - X_x'` is at most `C s` times the norm of `v_x - v_x'`. -/
private theorem psi_two_increment (v v' : StrongDual ℝ (VNorm K)) {r : ℝ} (hr : 17 / 8 * s * ‖v - v'‖ < r) :
    ∑' y, latticeGaussian (sumDual h Λ) s u y *
      .ofReal (exp ((v (iotaV h (y.1 - u)) - v' (iotaV h (y.1 - u))) ^ 2 / r ^ 2)) ≤ 2 :=
  psi_two_linear h hΛ hs hδ u ((v - v') ∘L (iotaV h).toContinuousLinearMap) <| lt_of_le_of_lt (by
    have := ((v - v').opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (norm_iotaV h) (norm_nonneg _))
    nlinarith) hr

/-- Proof of 29.11, Step 2: `E sup_(x ∈ B) |X_x| ≤ C s E sup_(x ∈ B) v_x(g) ≤ C s E ‖H_g‖`. -/
private theorem ex_sup_le :
    ∑' y, latticeGaussian (sumDual h Λ) s u y * ⨆ x ∈ Metric.closedBall 0 1, .ofReal |formAt x (iotaV h (y.1 - u))| ≤
        .ofReal (6180 * (17 / 8 * s)) * ∫⁻ g, ⨆ x ∈ Metric.closedBall 0 1, .ofReal (formAt x g) ∂stdGaussian (VNorm K) ∧
      ∫⁻ g, ⨆ x ∈ Metric.closedBall 0 1, .ofReal (formAt x g) ∂stdGaussian (VNorm K) ≤
        ∫⁻ g : VNorm K, .ofReal ‖hermMat g.val‖ ∂stdGaussian _ := by
  refine ⟨?_, lintegral_mono fun g => iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (formAt_le (by simpa using hx) g)⟩
  let _ : MeasurableSpace (sumDual h Λ) := ⊤
  simpa only [iSup_image, PMF.lintegral_toMeasure] using Chaining.majorizing_forms (μ := (latticeGaussian
    (sumDual h Λ) s u).toMeasure)
    (T := formAt '' Metric.closedBall 0 1) ⟨0, by simp, by ext; simp [formAt]⟩
    (A := fun y => iotaV h (y.1 - u)) measurable_from_top (M := 17 / 8 * s) (by positivity) fun v _ v' _ r hr => by
      rw [PMF.lintegral_toMeasure]
      exact psi_two_increment h hΛ hs hδ u v v' hr

end Steps

/-- `C₂ ≥ 1`. -/
theorem one_le_devC : 1 ≤ devC := by decide

/-- A deviation by more than `t ‖x‖²` at some `x` gives a point of the unit ball `B` with `|v_x| ≥ t`. -/
private theorem le_sup_of_lt {θ : VNorm K} {t : ℝ} {x} (hx : t * ‖x‖ ^ 2 < |form θ.val x x|) :
    .ofReal t ≤ ⨆ x ∈ Metric.closedBall 0 1, ENNReal.ofReal |formAt x θ| := by
  have norm_pos : 0 < ‖x‖ := norm_pos_iff.2 fun e => by simp [e] at hx
  refine le_iSup₂_of_le (‖x‖⁻¹ • x) (by simp [norm_smul, norm_pos.ne']) (ENNReal.ofReal_le_ofReal ?_)
  change _ ≤ |form _ _ _|
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← sq]
  rw [abs_mul, abs_of_pos (by positivity), inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hx.le

/-- Lemma 29.11, with a value for `C₂`: Steps 2 and 3, and Markov's inequality; by components `randomForms`. -/
theorem deviation (K : Type) [Field K] [NumberField K] [GaloisOverReal K] : Deviation K devC := by
  intro ω h s hs Λ u hΛ hu hδ
  obtain ⟨u, rfl⟩ := VAt.exists_val h hu
  have degree_pos : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have root_pos : 0 < √(conjugationCount K + logb 2 (2 * finrank ℚ K)) :=
    sqrt_pos.2 (add_pos_of_pos_of_nonneg (by positivity) (logb_nonneg one_lt_two (by linarith)))
  obtain ⟨compare, gaussian_le⟩ := ex_sup_le h hΛ hs hδ u
  have gaussian := gaussian_le.trans norm_hermMat
  generalize √(conjugationCount K + logb 2 (2 * finrank ℚ K)) = Z at gaussian root_pos ⊢
  let _ : MeasurableSpace (sumDual h Λ) := ⊤
  let μ := (latticeGaussian (sumDual h Λ) s u).toMeasure
  let X (y : sumDual h Λ) := ⨆ x ∈ Metric.closedBall 0 1, ENNReal.ofReal |formAt x (iotaV h (y.1 - u))|
  have bound_pos : 0 < devC * s * Z := by have := one_le_devC; positivity
  have mean_le : ∫⁻ y, X y ∂μ ≤ .ofReal (devC * s * Z) * .ofReal (1 / 16) := by
    rw [PMF.lintegral_toMeasure, ← ENNReal.ofReal_mul bound_pos.le]
    grw [compare, gaussian, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num [devC]
    linarith [mul_pos hs root_pos]
  have markov : μ {y | .ofReal (devC * s * Z) ≤ X y} ≤ .ofReal (1 / 16) :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 bound_pos).ne' ENNReal.ofReal_ne_top).1
      ((mul_meas_ge_le_lintegral measurable_from_top _).trans mean_le)
  rw [pi_lawAt_eq h hΛ hs, PMF.pr_map, ← compl_compl (_ ⁻¹' _), PMF.pr_compl]
  refine le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_)
  refine (((latticeGaussian ..).toOuterMeasure_apply_le_toMeasure_apply _).trans (measure_mono fun y hy => ?_)).trans
    (markov.trans_eq (by norm_num))
  obtain ⟨x, hx⟩ : ∃ x, _ < _ := by simpa using hy
  rw [form_iota_sub] at hx
  exact le_sup_of_lt hx

omit [GaloisOverReal K] in
/-- The deviation bound by components. -/
private theorem Deviation.randomForms {C₂ : ℝ} (dev : Deviation K C₂) : RandomForms K C₂ := by
  intro ω u Λ s near hs lattices
  have h : IsOmega ω := nearOne_of_ev near
  simp only [traceSum_eq, Complex.ofReal_re, ← innAt_apply, Conjugation.fixes_iff, ← Complex.ofReal_sub,
    Complex.norm_real]
  exact fun mass => ⟨fun c => dualAt ω c (Λ c), fun c => iota ω c, fun _ _ => .rfl,
    fun c y _ => ⟨iota_mem ω c y, fun _ => tr_iota h.inV y⟩,
    dev ω h s hs Λ u (fun c => (lattices c).1) (fun c => c.fixes_iff.1 (lattices c).2) mass⟩

/-- PAPER. Lemma 29.11, with the absolute constant `C₂ = devC`. -/
theorem randomForms (K : Type) [Field K] [NumberField K] [GaloisOverReal K] : 1 ≤ devC ∧ RandomForms K devC :=
  ⟨one_le_devC, (deviation K).randomForms⟩

/-! ## The case `k = 1`: tail bounds for the entries of the diagonal matrix -/

/-- The real part of the entry `ι_c(y_c)_σ` as a linear form in `y ∈ V`. -/
private noncomputable def entry (c : Conjugation K) (σ : K →+* ℂ) : StrongDual ℝ (VAt h) :=
  LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ (RealAlgebra.evHom σ).toLinearMap ∘ₗ iota ω c ∘ₗ .proj c ∘ₗ VAt.val)

/-- Remark 29.12: by `|θ'_(c,σ)| ≤ ‖θ'‖_V` and (29.2), the linear forms have norm at most `(9/8)^(1/2)` for `‖·‖_ω`. -/
private theorem norm_entry_le (c σ) : ‖entry h c σ‖ ≤ √(9 / 8) := (entry h c σ).opNorm_le_bound (sqrt_nonneg _) fun y =>
  (Complex.abs_re_le_norm _).trans <| (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_sqrt (by norm_num), VAt.norm_sq]
    exact h.norm_iota_sq_le y.inV c σ) (by positivity)).2

private theorem threshold_le {n : ℝ} (hn : 1 ≤ n) :
    1 / π * (9 / 8 + 2 * log (32 * n) * (9 / 8)) ≤ 2 ^ 2 * (1 + logb 2 (2 * n)) := by logs

section Tails

variable {Λ : Conjugation K → Submodule ℤ K} (hΛ : ∀ c : Conjugation K, c.IsLattice (Λ c)) {s : ℝ} (hs : 0 < s)
  (u : VAt h)
include hΛ hs

/-- Remark 29.12: A.2(a) and (b) for the operator of rank one that corresponds to a linear form of norm at most
`(9/8)^(1/2)`. -/
private theorem form_tail {δ : ℝ} (hδ : δ = gaussianMass s⁻¹ ((dual (sumDual h Λ) : Set (VAt h)) \ {0})) (h1 : δ < 1)
    {ℓ : StrongDual ℝ (VAt h)} (hℓ : ‖ℓ‖ ≤ √(9 / 8)) {x : ℝ} (hx : 0 ≤ x) :
    (latticeGaussian (sumDual h Λ) s u).prob {y | s ^ 2 / π * (9 / 8 + 2 * x * (9 / 8)) ≤ ℓ (y.1 - u) ^ 2} ≤
      (1 + δ) / (1 - δ) * exp (-x) := by
  obtain ⟨hL, hsp⟩ := isLat_sumDual h hΛ
  have h0 : 0 ≤ δ := hδ ▸ gaussianMass_nonneg ..
  have := FiniteDimensional.complete ℝ (VAt h)
  obtain ⟨v, rfl⟩ := (toDual ℝ (VAt h)).surjective ℓ
  rcases eq_or_ne v 0 with rfl | hv
  · rw [Set.eq_empty_of_forall_notMem (s := {y | _}) fun y hy => ?_, PMF.pr_empty]
    · positivity
    · exact absurd (show _ ≤ _ from hy) (by simpa using by positivity)
  rw [LinearIsometryEquiv.norm_map, le_sqrt (norm_nonneg _) (by norm_num)] at hℓ
  refine ((PMF.pr_mono _ fun y hy => ?_).trans (latticeGaussian_inner_tail hL hs (hsp ▸ Submodule.mem_top) hv hx)).trans
    (mul_le_mul_of_nonneg_right (mass_ratio_le h hΛ hs hδ h1 _) (exp_pos _).le)
  rw [Set.mem_ofPred_eq] at hy ⊢
  refine le_trans ?_ hy
  gcongr

/-- Remark 29.12: the sum of the probabilities for `x = log 32n` and the `n` entries. -/
private theorem entries_tail (hδ : ∑ c, massAt ω c (Λ c) s ≤ 1 / 100) (c : Conjugation K) :
    (latticeGaussian (sumDual h Λ) s u).prob {y | ∃ σ, s ^ 2 / π * (9 / 8 + 2 * log (32 * finrank ℚ K) * (9 / 8)) ≤
      entry h c σ (y.1 - u) ^ 2} ≤ 1 / 16 := by
  have hn : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have small := delta_le_rat h hΛ hs hδ
  refine (PMF.pr_le_sum_of_subset _ fun _ => id).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ =>
    form_tail h hΛ hs u rfl (by linarith) (norm_entry_le h c σ) (log_nonneg (by linarith))).trans ?_)
  generalize gaussianMass s⁻¹ ((dual (sumDual h Λ) : Set (VAt h)) \ {0}) = δ at small
  rw [Finset.card_univ, Embeddings.card, nsmul_eq_mul, exp_neg, exp_log (by positivity)]
  calc _ = (1 + δ) / (1 - δ) / 32 := by field_simp
    _ ≤ 2 / 32 := by
      gcongr
      rw [div_le_iff₀ (by linarith)]
      linarith
    _ = _ := by norm_num

end Tails

/-- Lemma 29.11 for `k = 1` from A.2(a), (b) in place of Steps 2 and 3 of its proof; this gives `C₂ = 2`. -/
theorem deviation_of_unique (hk : conjugationCount K = 1) : Deviation K 2 := by
  intro ω h s hs Λ u hΛ hu hδ
  obtain ⟨u, rfl⟩ := VAt.exists_val h hu
  obtain ⟨_, ⟨c⟩⟩ := Nat.card_eq_one_iff_unique.1 hk
  have hn : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have root_nonneg : 0 ≤ 1 + logb 2 (2 * finrank ℚ K : ℝ) :=
    add_nonneg zero_le_one (logb_nonneg one_lt_two (by linarith))
  have tails := entries_tail h hΛ hs u hδ c
  rw [pi_lawAt_eq h hΛ hs, PMF.pr_map, ← compl_compl (_ ⁻¹' _), PMF.pr_compl, hk, Nat.cast_one]
  refine le_sub_comm.1 ((PMF.pr_mono _ fun y hy => ?_).trans (tails.trans_eq (by norm_num)))
  by_contra! small
  refine hy fun x => ?_
  rw [form_iota_sub]
  refine (trace_one.2 _ x).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [Fintype.sum_subsingleton _ c, pi_norm_le_iff_of_nonneg (by positivity)]
  intro σ
  rw [← Complex.abs_re_eq_norm.2 ((hermMat_diagonal hk (iotaV h (y.1 - u)).inV).2 c σ)]
  refine abs_le_of_sq_le_sq (le_trans (not_le.1 fun e => small ⟨σ, e⟩).le ?_) (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt root_nonneg]
  convert mul_le_mul_of_nonneg_left (threshold_le hn) (sq_nonneg s) using 1 <;> ring

/-- PAPER. Remark 29.12, last sentence: Lemma 29.11 for `k = 1`, with `C₂ = 2`. -/
theorem randomForms_of_unique (K : Type) [Field K] [NumberField K] [GaloisOverReal K] (hk : conjugationCount K = 1) :
    RandomForms K 2 := (deviation_of_unique hk).randomForms

end QL.NumberFields
