/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.ModuleTrial.Frame
import QL.Num.Logs.Basic
import QL.P02.Sis.Trial
import QL.Prob.Sampling.Retry
import QL.Prob.Distance.Measure
import QL.Analysis.Matrix.OpNorm
import QL.P02.Trial.Perturb
import QL.P02.Hidden
public import QL.P02.Sis.Core
import QL.Prob.Pmf.Uniform
import QL.Algebra.Negacyclic.Conjugate
import QL.Prob.Measure.Mixture

/-! # Paper 2, Section 10.2: the trial for Module-SIS (Algorithm 10.9, Proposition 10.10) -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule Matrix MeasureTheory Common End
open scoped Matrix.Norms.L2Operator

/-! ## Conditioning on a first draw that may fail -/

section
variable {n : ℕ} {G : Type} [Fintype G] {c ε κ K : ℝ} {b P s : ℚ} {B : List (QVec n)}

/-- A mixture of trials is a trial; the bound in (Subspace avoidance) is the mean of the bounds. -/
private theorem TrialWith.mix_ex (ν : PMF G) {k : G → ℝ} {μ : G → Measure (TrialOut n)}
    [∀ g, IsProbabilityMeasure (μ g)] (h : ∀ g ∈ ν.support, TrialWith c (k g) ε b P κ K B s (μ g)) :
    TrialWith c (ν.expectation k) ε b P κ K B s (ν.mix μ) := by
  have ae {p : TrialOut n → Prop} (hp : ∀ g ∈ ν.support, ∀ᵐ x ∂μ g, p x) : ∀ᵐ x ∂ν.mix μ, p x := by
    refine Measure.ae_sum_iff.2 fun g => ?_
    by_cases hg : g ∈ ν.support
    · exact Measure.ae_smul_measure (hp g hg) _
    · simp [(ν.apply_eq_zero_iff g).2 hg]
  have bounded : ∀ᵐ o ∂ν.mix μ, ∀ i j, |o.1 i j| ≤ K := ae fun g hg => (h g hg).mom
  have mean : meanMat (ν.mix μ) (·.1) = ∑ g, ν.real g • meanMat (μ g) (·.1) := by
    ext i j
    have entry : Integrable (fun o : TrialOut n => o.1 i j) (ν.mix μ) :=
      .of_bound (measurable_outEntry i j).aestronglyMeasurable K (bounded.mono fun _ le => le i j)
    simpa [meanMat, Matrix.sum_apply, PMF.ex_fintype] using ν.integral_mix μ entry
  refine ⟨inferInstance, ae fun g hg => (h g hg).cols, ae fun g hg => (h g hg).vec, fun w hw => ?_, fun S hS => ?_,
    bounded⟩
  · calc _ ≤ ν.expectation fun g => ‖lin (meanMat (μ g) (·.1))ᵀ w‖ := by
          rw [mean, transpose_sum, map_sum, LinearMap.sum_apply, PMF.ex_fintype]
          refine (norm_sum_le ..).trans_eq ?_
          simp only [transpose_smul, map_smul, LinearMap.smul_apply, norm_smul, norm_of_nonneg (ν.real_nonneg _)]
      _ ≤ _ := PMF.ex_le fun g hg => (h g hg).blind w hw
  · have outside := ν.real_mix μ (measurableSet_outside S)
    calc _ ≤ ν.expectation fun g => (meanMat (μ g) (·.1)).trace + 10 * (μ g).real (Outside S) :=
          PMF.ex_le_ex fun g hg => (h g hg).dich S hS
      _ = _ := by
          simp only [mean, outside, PMF.ex_fintype, trace_sum, trace_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
            Finset.mul_sum, mul_left_comm]

/-- The matrix `0` and no vector. -/
private theorem TrialWith.failure (hK : 0 ≤ K) (hc : 0 ≤ c) (hκ : 0 ≤ κ) :
    TrialWith c 0 ε b P κ K B s (.dirac (0, none)) := by
  have mean : meanMat (.dirac ((0, none) : TrialOut n)) (·.1) = 0 :=
    Matrix.ext fun i j => integral_dirac' _ _ (measurable_outEntry i j).stronglyMeasurable
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_, ?_, fun w _ => ?_, fun S _ => ?_, ?_⟩
  · exact ae_dirac_eq (α := TrialOut n) _ ▸ fun j => zero_mem _
  · exact ae_dirac_eq (α := TrialOut n) _ ▸ nofun
  · rw [mean, transpose_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity
  · rw [mean, trace_zero, zero_add]
    positivity
  · simpa [ae_dirac_eq] using fun _ _ => hK

/-- A first draw of `g`; if it fails, the matrix `0` and no vector are returned. -/
theorem TrialWith.mix {κ' r : ℝ} (ν : PMF (Option G)) {μ : G → Measure (TrialOut n)} [∀ g, IsProbabilityMeasure (μ g)]
    (h : ∀ g, some g ∈ ν.support → TrialWith c κ' ε b P κ K B s (μ g)) (hK : 0 ≤ K) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hκ' : 0 ≤ κ') (hr : ν.prob {none} ≤ 1 - r) :
    TrialWith c (r * κ') ε b P κ K B s (ν.mix fun o => o.elim (.dirac (0, none)) μ) := by
  have prob : ∀ o : Option G, IsProbabilityMeasure (α := TrialOut n) (o.elim (.dirac (0, none)) μ)
    | none => Measure.dirac.isProbabilityMeasure
    | some g => inferInstanceAs (IsProbabilityMeasure (μ g))
  have mixture := TrialWith.mix_ex ν (k := fun o => o.elim 0 fun _ => κ') (μ := fun o => o.elim (.dirac (0, none)) μ)
    fun | none, _ => .failure hK hc hκ | some g, hg => h g hg
  have success : r ≤ ∑ g, ν.real (some g) := by linarith [ν.sum_real, Fintype.sum_option ν.real, ν.pr_singleton none]
  have mean_ge : r * κ' ≤ ν.expectation fun o => o.elim 0 fun _ => κ' := by
    simpa [PMF.ex_fintype, ← Finset.sum_mul] using mul_le_mul_of_nonneg_right success hκ'
  exact { mixture with dich := fun S hS => mean_ge.trans (mixture.dich S hS) }

end

/-! ## The algorithm -/

variable {N d m p q : ℕ}
  {a : ℕ} {B : List (QVec (2 ^ a * d))} {β δ ε C : ℝ} {b P η s : ℚ} {𝒪 : MsisOrc (2 ^ a) d m q}
    {T : Bool × ℝ → ℝ}

namespace MsisNumbers

variable (h : MsisNumbers a d m p q β δ ε b P η)
include h

private theorem eps_le_div : ε ≤ δ / (2 ^ 20 * ((2 ^ a * d : ℕ) * m) ^ 4) := by
  have ⟨two_le, one_le, eps_le⟩ := And.intro h.two_le (And.intro h.one_le h.eps_le)
  generalize 2 ^ a * d = n at *
  logs [cM, h.delta_pos, h.delta_le]

theorem params : Params (2 ^ a * d) m β ε δ b P η := by
  refine { h with one_le_h := h.one_le_beta, eps_le := h.eps_le_div.trans ?_ }
  have two_le := h.two_le
  generalize 2 ^ a * d = n at *
  logs [h.one_le, h.delta_pos]

variable [NeZero q]

theorem numbers (pair : TrialPair b B s) : (msisScheme (2 ^ a) (2 ^ a * d) m q).Numbers B β ε δ b P η 1 s :=
  ⟨h.params, one_pos, fun _ => le_rfl, fun _ => le_rfl, fun _ => NeZero.pos q, pair⟩

variable (hB : Indep B) (hm : IsMod (xMatrix (2 ^ a) _) (latL B)) {g : Frame (2 ^ a) p B} (hg : g.Good)
include hB hm hg

private theorem isIso : g.IsIso q := by
  obtain ⟨e, -, hq⟩ := h.pow
  exact hg.isIso (dvd_mul_right ..) hB hm h.prime hq

/-- The map `ι` on the first `k` entries is a bijection. -/
theorem msisInst_bijective : Function.Bijective (msisInst (N := 2 ^ a) (d := d) (m := m) (g.iota q)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y same => funext fun l => ?_, by simp [pow_mul]⟩
  have entry (r : ℕ) (hr : r < 2 ^ a * d) := congrFun (congrFun (congrFun same l)
    ⟨r / 2 ^ a, Nat.div_lt_of_lt_mul hr⟩) ⟨r % 2 ^ a, Nat.mod_lt r (Nat.two_pow_pos a)⟩
  simp only [msisInst, Nat.div_add_mod'] at entry
  have head : (fun i : Fin B.length => if h' : i.1 < 2 ^ a * d then x l ⟨i, h'⟩ else 0) =
      fun i : Fin B.length => if h' : i.1 < 2 ^ a * d then y l ⟨i, h'⟩ else 0 := by
    refine vecMul_injective_of_isUnit (isUnit_nonsing_inv_iff.2 (h.isIso hB hm hg).unit) (funext fun r => ?_)
    simpa only [dite_eq_left r.2, Frame.iota] using entry r (r.2.trans_le hB.length_le)
  funext i
  by_cases lt : i.1 < B.length
  · simpa using congrFun head ⟨i, lt⟩
  · simpa only [dite_eq_right lt] using entry i i.2

end MsisNumbers

private theorem actMat_sum {ι : Type} {n : ℕ} (s : Finset ι) (c : ι → Fin N → ℤ) :
    actMat n (∑ i ∈ s, c i) = ∑ i ∈ s, actMat n (c i) := by
  simp only [actMat, Finset.sum_apply, Int.cast_sum, Finset.sum_smul]
  exact Finset.sum_comm

/-- `ι` is inverse to the map of Lemma 10.8. -/
private theorem sub_iota_mem [NeZero q] {n : ℕ} {B : List (QVec n)} (hn : 2 ^ a ∣ n) (hB : Indep B)
    (hm : IsMod (xMatrix (2 ^ a) n) (latL B)) {g : Frame (2 ^ a) p B} (hu : IsUnit (g.mat.map (Int.cast : ℤ → ZMod q)))
    {y} (hy : y ∈ listSpan ℤ (B.map fun v => (q : ℚ)⁻¹ • v)) {E : Fin (B.length / 2 ^ a) → Fin (2 ^ a) → ℤ}
    (hE : (fun r => (inRow E r : ZMod q)) = (fun r => ((q * coords B y r).num : ZMod q)) ᵥ* g.iota q) :
    y - (q : ℚ)⁻¹ • ∑ i, actMat n (E i) *ᵥ g.vec i ∈ listSpan ℤ B := by
  obtain ⟨mem, integral⟩ := hB.exists_coords (NeZero.ne q) hy
  rw [g.sum_actMat hn hB hm]
  refine (hB.coords_int (sub_mem mem (smul_mem _ _ (vecMul_rowsOf_mem B _)))).2 fun r => ?_
  have residue : ((inRow E ᵥ* g.mat) r : ZMod q) = (q * coords B y r).num := by
    refine (RingHom.map_vecMul (Int.castRingHom (ZMod q)) ..).trans ?_
    rw [show Int.castRingHom (ZMod q) ∘ inRow E = _ from hE, Frame.iota, vecMul_vecMul, Int.coe_castRingHom,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu), vecMul_one]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 residue
  have multiple : q * coords B y r - (inRow E ᵥ* g.mat) r = q * k := by
    rw [← integral]
    exact_mod_cast hk
  refine ⟨k, ?_⟩
  rw [coords_sub, coords_smul, hB.coords_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith [multiple]

/-! ## What holds of every answer -/

section
variable {n : ℕ} {z : Fin m → Fin N → ℤ}

theorem coefSq_pos (hz : z ≠ 0) : 0 < coefSq z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ _,
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩⟩

private theorem coefSq_nonneg : (0 : ℝ) ≤ (coefSq z : ℚ) := by
  unfold coefSq
  positivity

/-- The matrix `f / ‖z‖`, where `f` has the columns `z̄_i w`. -/
private noncomputable def conjCols (z : Fin m → Fin N → ℤ) (w : Vec (Fin n)) : Pts n m :=
  WithLp.toLp 2 fun l => (√(coefSq z : ℚ))⁻¹ • lin (matR (actMat n (z l)))ᵀ w

private theorem vecR_msisComb (y : Fin m → QVec n) :
    toSpace ((msisScheme N n m q).comb z y) = ∑ l, lin (matR (actMat n (z l))) ((msisScheme N n m q).tens y l) := by
  ext i
  simp [msisScheme, Scheme.tens, ← vecR_mulVec]

private theorem inner_uhat (σ : ℝ) (w : Vec (Fin n)) (y : Fin m → QVec n) :
    inner ℝ w ((msisScheme N n m q).uhat σ z y) = inner ℝ (conjCols z w) ((msisScheme N n m q).pt σ y) := by
  rw [Scheme.uhat, vecR_msisComb, Scheme.pt, real_inner_smul_right, real_inner_smul_right, inner_sum, PiLp.inner_apply,
    mul_inv, mul_assoc, Finset.mul_sum]
  simp only [conjCols, real_inner_smul_left, inner_lin, transpose_transpose]
  rfl

/-- PAPER. P02, before Algorithm 10.9: `c ↦ c̄` is an automorphism of `𝒪` that maps `x` to `x⁻¹`, and `conjCoef` gives
its coefficients. -/
theorem conj_spec [NeZero N] : Function.Bijective (Negacyclic.conjugate : Negacyclic ℤ N → Negacyclic ℤ N) ∧
    Negacyclic.conjugate (Negacyclic.zeta ℤ N) * Negacyclic.zeta ℤ N = 1 ∧ ∀ c : Fin N → ℤ,
      Negacyclic.ofCoefficients (conjCoef c) = Negacyclic.conjugate (Negacyclic.ofCoefficients c) :=
  ⟨Function.Involutive.bijective Negacyclic.conjugate_conjugate, Negacyclic.conjugate_zeta_mul,
    Negacyclic.ofCoefficients_conjCoef⟩

/-- PAPER. P02, before Algorithm 10.9: `Σ_z` is the matrix of the action of `∑ z_i z̄_i`. -/
theorem sigmaMat_eq_actMat [NeZero N] (hn : N ∣ n) (z : Fin m → Fin N → ℤ) :
    sigmaMat n z =
      actMat n (∑ i, Negacyclic.ofCoefficients (z i) * Negacyclic.ofCoefficients (conjCoef (z i))).coefficients := by
  simp only [sigmaMat, map_sum, actMat_sum, actMat_coef_mul hn,
    Negacyclic.coefficients_ofCoefficients]

variable [NeZero N] (hn : N ∣ n)
include hn

private theorem norm_matR_actMat_le (c : Fin N → ℤ) : ‖matR (actMat n c)‖ ≤ √(N * (∑ j, c j ^ 2 : ℤ)) :=
  (l2_opNorm_le_iff (sqrt_nonneg _)).2 fun y => (le_sqrt_of_sq_le (norm_actMat_le hn c y)).trans_eq
    (by rw [sqrt_mul (by positivity), sqrt_sq (norm_nonneg _)])

/-- P02, proof of Proposition 10.10: `Σ_z` is the sum of the products of the matrices of the `z_i` with their
transposes; it is symmetric and positive semidefinite, `‖Σ_z‖ ≤ N ‖z‖²` and `‖X z‖ ≤ √N ‖z‖ ‖X‖_F`. -/
theorem sigmaMat_spec : sigmaMat n z = ∑ i, actMat n (z i) * (actMat n (z i))ᵀ ∧ (sigmaMat n z).IsSymm ∧
    (matR (sigmaMat n z)).PosSemidef ∧ ‖matR (sigmaMat n z)‖ ≤ N * (coefSq z : ℚ) ∧
    ∀ X : Pts n m, ‖∑ l, lin (matR (actMat n (z l))) (X l)‖ ≤ √N * √(coefSq z : ℚ) * ‖X‖ := by
  have gram : sigmaMat n z = ∑ i, actMat n (z i) * (actMat n (z i))ᵀ := by simp only [sigmaMat, actMat_conjCoef hn]
  have gram_real : matR (sigmaMat n z) = ∑ i, matR (actMat n (z i)) * (matR (actMat n (z i)))ᵀ := by
    ext i j
    simp [gram, Matrix.sum_apply, Matrix.mul_apply]
  have term (l) : ‖matR (actMat n (z l)) * (matR (actMat n (z l)))ᵀ‖ ≤ N * (∑ j, z l j ^ 2 : ℤ) := by
    grw [norm_mul_le, l2_opNorm_transpose, ← sq, norm_matR_actMat_le hn, sq_sqrt (by positivity)]
  refine ⟨gram, by simp [gram, IsSymm, transpose_sum], ?_, ?_, fun X => ?_⟩
  · exact gram_real ▸ posSemidef_sum _ fun i _ => posSemidef_self_mul_conjTranspose _
  · grw [gram_real, norm_sum_le, Finset.sum_le_sum fun l _ => term l]
    simp [coefSq, Finset.mul_sum]
  · refine le_of_sq_le_sq ?_ (by positivity)
    grw [norm_sum_le, Finset.sum_le_sum fun l _ => (norm_lin_le ..).trans
      (mul_le_mul_of_nonneg_right (norm_matR_actMat_le hn (z l)) (norm_nonneg _)), Finset.sum_mul_sq_le_sq_mul_sq]
    rw [mul_pow, mul_pow, sq_sqrt N.cast_nonneg, sq_sqrt coefSq_nonneg, PiLp.norm_sq_eq_of_L2,
      Finset.sum_congr rfl fun i _ => sq_sqrt (by positivity), ← Finset.mul_sum]
    simp [coefSq]

private theorem matR_sig : matR ((msisScheme N n m q).sig z) =
    ((coefSq z : ℚ) : ℝ)⁻¹ • ∑ l, matR (actMat n (z l)) * (matR (actMat n (z l)))ᵀ := by
  ext i j
  simp [msisScheme, (sigmaMat_spec hn).1, Matrix.sum_apply, Matrix.mul_apply]

/-- `⟨f, f'⟩ = ⟨w, Σ_z v⟩`, divided by `‖z‖²`. -/
private theorem inner_conjCols (w v : Vec (Fin n)) :
    inner ℝ w (lin (matR ((msisScheme N n m q).sig z)) v) = inner ℝ (conjCols z w) (conjCols z v) := by
  rw [matR_sig hn, PiLp.inner_apply (conjCols z w)]
  simp only [conjCols, real_inner_smul_left, real_inner_smul_right, inner_lin, transpose_transpose, map_smul, map_sum,
    LinearMap.smul_apply, LinearMap.sum_apply, inner_sum, lin_mul, ← mul_assoc, ← mul_inv, mul_self_sqrt coefSq_nonneg,
    Finset.mul_sum]

/-- `‖Σ_z / ‖z‖²‖ ≤ N` -/
private theorem opNorm_msisSig_le : ‖matR ((msisScheme N n m q).sig z)‖ ≤ N := by
  have scaled : matR ((msisScheme N n m q).sig z) = ((coefSq z : ℚ) : ℝ)⁻¹ • matR (sigmaMat n z) := by
    ext i j
    simp [msisScheme]
  grw [scaled, norm_smul, (sigmaMat_spec hn).2.2.2.1]
  rw [norm_of_nonneg (inv_nonneg.2 coefSq_nonneg), mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (inv_mul_le_one_of_le₀ le_rfl coefSq_nonneg)

/-- `‖f‖ ≤ √N ‖z‖ ‖w‖`, because `‖f‖² = ⟨w, Σ_z w⟩`. -/
private theorem norm_conjCols_le (w : Vec (Fin n)) : ‖conjCols z w‖ ≤ √N * ‖w‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ = ⟪w, lin (matR ((msisScheme N n m 1).sig z)) w⟫_ℝ := by rw [inner_conjCols hn, real_inner_self_eq_norm_sq]
    _ ≤ ‖w‖ * (N * ‖w‖) := by grw [real_inner_le_norm, norm_lin_le, opNorm_msisSig_le hn]
    _ = _ := by rw [mul_pow, sq_sqrt N.cast_nonneg]; ring

/-- `‖u‖² ≤ N ‖z‖² ‖σ X‖²` -/
private theorem normSq_msisComb_le (y : Fin m → QVec n) : (normSq ((msisScheme N n m q).comb z y) : ℝ) ≤
    N * (msisScheme N n m q).nsq z * ‖(msisScheme N n m q).tens y‖ ^ 2 := by
  grw [← norm_vecR_sq, vecR_msisComb, (sigmaMat_spec hn).2.2.2.2, mul_pow, mul_pow, sq_sqrt N.cast_nonneg,
    sq_sqrt coefSq_nonneg]
  rfl

end

section
variable {z : Fin m → Fin (2 ^ a) → ℤ} (hB : Indep B) (hm : IsMod (xMatrix (2 ^ a) _) (latL B))
include hB hm

/-- `tr (π_V Σ_z) = k ‖z‖²`: the trace of `∑ z_i z̄_i` over `ℚ` is `N` times its constant coefficient `‖z‖²`. -/
private theorem trace_msisSig (hz : z ≠ 0) :
    (projL B * (msisScheme (2 ^ a) (2 ^ a * d) m q).sig z).trace = B.length := by
  have hn : 2 ^ a ∣ 2 ^ a * d := dvd_mul_right ..
  have constant : (∑ i, Negacyclic.ofCoefficients (z i) * Negacyclic.ofCoefficients (conjCoef (z i))).coefficients 0 =
      coefSq z := by
    simp only [map_sum, Finset.sum_apply, Negacyclic.ofCoefficients_conjCoef,
      Negacyclic.coefficients_mul_conjugate_zero,
      Negacyclic.coefficients_ofCoefficients, coefSq, sq]
  change (projL B * ((coefSq z : ℚ)⁻¹ • sigmaMat _ z)).trace = _
  rw [Matrix.mul_smul, trace_smul, sigmaMat_eq_actMat hn, hm.trace_actMat hn hB, Negacyclic.trace_eq,
    Negacyclic.coefficients_map, constant, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (hm.dvd_length hn hB),
      smul_eq_mul,
    mul_comm, eq_intCast, mul_inv_cancel_right₀ (Int.cast_ne_zero.2 (coefSq_pos hz).ne')]

/-- If `z` solves the instance, then `u ∈ M`. -/
theorem MsisNumbers.answer [NeZero q] (h : MsisNumbers a d m p q β δ ε b P η) {g : Frame (2 ^ a) p B}
    (hg : g.Good) {y w} (hy : (msisScheme (2 ^ a) (2 ^ a * d) m q).Sample B y)
    (hz : (ModuleSIS (2 ^ a) d m q β).IsSolution (msisInst (g.iota q) (formInput B y w)) z) :
    (msisScheme (2 ^ a) (2 ^ a * d) m q).Answer B (2 ^ a : ℕ) y z := by
  have hn : 2 ^ a ∣ 2 ^ a * d := dvd_mul_right ..
  refine ⟨?_, Int.cast_pos.2 (coefSq_pos hz.1), normSq_msisComb_le hn y, opNorm_msisSig_le hn⟩
  have iso : g.IsIso q := h.isIso hB hm hg
  have lt (i : Fin (B.length / 2 ^ a)) : i.1 < d := i.2.trans_le (Nat.div_le_of_le_mul hB.length_le)
  let E (l) (i : Fin (B.length / 2 ^ a)) (j) : ℤ := (msisInst (g.iota q) (formInput B y w) l ⟨i, lt i⟩ j).val
  have sample (l) : y l - (q : ℚ)⁻¹ • ∑ i, actMat (2 ^ a * d) (E l i) *ᵥ g.vec i ∈ listSpan ℤ B := by
    refine sub_iota_mem hn hB hm iso.unit (hy l) (funext fun r => ?_)
    have index : r.1 / 2 ^ a < B.length / 2 ^ a := Nat.div_lt_div_of_lt_of_dvd (IsMod.dvd_length hn hB hm) r.2
    simp only [inRow, dite_eq_left index, E, Int.cast_natCast, ZMod.natCast_zmod_val, msisInst, Nat.div_add_mod',
      dite_eq_left r.2]
    congr 1
    funext r
    simp [formInput, formOne, r.2.trans_le hB.length_le]
  have solution :
      (q : ℚ)⁻¹ • ∑ i, actMat _ (∑ l, Negacyclic.ofCoefficients (z l) * Negacyclic.ofCoefficients (E l i)).coefficients
        *ᵥ g.vec i ∈
      listSpan ℤ B := by
    refine (iso.kernel _).2 fun i => (Negacyclic.reduce_eq_zero_iff _).1 ?_
    simpa only [map_sum, map_mul, Negacyclic.map_ofCoefficients, E, eq_intCast, Int.cast_natCast,
      ZMod.natCast_zmod_val] using
      hz.2.1 ⟨i, lt i⟩
  have closed (l) : actMat _ (z l) *ᵥ (y l - (q : ℚ)⁻¹ • ∑ i, actMat _ (E l i) *ᵥ g.vec i) ∈ listSpan ℤ B := by
    rw [mem_spanZ, vecR_mulVec]
    exact hm.actMat_mem _ (mem_spanZ.1 (sample l))
  convert add_mem solution (Submodule.sum_mem _ fun l (_ : l ∈ Finset.univ) => closed l) using 1
  simp only [map_sum, actMat_sum, actMat_coef_mul hn, Negacyclic.coefficients_ofCoefficients,
    sum_mulVec, mulVec_sub,
    mulVec_smul, mulVec_sum, mulVec_mulVec, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [Finset.sum_comm, add_sub_cancel]
  rfl

end

/-! ## Proposition 10.10 -/

private theorem isUnit_matR_actMat {n : ℕ} (hn : 2 ^ a ∣ n) {c : Fin (2 ^ a) → ℤ} (hc : c ≠ 0) :
    IsUnit (matR (actMat n c)).det := by
  have cast := (isUnit_actMat hn hc).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at cast

/-- `f ≠ 0`, because some `z_i` is a nonzero element of the field `ℚ𝒪`. -/
private theorem norm_conjCols_pos {n : ℕ} (hn : 2 ^ a ∣ n) {z : Fin m → Fin (2 ^ a) → ℤ} (hz : z ≠ 0)
    {w : Vec (Fin n)} (hw : ‖w‖ = 1) : 0 < ‖conjCols z w‖ := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hz
  have root_pos : 0 < √(coefSq z : ℚ) := sqrt_pos.2 (mod_cast coefSq_pos hz)
  have column : lin (matR (actMat n (z l)))ᵀ w ≠ 0 := fun e => by
    have zero : w = 0 := lin_injective (isUnit_det_transpose _ (isUnit_matR_actMat hn hl)) (e.trans (map_zero _).symm)
    simp [zero] at hw
  exact norm_pos_iff.2 fun e => smul_ne_zero (inv_ne_zero root_pos.ne') column (congrArg (· l) e)

/-- Lemma 5.6 for `X ↦ ∑ z_i X_i`: multiplication by `z_l ≠ 0` maps the invariant subspace `W` onto itself. -/
private theorem avoids_msisComb {n : ℕ} (hn : 2 ^ a ∣ n) {W : Submodule ℝ (Vec (Fin n))}
    (inv : IsInv (xMatrix (2 ^ a) n) W) {z : Fin m → Fin (2 ^ a) → ℤ} (hz : z ≠ 0) :
    Scheme.Avoids (∑ i, lin (matR (actMat n (z i))) ∘ₗ PiLp.projₗ 2 _ i) W := by
  refine fun _ _ _ lattice gauss spans margin _ => gauss.avoid_map lattice spans margin 0 fun w hw => ?_
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hz
  have unit : IsUnit (matR (actMat n (z l))).det := isUnit_matR_actMat hn hl
  let f : W →ₗ[ℝ] W := (lin (matR (actMat n (z l)))).restrict fun x hx => (inv.actMat_mem hn _ hx).1
  have injective : Function.Injective f := fun _ _ e => Subtype.ext (lin_injective unit (congrArg Subtype.val e))
  obtain ⟨⟨w', hw'⟩, image⟩ := LinearMap.injective_iff_surjective.1 injective ⟨w, hw⟩
  refine ⟨WithLp.toLp 2 (Pi.single l w'), fun i => by by_cases e : i = l <;> simp [e, hw'], ?_⟩
  rw [LinearMap.sum_apply, Finset.sum_eq_single l (fun i _ e => by simp [e]) (by simp)]
  simpa [f] using congrArg Subtype.val image

namespace MsisNumbers

variable [NeZero q] (h : MsisNumbers a d m p q β δ ε b P η) (pair : TrialPair b B s)
  (hm : IsMod (xMatrix (2 ^ a) _) (latL B)) {g : Frame (2 ^ a) p B} (hg : g.Good)

private theorem exists_sol {y z}
    (hz : (msisScheme (2 ^ a) (2 ^ a * d) m q).Occurs B (combRun B (msisStep β 𝒪 g)) y (some z)) :
    ∃ w, (ModuleSIS (2 ^ a) d m q β).IsSolution (msisInst (g.iota q) (formInput B y w)) z := by
  obtain ⟨w, hw⟩ := exists_of_mem_combRun hz.mem
  obtain ⟨o, -, e⟩ := (PMF.mem_support_map_iff ..).1 hw
  exact ⟨w, by simpa using (Option.filter_eq_some_iff.1 e).2⟩

include h pair

/-- The instance depends on `y_i` only modulo `M`. -/
private theorem hides : (msisScheme (2 ^ a) (2 ^ a * d) m q).Hides B (combRun B (msisStep β 𝒪 g))
    (combKernel B (msisStep β 𝒪 g)) (·.2) fun _ i => EuclideanSpace.single i 1 := by
  have hides := hides_of_inv (h.numbers pair) (K := msisStep β 𝒪 g) (res := id)
    (fun _ _ _ _ => periods_single) fun _ _ _ _ _ _ _ _ hx tr => by rw [tr.eq_of_mem_lat_single hx]
  simp only [PMF.map_id] at hides
  exact hides

include hm

private theorem isInv_smoothSpan : IsInv (xMatrix (2 ^ a) _) (smoothSpan ε B s P) :=
  (hm.smoothTerm (isRoot_xMatrix (by positivity) (dvd_mul_right ..)) (h.numbers pair).isLat h.eps_pos
    (h.params.eps_small.trans_lt (by norm_num))
    (div_pos (h.numbers pair).s_pos (one_pos.trans_le h.params.one_le_P))).isInv

include hg

theorem sound : (msisScheme (2 ^ a) (2 ^ a * d) m q).Sound B (combRun B (msisStep β 𝒪 g)) (2 ^ a : ℕ) β where
  one_le := mod_cast Nat.one_le_two_pow
  le := mod_cast Nat.le_of_dvd (two_pos.trans_le h.two_le) (dvd_mul_right ..)
  answer hz := (exists_sol hz).elim fun _ => h.answer pair.indep hm hg hz.sample
  nsq_le hz := (exists_sol hz).elim fun _ sol => by
    exact_mod_cast (sqrt_le_left (zero_le_one.trans h.one_le_beta)).1 sol.2.2
  trace_sig hz := (exists_sol hz).elim fun _ sol => trace_msisSig pair.indep hm sol.1

/-- P02, the display in the proof of Proposition 10.10, with `C = 10`: Lemma 5.5 for the matrices with the columns
`z̄_i w / ‖z‖` and `z̄_i v / ‖z‖` gives `|wᵀ E[χ (2π û ûᵀ - Σ_z / ‖z‖²)] v| ≤ 2π N ε̄ E[1 + ‖X‖_F] ≤ C n² m ε'` at the
width `μ s`. -/
theorem abs_integral_form_le {μ : ℝ} (hμ : 1 ≤ μ) {w v : Vec (Fin (2 ^ a * d))} (hw : w ∈ smoothSpan ε B s P)
    (unit_w : ‖w‖ = 1) (unit_v : ‖v‖ = 1) :
    let S := msisScheme (2 ^ a) (2 ^ a * d) m q
    let law := S.law B (combRun B (msisStep β 𝒪 g)) (μ * s)
    let bound := 2 * π * (2 ^ a : ℕ) * epsBar (2 ^ a * d) m ε ^ (μ ^ 2) * ∫ x, 1 + ‖S.pt (μ * s) x.y‖ ∂law
    |∫ x, S.form (μ * s) w v x ∂law| ≤ bound ∧ bound ≤ 10 * (2 ^ a * d : ℕ) ^ 2 * m * epsBar (2 ^ a * d) m ε := by
  intro S law bound
  set W := smoothSpan ε B s P
  have hn : S.Numbers B β ε δ b P η 1 s := h.numbers pair
  have sound : S.Sound B (combRun B (msisStep β 𝒪 g)) (2 ^ a : ℕ) β := h.sound pair hm hg
  have dvd : 2 ^ a ∣ 2 ^ a * d := dvd_mul_right ..
  have columns_mem (z) : conjCols z w ∈ subTensor W (Fin m) :=
    mem_subTensor.2 fun i => smul_mem _ _ ((isInv_smoothSpan h pair hm).actMat_mem dvd _ hw).2
  have norms_mem {z : Fin m → Fin (2 ^ a) → ℤ} (hz : z ≠ 0) :
      ‖conjCols z w‖ * ‖conjCols z v‖ ∈ Set.Ioc (0 : ℝ) (2 ^ a : ℕ) := by
    refine ⟨mul_pos (norm_conjCols_pos dvd hz unit_w) (norm_conjCols_pos dvd hz unit_v), ?_⟩
    grw [norm_conjCols_le dvd, norm_conjCols_le dvd, unit_w, unit_v, mul_one, mul_self_sqrt (Nat.cast_nonneg _)]
  have cross_le (f X : Pts (2 ^ a * d) m) : |⟪f, (subTensor W (Fin m))ᗮ.starProjection X⟫_ℝ| ≤ ‖f‖ * ‖X‖ := by
    grw [abs_real_inner_le_norm, norm_starProjection_apply_le]
  constructor
  · exact (hn.abs_integral_form_le sound (hides h pair) hμ (conjCols · w) (conjCols · v) norm_nonneg (fun _ => le_rfl)
      (fun _ z hz => ⟨columns_mem z, norms_mem (exists_sol hz).choose_spec.1, cross_le _⟩)
      fun y z _ => ⟨inner_uhat .., inner_uhat .., inner_conjCols dvd ..⟩).trans_eq (by ring)
  have two_le : (2 : ℝ) ≤ (2 ^ a * d * m : ℕ) := mod_cast hn.two_le_mul
  have moment : ∫ x, ‖S.pt (μ * s) x.y‖ ^ 2 ∂law ≤ (2 ^ a * d * m : ℕ) ^ 2 :=
    (hn.gaussSample_y (hn.mul_s_pos hμ)).integral_norm_sq_le.trans (by logs)
  unfold bound
  grw [hn.integral_one_add_le (hn.mul_s_pos hμ) (fun X => (abs_norm X).le) (by linarith) moment, hn.epsBar_rpow_le hμ]
  · logs [sound.le, hn.epsBar_nonneg]
  · positivity [hn.epsBar_nonneg]

/-- For `v ⊥ V` the left side of the display is `0`, as `V` is invariant. -/
theorem form_eq_zero {σ : ℝ} {w v : Vec (Fin (2 ^ a * d))} (hw : w ∈ spanL B) (hv : v ∈ (spanL B)ᗮ) {x}
    (hx : (msisScheme (2 ^ a) (2 ^ a * d) m q).Occurs B (combRun B (msisStep β 𝒪 g)) x.y x.o) :
    (msisScheme (2 ^ a) (2 ^ a * d) m q).form σ w v x = 0 := by
  have dvd : 2 ^ a ∣ 2 ^ a * d := dvd_mul_right ..
  have inv : IsInv (xMatrix (2 ^ a) _) (spanL B) := sp_latL B ▸ hm.isInv
  unfold Scheme.form
  rcases e : x.o with _ | z
  · rfl
  have image_mem : lin (matR ((msisScheme (2 ^ a) (2 ^ a * d) m q).sig z)) w ∈ spanL B := by
    rw [matR_sig dvd, lin, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    refine smul_mem _ _ (sum_mem fun l _ => ?_)
    simpa only [← lin_mul] using (inv.actMat_mem dvd (z l) (inv.actMat_mem dvd (z l) hw).2).1
  rw [Option.elim_some, inner_conjCols dvd, real_inner_comm (conjCols z v), ← inner_conjCols (q := q) dvd,
    inner_left_of_mem_orthogonal image_mem hv,
    inner_left_of_mem_orthogonal ((h.sound pair hm hg).answer (e ▸ hx)).uhat_mem hv, mul_zero, mul_zero, sub_zero]

/-- (Orthogonality) for `𝔟 = 0`. -/
private theorem blind : Blind (smoothSpan ε B s P)
    (1.6 / (2 ^ a * d : ℕ) * (10 * (2 ^ a * d : ℕ) ^ 2 * m * epsBar (2 ^ a * d) m ε))
    ((msisScheme (2 ^ a) (2 ^ a * d) m q).mean B (combRun B (msisStep β 𝒪 g)) 0 s false) := by
  have hn := h.numbers (q := q) pair
  have mean {w} (hw : w ∈ smoothSpan ε B s P) :=
    hn.inner_mean_false (h.sound (𝒪 := 𝒪) pair hm hg) hn.s_pos (smoothSpan_le hw)
  refine .of_orthogonal (V := spanL B) (by positivity [hn.epsBar_nonneg]) (fun w hw unit_w v _ unit_v => ?_)
    fun w hw v hv => ?_
  · obtain ⟨stein, bound⟩ := h.abs_integral_form_le (𝒪 := 𝒪) pair hm hg le_rfl hw unit_w unit_v
    have display := stein.trans bound
    rw [one_mul] at display
    grw [mean hw, abs_mul, abs_of_nonneg (by positivity), display]
  · rw [mean hw, integral_eq_zero_of_ae, mul_zero]
    exact (hn.ae_law hn.s_pos).mono fun x hx => h.form_eq_zero pair hm hg (smoothSpan_le hw) hv hx.1

/-- (Orthogonality) before step 5, as the constant in the bound for `ε` is large enough. -/
private theorem blind_integral {Υ : ℝ} (hΥ : 0 ≤ Υ) : Blind (smoothSpan ε B s P) (1e-4 * δ / (2 ^ a * d : ℕ) ^ 2)
    (∫ c, (msisScheme (2 ^ a) (2 ^ a * d) m q).mean B (combRun B (msisStep β 𝒪 g)) Υ (width s Υ c) c.1 ∂coin) := by
  have hn := h.numbers (q := q) pair
  have eps_le : epsBar (2 ^ a * d) m ε ≤ 2 * (2 ^ a * d : ℕ) * m * (δ / (2 ^ 20 * ((2 ^ a * d : ℕ) * m) ^ 4)) := by
    grw [epsBar, hn.one_add_pow_le le_rfl, h.eps_le_div]
  refine (hn.blind_integral_mean (h.sound pair hm hg) (hides h pair) hΥ (blind h pair hm hg)).mono ?_
  grw [eps_le]
  logs [h.two_le, h.one_le, h.delta_pos]

/-- Proposition 10.10, conditionally on `g`. -/
theorem trialWith (h𝒪 : δ ≤ 𝒪.success (ModuleSIS (2 ^ a) d m q β) (uniformLaw _))
    (hT : NearCutoff C (2 ^ a * d) m δ (ups η 1 B s) T) :
    TrialWith 200 (0.494 * δ) ε b P (0.4 * δ) ((2 ^ a : ℕ) * trialBound C (2 ^ a * d) m δ (ups η 1 B s)) B s
      ((msisScheme (2 ^ a) (2 ^ a * d) m q).trial B (combRun B (msisStep β 𝒪 g)) b s (ups η 1 B s) T) := by
  have hn := h.numbers pair
  refine hn.trialWith (h.sound pair hm hg) hT (le_succ_of_complete hn (h𝒪.trans_eq ?_))
    (blind_integral h pair hm hg hn.ups_nonneg) fun W => hn.hit_le_of_avoids (hides h pair) fun y z hz =>
      ⟨_, avoids_msisComb (dvd_mul_right ..) (isInv_smoothSpan h pair hm) (exists_sol hz).choose_spec.1,
        fun y' => by simp [vecR_msisComb]⟩
  rw [RandomFunction.success, ← PMF.map_uniform_of_bijective (h.msisInst_bijective pair.indep hm hg),
    PMF.bind_map, PMF.pr_bind, PMF.pr_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp, msisStep, PMF.pr_map]
  congr 1
  ext (_ | z) <;> simp

end MsisNumbers

theorem good_of_mem_frameLaw [NeZero p] {n R : ℕ} {B : List (QVec n)} {g : Frame N p B}
    (hg : some g ∈ (frameLaw N p B R).support) : g.Good := by
  obtain ⟨g', -, e⟩ := (PMF.mem_support_map_iff ..).1 (PMF.mem_support_tries hg)
  split_ifs at e with hg'
  exact Option.some.inj e ▸ hg'

/-- PAPER. P02 Proposition 10.10 for the changed bound `T` in the proof of Proposition A.4. -/
theorem MsisNumbers.isStrong [NeZero q] [NeZero p] (h : MsisNumbers a d m p q β δ ε b P η)
    (h𝒪 : δ ≤ 𝒪.success (ModuleSIS (2 ^ a) d m q β) (uniformLaw _)) (pair : TrialPair b B s)
    (hm : IsMod (xMatrix (2 ^ a) _) (latL B)) {C' : ℕ} (hC' : cM ≤ C')
    (hT : NearCutoff C (2 ^ a * d) m δ (ups η 1 B s) T) :
    IsStrong ε b P (0.4 * δ) ((2 ^ a : ℕ) * trialBound C (2 ^ a * d) m δ (ups η 1 B s)) B s
      (mtrialWith p (frameTries C' (2 ^ a * d) m δ) β 𝒪 b η B s T) := by
  classical
  have prime : Fact p.Prime := ⟨h.prime⟩
  have delta_pos : 0 < δ := h.delta_pos
  have one_fails : ((uniformLaw (Frame (2 ^ a) p B)).map fun g => if g.Good then some g else none).prob {none} ≤
      3 / 4 := by
    rw [PMF.pr_map, show _ ⁻¹' _ = {g : Frame (2 ^ a) p B | g.Good}ᶜ from Set.ext fun g => by simp, PMF.pr_compl]
    linarith [Frame.lt_pr_good (p := p) (Nat.dvd_mul_right _ d) pair.indep hm]
  have tries_ge : 24 ≤ frameTries C' (2 ^ a * d) m δ :=
    hC'.trans (Nat.le_mul_of_pos_right _ (Nat.add_pos_left (two_pos.trans_le h.two_le) _))
  have all_fail : (frameLaw (2 ^ a) p B (frameTries C' (2 ^ a * d) m δ)).prob {none} ≤ 1 - 0.99 :=
    calc _ = _ ^ _ := by rw [PMF.pr_singleton, frameLaw, PMF.real_tries_none, ← PMF.pr_singleton]
      _ ≤ (3 / 4) ^ frameTries C' (2 ^ a * d) m δ := pow_le_pow_left₀ (PMF.pr_nonneg ..) one_fails _
      _ ≤ (3 / 4) ^ 24 := pow_le_pow_of_le_one (by norm_num) (by norm_num) tries_ge
      _ ≤ _ := by norm_num
  have ups_nonneg : 0 ≤ ups η 1 B s := (h.numbers pair).ups_nonneg
  have bound_nonneg : 0 ≤ trialBound C (2 ^ a * d) m δ (ups η 1 B s) := by
    linarith [h.params.le_trialBound ups_nonneg hT.le_C]
  have prob (g : Frame (2 ^ a) p B) := (h.numbers pair).isProbabilityMeasure_trial (run := combRun B (msisStep β 𝒪 g))
    (Υ := ups η 1 B s) hT.meas
  have mix := TrialWith.mix _ (fun g hg => h.trialWith pair hm (good_of_mem_frameLaw hg) h𝒪 hT) (by positivity)
    (by norm_num) (by positivity) (by positivity) all_fail
  have strong_le : 1.1 * (0.4 * δ) ≤ 0.99 * (0.494 * δ) := by linarith
  exact { mix with dich := fun S hS => strong_le.trans (mix.dich S hS) }

/-- PAPER. P02 Proposition 10.10, for `N = 2^a`, every `C ≥ cT` in the definition of `T` and every `C' ≥ cM` in the
number of draws. -/
theorem MsisNumbers.isStrong_cutoff [NeZero q] [NeZero p] (h : MsisNumbers a d m p q β δ ε b P η)
    (h𝒪 : δ ≤ 𝒪.success (ModuleSIS (2 ^ a) d m q β) (uniformLaw _)) (hq : Drawable (2 ^ a * d) b q)
    (pair : TrialPair b B s) (hm : IsMod (xMatrix (2 ^ a) _) (latL B)) {C' : ℕ} (hC' : cM ≤ C') (hC : cT ≤ C) :
    (msisScheme (2 ^ a) (2 ^ a * d) m q).CanDraw B s ∧
    TrialParams (2 ^ a * d) ε b P (0.4 * δ) ((2 ^ a : ℕ) * trialBound C (2 ^ a * d) m δ (ups η 1 B s)) ∧
    IsStrong ε b P (0.4 * δ) ((2 ^ a : ℕ) * trialBound C (2 ^ a * d) m δ (ups η 1 B s)) B s (mtrialWith p
      (frameTries C' (2 ^ a * d) m δ) β 𝒪 b η B s fun _ => cutoff C (2 ^ a * d) m δ (ups η 1 B s)) :=
  have hn := h.numbers (q := q) pair
  ⟨hn.klein fun _ => by simpa [msisScheme] using hq, h.params.trialParams
    (one_le_mul_of_one_le_of_one_le (mod_cast Nat.one_le_two_pow) (h.params.one_le_trialBound hn.ups_nonneg hC)),
    h.isStrong h𝒪 pair hm hC' (h.params.nearCutoff hn.ups_nonneg hC)⟩

end QL.P02
