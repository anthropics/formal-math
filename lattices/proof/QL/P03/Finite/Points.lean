/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Finite.Versions
import QL.Gauss.Int.Floor
import QL.P03.Quotient.Frame
import QL.P03.ExtrapolateWeights
import QL.Num.Logs.Basic
import QL.P03.Extrapolate.Extra
import QL.Prob.Measure.Interval
import QL.Gauss.Int.Circle
public import QL.LinAlg.Euclid.Norm

/-! # Paper 3, proof of Lemma A.2 -/

public section

namespace QL.P03

open P02 Matrix MeasureTheory ProbabilityTheory Real Set

/-! ## The step «The random variables»; Gaussian noise in Sections 11.3 and 11.4 -/

section
variable {c n p J hψ : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 : ℚ} {ψ : Rep ℚ n}

/-! ### Consequences of (Bounded size) -/

/-- `h_ψ` is at least the size of `U`, hence at least `n²`. -/
theorem Bounded.sq_le (hb : Bounded B τ2 ψ hψ) : n ^ 2 ≤ hψ := by
  have := card_mul_card_le ψ.U
  rw [Enumeration.card_fin] at this
  exact (sq n).trans_le (this.trans hb.sizeU)

private theorem norm_mulVec_le {k m : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.PosDef) {R : Matrix (Fin m) (Fin k) ℝ}
    {s : ℝ} (h : ∀ y, s ^ 2 * quad (Rᵀ * R) y ≤ quad G y) {x : Fin m → ℝ} {δ : ℝ} (hx : ∀ i, |x i| ≤ δ) :
    ‖Sp.of G (s • Rᵀ *ᵥ x)‖ ≤ m * δ := by
  have quad_eq (y) : quad (Rᵀ * R) y = ∑ j, (R j ⬝ᵥ y) ^ 2 := by
    rw [quad_apply, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  have column (l) : ‖Sp.of G (s • R l)‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Sp.normSq_eq hG]
    refine quad_inv_le_of_forall hG one_pos.le fun y => ?_
    grw [one_mul, ← h y, Sp.co_of, smul_dotProduct, smul_eq_mul, mul_pow, quad_eq,
      ← Finset.single_le_sum (f := fun j => (R j ⬝ᵥ y) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)]
  have sum : s • Rᵀ *ᵥ x = ∑ l, x l • s • R l := by
    ext j
    simp [mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [sum, map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => δ) fun l _ => ?_).trans_eq (by simp)
  grw [map_smul, norm_smul, column, mul_one, norm_eq_abs, hx]

/-- `τ² (Dᵀ D + Wᵀ W) = Γ` -/
private theorem quad_G (hd : Data B τ2) (y) :
    quad (ψ.G B τ2) y = √(τ2 : ℝ) ^ 2 * quad (((ψ.D B).map re)ᵀ * (ψ.D B).map re) y +
    √(τ2 : ℝ) ^ 2 * quad ((ψ.Wm.map re)ᵀ * ψ.Wm.map re) y := by
  have gram : ψ.G B τ2 = (τ2 : ℝ) • (((ψ.D B).map re)ᵀ * (ψ.D B).map re + (ψ.Wm.map re)ᵀ * ψ.Wm.map re) := by
    ext i j
    simp [Rep.G, Rep.gram, mul_apply, mul_add]
  rw [sq_sqrt (mod_cast hd.pos.le), gram, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]

private theorem quad_nonneg {k m : ℕ} (R : Matrix (Fin m) (Fin k) ℝ) (s : ℝ) (y) : 0 ≤ s ^ 2 * quad (Rᵀ * R) y :=
  mul_nonneg (sq_nonneg s) (Matrix.PosSemidef.quad_nonneg (posSemidef_conjTranspose_mul_self R) y)

/-- The columns of `τ Dᵀ` have norm at most `1` in `V_ψ`. -/
private theorem Rep.norm_D_mulVec_le (hd : Data B τ2) (h : ψ.Valid) {x : Fin n → ℝ} {δ : ℝ} (hx : ∀ i, |x i| ≤ δ) :
    ‖Sp.of (ψ.G B τ2) (√(τ2 : ℝ) • ((ψ.D B).map re)ᵀ *ᵥ x)‖ ≤ n * δ :=
  norm_mulVec_le (posDef_G hd h) (fun y => quad_G hd y ▸ le_add_of_nonneg_right (quad_nonneg ..)) hx

/-- The columns of `τ Wᵀ` have norm at most `1` in `V_ψ`. -/
private theorem Rep.norm_W_mulVec_le (hd : Data B τ2) (h : ψ.Valid) {x : Fin ψ.W.length → ℝ} {δ : ℝ}
    (hx : ∀ i, |x i| ≤ δ) : ‖Sp.of (ψ.G B τ2) (√(τ2 : ℝ) • (ψ.Wm.map re)ᵀ *ᵥ x)‖ ≤ ψ.W.length * δ :=
  norm_mulVec_le (posDef_G hd h) (fun y => quad_G hd y ▸ le_add_of_nonneg_left (quad_nonneg ..)) hx

theorem Bounded.add_le (hb : Bounded B τ2 ψ hψ) : n + bigN n ≤ 4 * hψ := by logs [bigN, hb.sq_le]

/-- The number of terms in a coordinate of the query point: `2 (n + N) + 2 ≤ 10 h_ψ`. -/
private theorem Bounded.terms_le (hb : Bounded B τ2 ψ hψ) : 2 * (n + bigN n) + 2 ≤ 10 * hψ := by
  have pos : 0 < hψ := (ψ.pos.trans_le ψ.le).trans_le hb.dim_le
  have := hb.add_le
  omega

theorem sqrt_two_pow_mem (h : ℕ) : 1 ≤ √((2 : ℝ) ^ h) ∧ √((2 : ℝ) ^ h) ≤ 2 ^ h := by logs

/-! ### Gaussian, Rayleigh and uniform variables -/

/-- A standard normal variable is approximated by `√(2π)` times an output of the algorithm of Lemma 1.8 (b). -/
private theorem near_normal (hc : 8 ≤ c) :
    (CoinMap.gauss c).Near (fun q g => |q - g / √(2 * π)| ≤ 2⁻¹ ^ c) (gaussianReal 0 1) (2⁻¹ ^ c) := by
  have law : (gaussianMeasure ℝ 1).map (√(2 * π) * ·) = gaussianReal 0 1 := by
    rw [gaussianMeasure_real, realGaussian_map_const_mul, mul_one, realGaussian_sqrt_two_pi]
  refine (CoinMap.near_gauss hc).map_right ⟨by fun_prop, law⟩ fun q x h => ?_
  rwa [mul_div_cancel_left₀ _ (by positivity), abs_sub_comm]

/-- A standard normal variable exceeds `h` in absolute value with probability at most `2 exp(-h²/2) ≤ 2^(-h-1)`. -/
private theorem gaussianReal_abs_gt {h : ℕ} (hh : 7 ≤ h) :
    (gaussianReal 0 1).real {x | (h : ℝ) < |x|} ≤ 2⁻¹ ^ (h + 1) := by
  have root_pos : 0 < √(2 * π) := by positivity
  have tail := realGaussian_abs_tail root_pos (t := h / √(2 * π)) (by positivity)
  rw [div_mul_cancel₀ _ root_pos.ne', realGaussian_sqrt_two_pi, div_pow, sq_sqrt (by positivity)] at tail
  refine le_trans (measureReal_mono (ofPred_subset_ofPred.2 fun x => le_of_lt)) (tail.trans ?_)
  calc _ = 2 * exp (-(h ^ 2 / 2)) := by logs
    _ ≤ 2⁻¹ ^ (h + 1) := by logs [(7 * h : ℝ) ≤ h ^ 2]

/-- With `h' + 2` in place of `p`, and the tail of the standard normal distribution. -/
private theorem near_normal_le (hc : 7 ≤ c) : (CoinMap.gauss (c + 2)).Near
    (fun q g => |q - g / √(2 * π)| ≤ 2⁻¹ ^ (c + 2) ∧ |g| ≤ c) (gaussianReal 0 1) (2⁻¹ ^ c) := by
  refine ((near_normal (by omega)).and_notMem (gaussianReal_abs_gt hc)).mono (fun _ _ h => ⟨h.1, not_lt.1 h.2⟩) ?_
  logs

private theorem norm_two_le {v : Vec (Fin 2)} {δ : ℝ} (h : ∀ i, |v i| ≤ δ) : ‖v‖ ≤ 2 * δ := by
  have nonneg := (abs_nonneg _).trans (h 0)
  refine (PiLp.norm_le_sqrt_card_mul (x := v) nonneg h).trans (mul_le_mul_of_nonneg_right ?_ nonneg)
  simp

/-- A Rayleigh variable is the norm of a pair of standard normal variables, divided by `√(2π)`. -/
private theorem near_rayleigh (hc : 7 ≤ c) :
    (rayleighSq (c + 2)).Near (fun q ϱ => |√q - ϱ| ≤ 2⁻¹ ^ c ∧ |ϱ| ≤ c) rayleigh (2 * 2⁻¹ ^ c) := by
  have law : (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map
      (fun g => ‖(1 / √(2 * π)) • (WithLp.toLp 2 g : Vec (Fin 2))‖) = rayleigh := by
    rw [← map_norm_gaussMeasure, gaussianMeasure, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  refine ((near_normal_le hc).pi 2).map ⟨by fun_prop, law⟩ fun x g h => ⟨?_, ?_⟩
  · have norm : √((x 0 ^ 2 + x 1 ^ 2 : ℚ) : ℝ) = ‖(WithLp.toLp 2 fun i => (x i : ℝ) : Vec (Fin 2))‖ := by
      simp [EuclideanSpace.norm_eq, -Rat.norm_cast_real]
    rw [norm]
    refine (abs_norm_sub_norm_le _ _).trans ((norm_two_le (δ := 2⁻¹ ^ (c + 2)) fun i => ?_).trans ?_)
    · simpa [div_eq_inv_mul] using (h i).1
    · logs
  · rw [abs_norm]
    refine (norm_two_le (δ := c / 2) fun i => ?_).trans_eq (by ring)
    rw [PiLp.smul_apply, smul_eq_mul]
    logs [(h i).2]

private theorem near_uniform (c : ℕ) :
    (CoinMap.unif c).Near (fun q (u : ℝ) => |q - u| ≤ 2⁻¹ ^ c ∧ |(q : ℝ)| ≤ 1) (volume.restrict (Ico 0 1)) 0 := by
  refine (CoinMap.near_unif c).mono (fun q u ⟨hu, e⟩ => ?_) le_rfl
  have lo : 0 ≤ (q : ℝ) ∧ q ≤ u := by logs [hu.1]
  have hi : u < q + 2⁻¹ ^ c := by
    rw [e, inv_pow, ← one_div, ← add_div, lt_div_iff₀' (by positivity)]
    exact Nat.lt_floor_add_one _
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith [hu.2]⟩⟩

/-! ### The index -/

/-- The partial sums. -/
private def part (J : ℕ) (j : Fin J) : ℚ := ∑ i ∈ Finset.Iic j, indexProb J i

private theorem prob_nonneg (i : Fin J) : 0 ≤ indexProb J i := div_nonneg (abs_nonneg _) (by positivity [cJ_pos i.pos])

private theorem part_mono : Monotone (part J) := fun _ _ le =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.2 le) fun i _ _ => prob_nonneg i

private theorem sum_prob (hJ : 1 ≤ J) : ∑ i, indexProb J i = 1 := by
  simp only [indexProb, ← div_div, ← Finset.sum_div]
  exact div_self (cJ_pos hJ).ne'

/-- The index that is determined by a real number. -/
private noncomputable def indexR (hJ : 1 ≤ J) (u : ℝ) : Fin J :=
  ((List.finRange J).find? fun j => u < part J j).getD ⟨0, hJ⟩

private theorem find?_eq (hJ : 1 ≤ J) {u : ℝ} (hu : u < 1) :
    ((List.finRange J).find? fun j => u < part J j) = some (indexR hJ u) := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  have last : part (J + 1) (.last J) = 1 := by rw [part, ← Fin.top_eq_last, Finset.Iic_top, sum_prob hJ]
  have found : ((List.finRange (J + 1)).find? fun j => u < part _ j).isSome :=
    List.find?_isSome.2 ⟨.last J, List.mem_finRange _, by simpa [last]⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 found
  rw [indexR, hj, Option.getD_some]

private theorem indexR_le_iff (hJ : 1 ≤ J) {u : ℝ} (hu : u < 1) {j : Fin J} : indexR hJ u ≤ j ↔ u < part J j := by
  obtain ⟨below, i, hi, same, first⟩ := List.find?_eq_some_iff_getElem.1 (find?_eq hJ hu)
  refine ⟨fun le => (of_decide_eq_true below).trans_le (mod_cast part_mono le), fun lt => not_lt.1 fun gt => ?_⟩
  have before : (j : ℕ) < i := by simpa [← same, Fin.lt_def] using gt
  exact lt.not_ge (by simpa using first j before)

private theorem measurable_indexR (hJ : 1 ≤ J) : Measurable (indexR hJ) :=
  (measurable_of_countable fun q : Fin J → Bool => ((List.finRange J).find? q).getD ⟨0, hJ⟩).comp
    (f := fun (u : ℝ) j => decide (u < part J j)) (.of_eval fun j => measurable_to_bool (by
      simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using! measurableSet_Iio))

private theorem map_indexR (hJ : 1 ≤ J) : (volume.restrict (Ico 0 1)).map (indexR hJ) = indexLaw J := by
  refine Measure.ext_of_Iic _ _ fun j => ?_
  have le_one : (part J j : ℝ) ≤ 1 := mod_cast (Finset.sum_le_univ_sum_of_nonneg prob_nonneg).trans_eq (sum_prob hJ)
  have preimage : indexR hJ ⁻¹' Iic j ∩ Ico 0 1 = Ico 0 (part J j : ℝ) := by
    ext u
    exact ⟨fun ⟨le, hu⟩ => ⟨hu.1, (indexR_le_iff hJ hu.2).1 le⟩,
      fun hu => ⟨(indexR_le_iff hJ (hu.2.trans_le le_one)).2 hu.2, hu.1, hu.2.trans_le le_one⟩⟩
  rw [Measure.map_apply (measurable_indexR hJ) .of_discrete, Measure.restrict_apply' measurableSet_Ico, preimage,
    volume_Ico, sub_zero, part, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mod_cast prob_nonneg i,
    ← Finset.coe_Iic, ← sum_measure_singleton]
  simp [indexProb, indexLaw_singleton]

/-- The index is correct unless a partial sum lies in the interval `[y', y' + 2^(-c))`. -/
private theorem near_index (hJ : 1 ≤ J) (c : ℕ) :
    ((CoinMap.unif c).map (indexOf J)).Near (fun i j => i = some j) (indexLaw J) (J * 2⁻¹ ^ c) := by
  have pos : (0 : ℝ) < 2 ^ c := by positivity
  let cell (x : ℝ) := Ico (⌊2 ^ c * x⌋₊ / 2 ^ c : ℝ) ((⌊2 ^ c * x⌋₊ + 1) / 2 ^ c)
  have bad : (volume.restrict (Ico 0 1)).real (⋃ j, cell (part J j)) ≤ J * 2⁻¹ ^ c := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_card_nsmul _ _ (2⁻¹ ^ c) fun j _ => ?_).trans_eq (by simp))
    refine (ENNReal.toReal_mono (by simp [cell]) (Measure.restrict_le_self _)).trans_eq ?_
    rw [volume_Ico, ← sub_div, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity), one_div, inv_pow]
  rw [← zero_add (J * _ : ℝ)]
  refine ((CoinMap.near_unif c).and_notMem bad).map ⟨measurable_indexR hJ, map_indexR hJ⟩ ?_
  rintro y u ⟨⟨hu, e⟩, far⟩
  have mem : u ∈ cell u := ⟨(div_le_iff₀' pos).2 (Nat.floor_le (mul_nonneg pos.le hu.1)),
    (lt_div_iff₀' pos).2 (Nat.lt_floor_add_one _)⟩
  rw [← find?_eq hJ hu.2, indexOf]
  congr 1
  ext j
  refine decide_eq_decide.2 (Rat.cast_lt (K := ℝ).symm.trans ?_)
  rw [e]
  refine ⟨fun lt => by_contra fun ge => far (mem_iUnion.2 ⟨j, ?_⟩), mem.1.trans_lt⟩
  have lo := (div_lt_iff₀' pos).1 lt
  have hi := (lt_div_iff₀' pos).1 ((not_lt.1 ge).trans_lt mem.2)
  have same : ⌊2 ^ c * (part J j : ℝ)⌋₊ = ⌊2 ^ c * u⌋₊ :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans lo.le)).2 ⟨lo.le, hi⟩
  simpa only [cell, same] using mem

/-! ### Gaussian vectors in `V_ψ` -/

variable (B τ2 ψ) in
/-- The vectors `(τ²/2π)^(1/2) Dᵀ g'` and `(τ²/2π)^(1/2) Wᵀ g''` of `V_ψ`. -/
@[expose] noncomputable def Rep.spreadR (g : (Fin n → ℝ) × (Fin ψ.W.length → ℝ)) : ψ.V B τ2 × ψ.V B τ2 :=
  (Sp.of _ (√(τ2 / (2 * π)) • ((ψ.D B).map re)ᵀ *ᵥ g.1), Sp.of _ (√(τ2 / (2 * π)) • (ψ.Wm.map re)ᵀ *ᵥ g.2))

variable (ψ) in
/-- The law of two standard normal vectors `g'`, `g''`. -/
noncomputable abbrev Rep.normals : Measure ((Fin n → ℝ) × (Fin ψ.W.length → ℝ)) :=
  (Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)

variable (B τ2 ψ) in
/-- The law of `√c₁` times the first plus `√c₂` times the second vector. -/
@[expose] noncomputable def Rep.noiseLaw (c₁ c₂ : ℝ) : Measure (ψ.V B τ2) :=
  ψ.normals.map fun g => √c₁ • (ψ.spreadR B τ2 g).1 + √c₂ • (ψ.spreadR B τ2 g).2

theorem Rep.measurePreserving_noise (c₁ c₂ : ℝ) : MeasurePreserving
    (fun g => √c₁ • (ψ.spreadR B τ2 g).1 + √c₂ • (ψ.spreadR B τ2 g).2) ψ.normals (ψ.noiseLaw B τ2 c₁ c₂) := by
  exact ⟨Continuous.measurable (by unfold spreadR; fun_prop), rfl⟩

instance {c₁ c₂ : ℝ} : IsProbabilityMeasure (ψ.noiseLaw B τ2 c₁ c₂) := by
  unfold Rep.noiseLaw
  infer_instance

/-- By (Covariance). -/
theorem Rep.noiseLaw_self (hd : Data B τ2) (h : ψ.Valid) {t : ℝ} (ht : 0 < t) :
    ψ.noiseLaw B τ2 t t = gaussianMeasure _ √t := by
  rw [← covariance hd h ht]
  simp only [noiseLaw, spreadR, ← map_smul, ← map_add, smul_smul, smul_add, ← sqrt_mul ht.le, mul_div_assoc, re_rat]

/-- Each entry of `g'` and `g''` is approximated and has the property `P`, except with probability `ε`. -/
private theorem Rep.near_spread (hd : Data B τ2) (h : ψ.Valid) {P : ℝ → Prop} {ε : ℝ}
    (normal : (CoinMap.gauss c).Near (fun q g => |q - g / √(2 * π)| ≤ 2⁻¹ ^ c ∧ P g) (gaussianReal 0 1) ε) :
    (ψ.spread B c).Near (fun x g => (‖√(τ2 : ℝ) • ψ.pt B τ2 x.1 - (ψ.spreadR B τ2 g).1‖ ≤ n * 2⁻¹ ^ c ∧
      ‖√(τ2 : ℝ) • ψ.pt B τ2 x.2 - (ψ.spreadR B τ2 g).2‖ ≤ ψ.W.length * 2⁻¹ ^ c) ∧ (∀ j, P (g.1 j)) ∧ ∀ j, P (g.2 j))
    ψ.normals (n * ε + ψ.W.length * ε) := by
  have sub {m} (R : Matrix (Fin m) (Fin ψ.k) ℚ) (x : Fin m → ℚ) (g : Fin m → ℝ) :
      √(τ2 : ℝ) • ψ.pt B τ2 (Rᵀ *ᵥ x) - Sp.of _ (√(τ2 / (2 * π)) • (R.map re)ᵀ *ᵥ g) =
        Sp.of _ (√(τ2 : ℝ) • (R.map re)ᵀ *ᵥ fun j => x j - g j / √(2 * π)) := by
    rw [Rep.pt, ← map_smul, ← map_sub, sqrt_div' _ two_pi_pos.le]
    congr 1
    ext i
    simp [mulVec, dotProduct, mul_sub, ← mul_div_assoc, ← Finset.sum_div, div_mul_eq_mul_div]
  refine ((normal.pi n).prod (normal.pi _)).map (.id _) fun x g ⟨first, second⟩ => ?_
  simp only [spreadR, id, sub]
  exact ⟨⟨norm_D_mulVec_le hd h fun j => (first j).1, norm_W_mulVec_le hd h fun j => (second j).1⟩,
    fun j => (first j).2, fun j => (second j).2⟩

/-- If the entries of `g'` and `g''` are at most `x` in absolute value. -/
private theorem Rep.norm_spreadR_le (hd : Data B τ2) (h : ψ.Valid) {g : (Fin n → ℝ) × (Fin ψ.W.length → ℝ)} {x : ℝ}
    (first : ∀ j, |g.1 j| ≤ x) (second : ∀ j, |g.2 j| ≤ x) :
    ‖(ψ.spreadR B τ2 g).1 + (ψ.spreadR B τ2 g).2‖ ≤ n * x + ψ.W.length * x := by
  have scaled {m} (R : Matrix (Fin m) (Fin ψ.k) ℝ) (g : Fin m → ℝ) :
      √(τ2 / (2 * π)) • Rᵀ *ᵥ g = √(τ2 : ℝ) • Rᵀ *ᵥ fun j => g j / √(2 * π) := by
    ext i
    simp [sqrt_div' _ two_pi_pos.le, mulVec, dotProduct, ← mul_div_assoc, ← Finset.sum_div, div_mul_eq_mul_div]
  have smaller {y : ℝ} (hy : |y| ≤ x) : |y / √(2 * π)| ≤ x := by
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) (by interval)).trans hy
  simp only [spreadR, scaled]
  exact norm_add_le_of_le (norm_D_mulVec_le hd h fun j => smaller (first j))
    (norm_W_mulVec_le hd h fun j => smaller (second j))

private theorem near_xi (hd : Data B τ2) (hb : Bounded B τ2 ψ hψ) (hc : 7 ≤ c) :
    ((ψ.spread B (c + 2)).map fun x => x.1 + x.2).Near
      (fun x ξ => ‖√(τ2 : ℝ) • ψ.pt B τ2 x - ξ‖ ≤ (n + bigN n) * 2⁻¹ ^ c ∧ ‖ξ‖ ≤ (n + bigN n) * c) (gaussianMeasure _ 1)
      ((n + bigN n) * 2⁻¹ ^ c) := by
  have entries {x : ℝ} (hx : 0 ≤ x) : n * x + ψ.W.length * x ≤ (n + bigN n) * x := by grw [← add_mul, hb.rows]
  rw [← sqrt_one, ← Rep.noiseLaw_self hd hb.valid one_pos]
  refine ((Rep.near_spread hd hb.valid (near_normal_le hc)).map (Rep.measurePreserving_noise 1 1)
    fun x g ⟨near, first, second⟩ => ?_).mono (fun _ _ => id) (entries (by positivity))
  have add : ψ.pt B τ2 (x.1 + x.2) = ψ.pt B τ2 x.1 + ψ.pt B τ2 x.2 := Sp.co.injective (by ext; simp [Rep.pt])
  rw [add, smul_add, sqrt_one, one_smul, one_smul, add_sub_add_comm]
  refine ⟨?_, (Rep.norm_spreadR_le hd hb.valid first second).trans (entries c.cast_nonneg)⟩
  grw [norm_add_le_of_le near.1 near.2, entries (by positivity), half_pow_le (c.le_add_right 2)]

theorem rootMul_spec (q r : ℚ) (c : ℕ) : |rootMul q r (c + 2) - q * √(r : ℝ)| ≤ 2⁻¹ ^ c / 4 :=
  (app_spec ..).trans_eq (by ring)

/-- The additive error is at most `2^(-h)`, except with probability `10^(-6)`. -/
theorem Bounded.near_noise (hd : Data B τ2) (hb : Bounded B τ2 ψ hψ) {c₁ c₂ : ℚ} (h₁ : c₁ ∈ Icc 0 1)
    (h₂ : c₂ ∈ Icc 0 1) (h : ℕ) : (ψ.noise B τ2 c₁ c₂ h hψ).Near (fun x u => ∀ i, |x i - Sp.co u i| ≤ 2⁻¹ ^ h)
      (ψ.noiseLaw B τ2 c₁ c₂) 1e-6 := by
  have term {c : ℚ} (hc : c ∈ Icc 0 1) (x : Fin ψ.k → ℚ) (v : ψ.V B τ2) (i) :
      |rootMul (x i) (c * τ2) (h + 2) - Sp.co (√(c : ℝ) • v) i| ≤
        2⁻¹ ^ h / 4 + 2 ^ hψ * ‖√(τ2 : ℝ) • ψ.pt B τ2 x - v‖ := by
    have scale : x i * √((c * τ2 : ℚ) : ℝ) - Sp.co (√(c : ℝ) • v) i =
        √(c : ℝ) * Sp.co (√(τ2 : ℝ) • ψ.pt B τ2 x - v) i := by
      simp [Rep.pt, sqrt_mul (Rat.cast_nonneg.2 hc.1 : (0 : ℝ) ≤ c)]
      ring
    grw [abs_sub_le, rootMul_spec, scale, abs_mul, abs_of_nonneg (sqrt_nonneg _), hb.abs_co_le hd,
      sqrt_le_one.2 (mod_cast hc.2 : (c : ℝ) ≤ 1), one_mul, (sqrt_two_pow_mem hψ).2]
  have count : (n + ψ.W.length : ℝ) ≤ 4 * 2 ^ hψ :=
    mod_cast (Nat.add_le_add_left hb.rows n).trans (hb.add_le.trans (by grw [hψ.lt_two_pow_self]))
  have small : (2 ^ hψ * (n * 2⁻¹ ^ hNoise h hψ + ψ.W.length * 2⁻¹ ^ hNoise h hψ) : ℝ) ≤ 2⁻¹ ^ h / 2 ^ 28 := by
    grw [← add_mul, count]
    logs [hNoise]
  have pos : (0 : ℝ) < 2⁻¹ ^ h := by positivity
  rw [Rep.noise_eq]
  have normal :=
    (near_normal (c := hNoise h hψ) (by unfold hNoise; omega)).mono (fun _ _ near => And.intro near trivial)
    le_rfl
  refine ((Rep.near_spread hd hb.valid normal).map (Rep.measurePreserving_noise ..)
    fun x g near i => ?_).mono (fun _ _ => id) ?_
  · grw [Rat.cast_add, map_add, Pi.add_apply, add_sub_add_comm, abs_add_le, term h₁, term h₂, near.1.1, near.1.2]
    linarith
  · exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)).trans (small.trans (by logs))

/-! ### All variables -/

namespace Est

variable (e : Est n) (c : ℕ)

/-- The index is correct, and the other random variables are at most `c` in absolute value and are approximated within
`2^(-c)`; for `ξ` this is said through the `n + N` columns of `τ (Dᵀ, Wᵀ)`, which have norm at most `1`. -/
structure Close (a : Apx e.ψ.k e.J) (d : Draw e.V e.J) : Prop where
  ϱ : |√a.ϱ - d.ϱ| ≤ 2⁻¹ ^ c
  ϱ_le : |d.ϱ| ≤ c
  y : |a.y - d.y| ≤ 2⁻¹ ^ c
  y_le : |(a.y : ℝ)| ≤ 1
  s₁ : a.s₁ = d.s₁
  ξ : ‖√(e.τ2 : ℝ) • e.ψ.pt e.B e.τ2 a.ξ - d.ξ‖ ≤ (n + bigN n) * 2⁻¹ ^ c
  ξ_le : ‖d.ξ‖ ≤ (n + bigN n) * c
  ϱ' : |√a.ϱ' - d.ϱ'| ≤ 2⁻¹ ^ c
  ϱ'_le : |d.ϱ'| ≤ c
  s₂ : a.s₂ = d.s₂
  s₃ : a.s₃ = d.s₃
  j : a.j = some d.j

variable {e} {t : e.V}

/-- `h' ≥ h + 6`, and `h'` is polynomial in `h`, `p`, `h_ψ` and `lg J`. -/
theorem fine_mem (e : Est n) : e.fine p ∈ Icc (e.h + 6) (12 * (e.h + p + e.hψ + e.J.size) + 40) := by
  unfold fine hFine
  constructor <;> omega

/-- The step «The random variables». -/
theorem Valid.near_draw (h : e.Valid p t) : (e.ψ.draw e.B e.J (e.fine p)).Near
    (fun a d => e.Close (e.fine p) a.1 d.1 ∧ ∀ i, |(a.2 i : ℝ) - d.2 i| ≤ 2⁻¹ ^ e.fine p)
    ((drawLaw e.V e.J).prod (cube _)) ((n + bigN n + 4 + e.J) * 2⁻¹ ^ e.fine p) := by
  have hc : 7 ≤ e.fine p := (Nat.add_le_add_right h.h 6).trans (fine_mem e).1
  rw [cube_eq_pi]
  have sign := ((near_rayleigh hc).prod (near_uniform (e.fine p))).prod CoinMap.near_bit
  have index := CoinMap.near_bit.prod (near_index h.J (e.fine p))
  have rest := (near_xi h.data h.bounded hc).prod (((near_rayleigh hc).prod CoinMap.near_bit).prod index)
  refine ((sign.prod rest).prod ((near_uniform _).pi _)).mono ?_ (le_of_eq (by ring))
  rintro a d ⟨⟨⟨⟨⟨ϱ, ϱ_le⟩, y, y_le⟩, s₁⟩, ⟨ξ, ξ_le⟩, ⟨⟨ϱ', ϱ'_le⟩, s₂⟩, s₃, j⟩, hz⟩
  exact ⟨{ ϱ, ϱ_le, y, y_le, s₁, ξ, ξ_le, ϱ', ϱ'_le, s₂, s₃, j }, fun i => (hz i).1⟩

end Est

derive_poly unary hNoise

variable {Γ : Ctx} {n h hψ : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {τ2 c₁ c₂ : Γ.ι → ℚ}
  {ψ : ∀ i, Rep ℚ (n i)} (hD : Poly Γ fun i => (ψ i).D (B i)) (hτ : Poly Γ τ2) (h₀ : Poly Γ ψ) (h₁ : Poly Γ c₁)
  (h₂ : Poly Γ c₂)
  (hh : PolyU Γ h) (hh' : PolyU Γ hψ)

include hD hτ h₀ h₁ h₂ hh in
@[poly] theorem Rep.poly_mix {x} (hx : Poly Γ x) :
    Poly Γ fun i => (ψ i).mix (B i) (τ2 i) (c₁ i) (c₂ i) (h i) (x i) := by
  have first : Poly Γ fun i => ((ψ i).D (B i))ᵀ *ᵥ (x i).1 := by poly
  have second : Poly Γ fun i => (ψ i).Wmᵀ *ᵥ (x i).2 := by poly
  exact .lam first.enum_of_fun (by poly [mix])

include h₀ hh hh' in
theorem Rep.polyU_noiseLen : PolyU Γ fun i => ((ψ i).noise (B i) (τ2 i) (c₁ i) (c₂ i) (h i) (hψ i)).len :=
  (show PolyCoins Γ fun i => (ψ i).pair (bitsFor (hNoise (h i) (hψ i))) by poly [Rep.pair]).len

include hD hτ h₀ h₁ h₂ hh hh' in
theorem Rep.brisk_noiseText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {line ω}
    (hω : Poly Γ ω) :
    Brisk Γ ans fun i => (ψ i).noiseText (B i) (τ2 i) (c₁ i) (c₂ i) (h i) (hψ i) line (ω i) := by
  have pair : PolyCoins Γ fun i => (ψ i).pair (bitsFor (hNoise (h i) (hψ i))) := by poly [Rep.pair]
  have blocks := pair.run.feed (f := fun i => ((ψ i).pair (bitsFor (hNoise (h i) (hψ i)))).run) .refl hω
    fun _ => trivial
  poly [noiseText]

end

/-! ## Proof of Lemma A.2: the query point, the grid point, and the lemma -/

open QL.Common (cellEdge densityMod_inner)
open scoped InnerProductSpace

/-! ### The step «The query point» -/

namespace Est

variable {n : ℕ} (e : Est n) (p : ℕ)

/-- `ι₀ = 2^(3 h_ψ) h'³ 2^(-h')` -/
@[expose] noncomputable def iotaZero : ℝ := 2 ^ (3 * e.hψ) * (e.fine p : ℝ) ^ 3 * 2⁻¹ ^ e.fine p

/-- `ι = J 2^(-h₁) + ι₀` -/
@[expose] noncomputable def iota : ℝ := e.J * 2⁻¹ ^ hOne n p e.J e.h e.hψ + e.iotaZero p

/-- The vector `v = U^(-T) (x, z')` for the query point `x`. -/
@[expose] noncomputable def pre (t : e.V) (y : Draw e.V e.J × (Fin (n - e.ψ.k) → ℝ)) : Fin n → ℝ :=
  e.ψ.invT.map (↑) *ᵥ glue e.ψ.k (Sp.co ((e.ideal t).point y.1)) y.2

/-- The error in `V_ψ` of at most `2 (n + N) + 2` terms, one of which is a product of two variables. -/
private noncomputable def termErr (c : ℕ) : ℝ := (2 * (n + bigN n) + 2 + c) * 2⁻¹ ^ c

variable {e p} {c : ℕ} {t : e.V} {a : Apx e.ψ.k e.J} {d : Draw e.V e.J}

/-- The errors of the terms, whose factors are at most `2^(h_ψ/2)`, and of three roundings add up to at most `ι₀`. -/
private theorem le_iotaZero (h : e.Valid p t) :
    3 * (2⁻¹ ^ e.fine p / 4) + √(2 ^ e.hψ) * termErr (n := n) (e.fine p) ≤ e.iotaZero p := by
  have terms : (2 * (n + bigN n) + 2 : ℝ) ≤ 10 * e.hψ := mod_cast h.bounded.terms_le
  have large : 40 ≤ e.fine p := by unfold fine hFine; omega
  grw [iotaZero, termErr, terms]
  logs [e.hψ ≤ 2 ^ e.hψ]

private theorem le_iota (h : e.Valid p t) :
    e.J * 2⁻¹ ^ hOne n p e.J e.h e.hψ + 3 * (2⁻¹ ^ e.fine p / 4) + √(2 ^ e.hψ) * termErr (n := n) (e.fine p) ≤
      e.iota p := by
  grw [iota, ← le_iotaZero h, add_assoc]

/-- The approximation of `σ ζ`. -/
private noncomputable def sigmaZeta (a : Apx e.ψ.k e.J) : e.V := (sgnB a.s₁ * a.y * √a.ϱ) • e.ψ.zeta e.B e.τ2 e.w

private theorem Close.norm_sigmaZeta_sub_le (h : e.Valid p t) (ha : e.Close c a d) :
    ‖sigmaZeta a - d.σ • e.ψ.zeta e.B e.τ2 e.w‖ ≤ (1 + c) * 2⁻¹ ^ c := by
  have norm : ‖e.ψ.zeta e.B e.τ2 e.w‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (h.upper.trans (by norm_num))
  have sub : sgnB a.s₁ * a.y * √a.ϱ - d.σ = sgnB d.s₁ * (a.y * (√a.ϱ - d.ϱ) + (a.y - d.y) * d.ϱ) := by
    rw [Draw.σ, ha.s₁]
    ring
  rw [sigmaZeta, ← sub_smul, norm_smul, sub, norm_eq_abs, abs_mul, abs_sgnB, one_mul]
  grw [norm, abs_add_le, abs_mul, abs_mul, ha.y_le, ha.ϱ, ha.y, ha.ϱ_le]
  exact le_of_eq (by ring)

private theorem co_sigmaZeta (h : e.Valid p t) (i) :
    Sp.co (sigmaZeta a) i = (sgnB a.s₁ * a.y * e.w i : ℚ) * √((e.τ2 * a.ϱ : ℚ) : ℝ) := by
  push_cast
  rw [sqrt_mul (mod_cast h.data.pos.le)]
  simp only [sigmaZeta, Rep.zeta, map_smul, Sp.co_of, Pi.smul_apply, smul_eq_mul, re_rat]
  ring

private theorem inner_pt (h : e.Valid p t) (x y : Fin e.ψ.k → ℚ) :
    ⟪e.ψ.pt e.B e.τ2 x, e.ψ.pt e.B e.τ2 y⟫_ℝ = (e.ψ.gram e.B e.τ2)⁻¹.bilin x y := by
  rw [Sp.inner_eq (Rep.posDef_G h.data h.bounded.valid)]
  exact (congrArg (bilin · _ _) ((Matrix.inv_map_ringHom _) _)).trans (Matrix.bilin_map (Rat.castHom ℝ) ..)

/-- Three numbers are approximated, and the exact ones add up to a coordinate of a point near `x`. -/
private theorem abs_add_three_le (h : e.Valid p t) {q₁ q₂ q₃ : ℚ} {x₁ x₂ x₃ r₁ r₂ r₃ : ℝ} {x y : e.V} {i}
    (h₁ : |q₁ - x₁| ≤ r₁) (h₂ : |q₂ - x₂| ≤ r₂) (h₃ : |q₃ - x₃| ≤ r₃) (sum : x₁ + x₂ + x₃ = Sp.co y i)
    (near : ‖y - x‖ ≤ termErr (n := n) c) :
    |(q₁ + q₂ + q₃ : ℚ) - Sp.co x i| ≤ r₁ + r₂ + r₃ + √(2 ^ e.hψ) * termErr (n := n) c := by
  have co := h.bounded.abs_co_le h.data (y - x) i
  grw [near, map_sub, Pi.sub_apply, ← sum] at co
  push_cast
  rw [abs_le] at *
  constructor <;> linarith

/-- The error in a coordinate of the query point of (Gradient). -/
private theorem Close.query_grad (h : e.Valid p t) (ha : e.Close c a d) {μ} (hμ : e.kind = .inl μ) (i) :
    |(e.query (c + 2) a).1 i - Sp.co ((e.ideal t).point d) i| ≤
      3 * (2⁻¹ ^ c / 4) + √(2 ^ e.hψ) * termErr (n := n) c := by
  simp only [ideal, query, hμ]
  set m := e.ψ.pt e.B e.τ2 μ with hm
  set ξ := √(e.τ2 : ℝ) • e.ψ.pt e.B e.τ2 a.ξ with hξ
  have ne : m ≠ 0 := fun h0 => (hμ ▸ h.kind :) (funext fun j => by simpa [hm, Rep.pt] using congrArg (Sp.co · j) h0)
  have normSq : ((quad (e.ψ.gram e.B e.τ2)⁻¹ μ : ℚ) : ℝ) = ‖m‖ ^ 2 :=
    (inner_pt h μ μ).symm.trans (real_inner_self_eq_norm_sq m)
  set u := ‖m‖⁻¹ • m with hu
  have unit : ‖u‖ = 1 := norm_smul_inv_norm ne
  refine (abs_add_three_le h (rootMul_spec ..) (rootMul_spec ..) (rootMul_spec ..)
    (y := sigmaZeta a + (ξ - ⟪ξ, u⟫_ℝ • u) + (sgnB a.s₂ * √a.ϱ') • u) ?_ ?_).trans_eq (by ring)
  · have inner : ⟪ξ, u⟫_ℝ = √(e.τ2 : ℝ) * (‖m‖⁻¹ * (e.ψ.gram e.B e.τ2)⁻¹.bilin a.ξ μ) := by
      rw [hξ, hu, real_inner_smul_left, real_inner_smul_right, inner_pt h]
    have coξ : Sp.co ξ i = √(e.τ2 : ℝ) * a.ξ i := rfl
    have cou : Sp.co u i = ‖m‖⁻¹ * μ i := rfl
    simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      co_sigmaZeta h, inner, coξ, cou]
    push_cast
    rw [normSq, sqrt_div' _ (sq_nonneg _), sqrt_sq (norm_nonneg _)]
    field [norm_ne_zero_iff.2 ne]
  · have split : sigmaZeta a + (ξ - ⟪ξ, u⟫_ℝ • u) + (sgnB a.s₂ * √a.ϱ') • u -
        (gradEst (e.ψ.zeta e.B e.τ2 e.w) u).point d =
        (sigmaZeta a - d.σ • e.ψ.zeta e.B e.τ2 e.w) + ((ξ - d.ξ) - ⟪ξ - d.ξ, u⟫_ℝ • u) +
          (sgnB d.s₂ * (√a.ϱ' - d.ϱ')) • u := by
      simp only [gradEst, Draw.ξμ, inner_sub_left, ha.s₂]
      module
    grw [split, norm_add_le, norm_add_le, norm_sub_le (ξ - d.ξ), norm_smul _ u, norm_smul _ u, norm_eq_abs, norm_eq_abs,
      abs_mul, abs_sgnB, abs_real_inner_le_norm, unit, ha.norm_sigmaZeta_sub_le h, ha.ξ, ha.ϱ', termErr]
    exact le_of_eq (by ring)

/-- The error in a coordinate of the query point of (Extrapolation); the target contributes `J 2^(-h₁)`. -/
private theorem Close.query_extra (h : e.Valid p t) (ha : e.Close c a d) {g t'} (hk : e.kind = .inr (g, t')) (i) :
    |(e.query (c + 2) a).1 i - Sp.co ((e.ideal t).point d) i| ≤
      e.J * 2⁻¹ ^ hOne n p e.J e.h e.hψ + 2 * (2⁻¹ ^ c / 4) + √(2 ^ e.hψ) * termErr (n := n) c := by
  simp only [ideal, query, hk, ha.j]
  set ξ := √(e.τ2 : ℝ) • e.ψ.pt e.B e.τ2 a.ξ
  have target : |(sgnB a.s₃ * ((d.j : ℕ) + 1) * t' i : ℚ) - sgnB d.s₃ * ((d.j : ℕ) + 1) * Sp.co t i| ≤
      e.J * 2⁻¹ ^ hOne n p e.J e.h e.hψ := by
    push_cast
    rw [ha.s₃, ← mul_sub, abs_mul, abs_mul, abs_sgnB, one_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (mod_cast d.j.2) ((hk ▸ h.kind :) i) (abs_nonneg _) (by positivity)
  refine (abs_add_three_le h target (rootMul_spec ..) (rootMul_spec ..)
    (y := ((sgnB d.s₃ * ((d.j : ℕ) + 1 : ℕ) : ℤ) : ℝ) • t +
    sigmaZeta a + √(vth g e.J d.j : ℝ) • ξ) ?_ ?_).trans_eq (by ring)
  · have coξ : Sp.co ξ i = √(e.τ2 : ℝ) * a.ξ i := rfl
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, co_sigmaZeta h, coξ]
    push_cast
    rw [sqrt_mul (x := (vth g e.J d.j : ℝ)) (vth_pos g _).le]
    ring
  · have : (0 : ℝ) ≤ (n + bigN n) * 2⁻¹ ^ c + 2⁻¹ ^ c := by positivity
    simp only [extraEst, add_sub_add_comm, sub_self, zero_add, ← smul_sub]
    grw [norm_add_le, norm_smul, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), sqrt_le_one.2 (vth_le_one g _),
      ha.norm_sigmaZeta_sub_le h, ha.ξ, termErr]
    linarith

/-- The coordinates of the query point are computed with additive error at most `ι`. -/
private theorem Close.query (h : e.Valid p t) (ha : e.Close (e.fine p) a d) (i) :
    |(e.query (e.fine p + 2) a).1 i - Sp.co ((e.ideal t).point d) i| ≤ e.iota p := by
  refine le_trans ?_ (le_iota h)
  rcases hk : e.kind with μ | ⟨g, t'⟩
  · grw [ha.query_grad h hk i, add_assoc]
    exact le_add_of_nonneg_left (by positivity)
  · grw [ha.query_extra h hk i]
    gcongr
    norm_num

/-- The signs are the values of the estimator. -/
theorem Close.sign (ha : e.Close c a d) (z χ) : sgnB ((e.shot p (a, z)).sign χ) = (e.ideal t).value d χ := by
  unfold shot place ideal Est.query
  rcases e.kind with μ | ⟨g, t'⟩
  · simp only [gradEst, ha.s₁, ha.s₂, Shot.sign]
    cases d.s₁ <;> cases d.s₂ <;> cases χ <;> rfl
  · simp only [extraEst, ha.s₁, ha.s₃, ha.j, Shot.sign]
    rcases (alpha_ne_zero d.j).lt_or_gt with h | h
    · rw [sign_neg h, decide_eq_false h.not_gt]
      cases d.s₁ <;> cases d.s₃ <;> cases χ <;> rfl
    · rw [sign_pos h, decide_eq_true h]
      cases d.s₁ <;> cases d.s₃ <;> cases χ <;> rfl

private theorem half_pow_le_iota (h : e.Valid p t) : 2⁻¹ ^ e.fine p ≤ e.iota p := by
  grw [← le_iota h]
  logs [termErr]

/-- The entries of `v` are computed with additive error at most `ι' = 2^(h_ψ) ι`. -/
private theorem Valid.abs_invT_sub_le (h : e.Valid p t) {u : Fin n → ℚ} {v : Fin n → ℝ} {ι : ℝ}
    (near : ∀ j, |u j - v j| ≤ ι) (i) : |((e.ψ.invT *ᵥ u) i : ℚ) - (e.ψ.invT.map (↑) *ᵥ v) i| ≤ 2 ^ e.hψ * ι := by
  have nonneg := (abs_nonneg _).trans (near i)
  have row : ∑ j, |(e.ψ.invT i j : ℝ)| ≤ 2 ^ e.hψ := mod_cast h.bounded.inv i
  simp only [mulVec, dotProduct, map_apply, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  grw [Finset.abs_sum_le_sum_abs, ← row, Finset.sum_mul]
  gcongr with j
  grw [abs_mul, near]

/-- The result is the grid point, unless some `v_i` lies within `ι'` of a point of `2^(-p) (ℤ + 1/2)`. -/
private theorem Close.grid (h : e.Valid p t) (ha : e.Close (e.fine p) a d) {z' : Fin (n - e.ψ.k) → ℚ}
    {z : Fin (n - e.ψ.k) → ℝ} (hz : ∀ i, |z' i - z i| ≤ 2⁻¹ ^ e.fine p)
    (far : ∀ i, ↑(e.pre t (d, z) i) ∉ cellEdge (2 ^ p) (1 / 2) (2 ^ e.hψ * e.iota p)) :
    (e.shot p (a, z')).1 = e.ψ.gridAt p ((e.ideal t).point d) z := by
  have near (j) : |(glue e.ψ.k (e.query (e.fine p + 2) a).1 z' j : ℚ) -
      glue e.ψ.k (Sp.co ((e.ideal t).point d)) z j| ≤ e.iota p := by
    rw [glue, glue]
    split
    exacts [ha.query h _, (hz _).trans (half_pow_le_iota h)]
  funext i
  have same := Common.round_eq_of_notMem_cellEdge (far i) (h.abs_invT_sub_le near i)
  change Int.cast (round (2 ^ p * (e.ψ.invT *ᵥ _) i)) = Int.cast (round (2 ^ p * e.pre t (d, z) i))
  rw [← Rat.round_cast (α := ℝ)]
  push_cast at same ⊢
  rw [same]

/-! ### The choice of `h'` -/

private theorem cast_mul_le {a c h : ℕ} (le : a * 2 ^ (h + 2) ≤ 2 ^ c) : (a : ℝ) * 2⁻¹ ^ c ≤ 2⁻¹ ^ h / 4 := by logs

private theorem cube_le {m : ℕ} (h : 20 ≤ m) : (2 * m) ^ 3 ≤ 2 ^ m :=
  (mul_pow ..).trans_le (Nat.mul_pow_le_pow_of_base h)

private theorem Valid.draw_le (h : e.Valid p t) : (n + bigN n + 4 + e.J) * 2 ^ (e.h + 2) ≤ 2 ^ e.fine p := by
  have count := h.bounded.add_le
  have total : n + bigN n + 4 + e.J ≤ 2 ^ (e.hψ + e.J.size + 4) := by logs [e.hψ ≤ 2 ^ e.hψ]
  logs [fine, hFine]

private theorem target_le : n * 2 ^ (p + 2 * e.hψ + 4) * e.J * 2 ^ (e.h + 2) ≤ 2 ^ hOne n p e.J e.h e.hψ := by
  logs [hOne]

private theorem Valid.terms_le (h : e.Valid p t) :
    n * 2 ^ (p + 2 * e.hψ + 4) * (2 ^ (3 * e.hψ) * e.fine p ^ 3) * 2 ^ (e.h + 2) ≤ 2 ^ e.fine p := by
  have cube : e.fine p ^ 3 ≤ _ := cube_le (m := e.h + p + 6 * e.hψ + e.J.size + 20) (by omega)
  logs [h.bounded.dim_le, n ≤ 2 ^ n, fine, hFine]

/-- The term `J 2^(-h₁)` contributes at most `2^(-h-2)`, and by the choice of `h'` the remaining bounds add up to at
most `2^(-h-1)`. -/
theorem Valid.total_le (h : e.Valid p t) :
    (n + bigN n + 4 + e.J) * 2⁻¹ ^ e.fine p + n * 2 ^ (p + 2 * e.hψ + 4) * e.iota p ≤ 2⁻¹ ^ e.h := by
  have target : (n * 2 ^ (p + 2 * e.hψ + 4) * (e.J * 2⁻¹ ^ hOne n p e.J e.h e.hψ) : ℝ) ≤ 2⁻¹ ^ e.h / 4 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using cast_mul_le (target_le (e := e) (p := p))
  have remaining : (n + bigN n + 4 + e.J) * 2⁻¹ ^ e.fine p + n * 2 ^ (p + 2 * e.hψ + 4) * e.iotaZero p ≤
      2⁻¹ ^ e.h / 2 := by
    have draw := cast_mul_le h.draw_le
    have terms := cast_mul_le h.terms_le
    push_cast at draw terms
    rw [iotaZero]
    linarith
  have pos : (0 : ℝ) < 2⁻¹ ^ e.h := by positivity
  rw [iota, mul_add]
  linarith

end Est

/-! ### The step «The grid point», and the lemma -/

/-- A linear form with a nonzero integer coefficient in independent uniform numbers is uniform modulo `1`. -/
private theorem densityMod_cube {m : ℕ} (a : Fin m → ℤ) {j : Fin m} (hj : a j ≠ 0) :
    DensityMod (cube m) (fun z => (∑ i, a i * z i : ℝ)) 1 :=
  cube_eq_pi m ▸ .sum (f := fun i x => a i * x) (by fun_prop) j (densityMod_int_mul hj)

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {J : ℕ} {c t ζ μ : V} {b : ℝ}

/-- (Extrapolation): given `j`, the point is the sum of a vector with law `ν_(√ϑ_j)` and an independent vector. -/
private theorem densityMod_extra (hJ : 1 ≤ J) (g : Bool) (hc : c ≠ 0) (hb : ∀ j, 1 + 1 / (√(vth g J j) * ‖c‖) ≤ b) :
    DensityMod (drawLaw V J) (fun d => ⟪c, (extraEst g t ζ).point d⟫_ℝ) b := by
  have := isProbabilityMeasure_indexLaw hJ
  have point := (signed_extraEst (J := J) (t := t) (ζ := ζ) g).point
  have form := (densityMod_inner (s := 1) (v := c) (by positivity)).measurable.comp point
  refine .prod form fun s => .prod_symm (form.comp measurable_prodMk_left) fun r => ?_
  have gauss := (densityMod_inner (mul_pos (sqrt_pos.2 (vth_pos g r.2.2)) (norm_pos_iff.2 hc))).mono (hb _)
  simp only [extraEst, inner_add_right c _ (√_ • _)]
  exact (gauss.comp ⟨measurable_const_smul _, (gaussianMeasure_map_smul ..).trans (by rw [mul_one])⟩).const_add
    ⟪c, ((sgnB r.2.1 * ((r.2.2 : ℕ) + 1 : ℕ) : ℤ) : ℝ) • t + (sgnB s.2 * s.1.2 * s.1.1) • ζ⟫_ℝ

/-- (Gradient): the point is the sum of `ξ^μ` and an independent vector. -/
private theorem densityMod_grad (hJ : 1 ≤ J) (hμ : ‖μ‖ = 1) (hc : c ≠ 0) :
    DensityMod (drawLaw V J) (fun d => ⟪c, (gradEst ζ μ).point d⟫_ℝ) (1.53 * (1 + 1 / ‖c‖)) := by
  have hξ : Measurable fun d : Draw V J => d.ξμ μ := by
    simpa [gradEst] using (signed_gradEst (J := J) (ζ := 0) (μ := μ)).point
  have normal : DensityMod (normal (1 + InnerProductSpace.rankOne ℝ μ μ)) (⟪c, ·⟫_ℝ) (1 + 1 / ‖c‖) := by
    refine .map ⟨by fun_prop, map_add_smul_cgauss μ⟩ (by fun_prop) (.prod_symm (by fun_prop) fun s => ?_)
    simp only [inner_add_right, add_comm _ ⟪c, s • μ⟫_ℝ]
    exact (one_mul ‖c‖ ▸ densityMod_inner (by positivity)).const_add ⟪c, s • μ⟫_ℝ
  have replaced := ((normal.of_le (sqrt_nonneg _) (map_ξμ_le hJ hμ).1).comp ⟨hξ, rfl⟩).mono
    (mul_le_mul_of_nonneg_right (map_ξμ_le hJ hμ).2.le (by positivity))
  refine .prod (normal.measurable.comp signed_gradEst.point) fun s => ?_
  simp only [gradEst, inner_add_right c (_ • ζ)]
  have rest := replaced.measurable.comp (measurable_prodMk_left (x := s))
  exact (DensityMod.map (measurePreserving_snd (μ := signLaw) (ν := restLaw V J)) rest replaced).const_add
    ⟪c, (sgnB s.2 * s.1.2 * s.1.1) • ζ⟫_ℝ

end

variable {n p : ℕ} {e : Est n} {t : e.V}

namespace Est

private theorem measurable_pre : Measurable (e.pre t) :=
  (continuous_const.matrix_mulVec continuous_id).measurable.comp <| measurable_glue.comp <|
    (Sp.continuous_co.measurable.comp ((e.signed_ideal t).point.comp measurable_fst)).prodMk measurable_snd

/-- A vector `c ∈ M_ψ \ {0}` has norm at least `2^(-h_ψ/2)`. -/
private theorem Valid.le_norm (h : e.Valid p t) {a : Fin e.ψ.k → ℤ} (ha : a ≠ 0) :
    1 ≤ √(2 ^ e.hψ) * ‖Sp.row (e.ψ.G e.B e.τ2) fun j => a j‖ := by
  have hG := Rep.posDef_G h.data h.bounded.valid
  have eigen := Matrix.PosSemidef.quad_nonneg h.bounded.eigen.1 fun j => a j
  have integer : (1 : ℝ) ≤ (fun j => (a j : ℝ)) ⬝ᵥ fun j => a j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_self_nonneg _) (Finset.mem_univ j))
    exact_mod_cast Int.add_one_le_of_lt (mul_self_pos.2 hj)
  rw [quad_apply, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, ← quad_apply,
    ← Sp.normSq_row hG, smul_eq_mul, sub_nonneg, inv_mul_le_iff₀ (by positivity)] at eigen
  logs [integer.trans eigen]

/-- The density of `⟪x, c⟫` modulo `1` is at most `2^(h_ψ/2 + 2)`, multiplied by `1.53` for (Gradient). -/
private theorem Valid.densityMod_row (h : e.Valid p t) {a : Fin e.ψ.k → ℤ} (ha : a ≠ 0) :
    DensityMod (drawLaw e.V e.J) (fun d => ⟪Sp.row _ fun j => a j, (e.ideal t).point d⟫_ℝ)
      (1.53 * (4 * √(2 ^ e.hψ))) := by
  have long := h.le_norm ha
  have kind := h.kind
  generalize Sp.row (e.ψ.G e.B e.τ2) (fun j => a j) = c at *
  have one_le := (sqrt_two_pow_mem e.hψ).1
  have ne : c ≠ 0 := fun zero => by norm_num [zero] at long
  have inv_le : 1 / ‖c‖ ≤ √(2 ^ e.hψ) := (div_le_iff₀ (norm_pos_iff.2 ne)).2 long
  unfold ideal
  split
  next μ hμ =>
    rw [hμ] at kind
    refine (densityMod_grad h.J (norm_smul_inv_norm fun zero => kind (funext fun i => ?_)) ne).mono (by linarith)
    simpa [Rep.pt] using congrFun (congrArg Sp.co zero) i
  next g _ _ =>
    have given (j) : 1 + 1 / (√(vth g e.J j) * ‖c‖) ≤ 4 * √(2 ^ e.hψ) := by logs [le_vth g j, norm_pos_iff.2 ne]
    exact (densityMod_extra h.J g ne given).mono (by linarith)

/-- `v_i` is an integer combination of the coordinates of `x` and of `z'`. -/
private theorem Valid.pre_eq (h : e.Valid p t) (y i) : e.pre t y i =
    ⟪Sp.row _ fun j => e.ψ.U⁻¹ (split e.ψ.le (.inl j)) i, (e.ideal t).point y.1⟫_ℝ +
      ∑ j, e.ψ.U⁻¹ (split e.ψ.le (.inr j)) i * y.2 j := by
  have inv : (e.ψ.U.map (↑) : Matrix _ _ ℚ)⁻¹ = e.ψ.U⁻¹.map (↑) := inv_eq_left_inv <|
    (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by simp [nonsing_inv_mul _ h.bounded.valid])
  rw [Sp.inner_row (Rep.posDef_G h.data h.bounded.valid), pre, Rep.invT, inv, mulVec, dotProduct,
    ← (split e.ψ.le).sum_comp, Fintype.sum_sum_type]
  simp [glue_inr, split_inl, dotProduct]

/-- The density of `v_i` modulo `1`. -/
private theorem Valid.densityMod (h : e.Valid p t) (i : Fin n) :
    DensityMod ((drawLaw e.V e.J).prod (cube _)) (e.pre t · i) (1.53 * (4 * √(2 ^ e.hψ))) := by
  have := isProbabilityMeasure_drawLaw (V := e.V) h.J
  by_cases! zero : ∃ j, e.ψ.U⁻¹ (split e.ψ.le (.inr j)) i ≠ 0
  · obtain ⟨j, hj⟩ := zero
    have pre := measurable_pre (e := e) (t := t)
    refine (DensityMod.prod (c := 1) (by fun_prop) fun d => ?_).mono (by linarith [(sqrt_two_pow_mem e.hψ).1])
    simp only [h.pre_eq, AddCircle.coe_add]
    exact (densityMod_cube (fun j => e.ψ.U⁻¹ (split e.ψ.le (.inr j)) i) hj).const_add _
  · have ne : (fun j => e.ψ.U⁻¹ (split e.ψ.le (.inl j)) i) ≠ 0 := fun zero' => by
      have one := congrFun₂ (mul_nonsing_inv _ h.bounded.valid) i i
      rw [mul_apply, ← (split e.ψ.le).sum_comp, Fintype.sum_sum_type] at one
      simp [zero, show ∀ j, e.ψ.U⁻¹ (split e.ψ.le (.inl j)) i = 0 from congrFun zero'] at one
    simpa [h.pre_eq, zero] using (h.densityMod_row ne).comp (measurePreserving_fst (ν := cube (n - e.ψ.k)))

/-- The probability that some `v_i` lies within `ι' = 2^(h_ψ) ι` of a point of `2^(-p) (ℤ + 1/2)`; the numbers within
`ι'` of such a point have measure at most `2^(p+1) ι'` modulo `1` (`Common.volume_cellEdge_le`). -/
private theorem Valid.near_le (h : e.Valid p t) {ι : ℝ} (hι : 0 ≤ ι) :
    ((drawLaw e.V e.J).prod (cube _)).real (⋃ i, (e.pre t · i) ⁻¹' ((↑) ⁻¹' cellEdge (2 ^ p) (1 / 2) (2 ^ e.hψ * ι))) ≤
      n * 2 ^ (p + 2 * e.hψ + 4) * ι := by
  have := isProbabilityMeasure_drawLaw (V := e.V) h.J
  refine (DensityMod.real_iUnion_cellEdge_le h.densityMod _ (by positivity)).trans ?_
  push_cast [Fintype.card_fin]
  calc _ = n * 2 ^ (p + 1) * (2 ^ e.hψ * ι) * (1.53 * (4 * √(2 ^ e.hψ))) := by ring
    _ ≤ _ := by logs

/-- P03 Lemma A.2; the length of `ω` is `Est.polyU_len`, the time `Est.brisk_finiteText`. -/
theorem Valid.isFinite (h : e.Valid p t) : IsFinite e.ψ p (e.ideal t) (e.finite p) (2⁻¹ ^ e.h) := by
  have far := h.near_le (ι := e.iota p) (by unfold iota iotaZero; positivity)
  refine ((h.near_draw.and_notMem far).map (.id _) ?_).mono (fun _ _ => id) h.total_le
  rintro a d ⟨⟨ha, hz⟩, far⟩
  exact ⟨ha.grid h hz fun i near => far (Set.mem_iUnion.2 ⟨i, near⟩), ha.sign _⟩

end Est

end QL.P03
