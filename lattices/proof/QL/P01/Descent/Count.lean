/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Descent.Pair
import QL.Gauss.Int.Mass
import QL.P01.Lemmas.LatticeOver
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import QL.P01.Sampler.Integral
import QL.P01.DescentSetup.Forms
import QL.P01.RankTwoOracle.Basic
import QL.Num.Logs.Basic
import QL.NumberField.Place.Above
import QL.NumberField.RealSubfield.Places
import QL.Text.Alg.Semantics.Prob
public import PaperDefs.Common.Probability

/-! # Probability of the existence of a line of large degree (Lemma 22.9) -/

public section

namespace QL.Descent

open Matrix Real RankTwo
open scoped ENNReal MatrixOrder

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Step 1: a bound for an expectation -/

/-- `γ_ς(x) = exp(-π mean_v x_v²/ς_v²)`. -/
@[expose] noncomputable def gam (ς x : Place (EN k) → ℝ) : ℝ := exp (-π * mean fun v => x v ^ 2 / ς v ^ 2)

/-- Each of the sums `∑_i exp(-π a (i + a')²/ς²)`, `a ∈ {1, 2}`, is at most `1 + ς`. -/
private theorem tsum_exp_le {ς : ℝ} (hς : 1 ≤ ς) (j : ℕ) (a' : ℝ) :
    ∑' z : ℤ, ENNReal.ofReal (exp (-π * (thetaSq j * (z - a') ^ 2 / ς ^ 2))) ≤ ENNReal.ofReal (1 + ς) := by
  have h0 : 0 < ς := one_pos.trans_le hς
  have one_le : (1 : ℝ) ≤ thetaSq j := mod_cast thetaSq_pos j
  refine (ENNReal.tsum_le_tsum (g := fun z : ℤ => .ofReal (exp (-π * ((z - a') ^ 2 / ς ^ 2)))) fun z => ?_).trans ?_
  · rw [neg_mul, neg_mul]
    gcongr
    exact le_mul_of_one_le_left (sq_nonneg _) one_le
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) (gaussSummable_int h0 a')]
    exact ENNReal.ofReal_le_ofReal (intMass_le_one_add h0 a')

/-- For a number `ς ≥ 1` the sum of `γ_ς` over a coset of `𝓞` is at most `(2ς)^N`. -/
theorem tsum_gam_le {ς : ℝ} (hς : 1 ≤ ς) (x : Place (EN k) → ℝ) :
    ∑' y : ON k, ENNReal.ofReal (gam (fun _ => ς) fun v => x v + v y) ≤ ENNReal.ofReal ((2 * ς) ^ 2 ^ k) := by
  have term (y : ON k) : gam (fun _ => ς) (fun v => x v + v y) =
      ∏ j : Fin (2 ^ k), exp (-π * (thetaSq j * ((thetaInt k).equivFun y j - -coordR x j) ^ 2 / ς ^ 2)) := by
    have coord_eq (j) : coordR (fun v => x v + v y) j = (thetaInt k).equivFun y j - -coordR x j := by
      have := congrArg ((↑) : ℚ → ℝ) (thetaInt_repr k y j)
      rw [← coordR_place, Rat.cast_intCast] at this
      rw [Module.Basis.equivFun_apply, this, sub_neg_eq_add, add_comm]
      simp only [coordR, add_mul, mean_add, add_div]
    simp only [gam, ← exp_sum, ← Finset.mul_sum, div_eq_inv_mul, mean_mul_left, sq (_ + _), sq (_ - _), mean_mul_eq_sum,
      coord_eq]
  simp only [term, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  refine (((thetaInt k).equivFun.toEquiv.tsum_eq _).trans (PMF.tsum_prod fun (j : Fin (2 ^ k)) (z : ℤ) =>
    ENNReal.ofReal (exp (-π * (thetaSq j * (z - -coordR x j) ^ 2 / ς ^ 2))))).trans_le ?_
  refine (Finset.prod_le_prod fun j _ =>
    (tsum_exp_le hς _ _).trans (ENNReal.ofReal_le_ofReal (q := 2 * ς) (by linarith))).trans_eq ?_
  simp [ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * ς)]

/-- `c⁻¹𝓞` consists of `|Nm c|` cosets of `𝓞`. -/
private theorem tsum_le_norm_mul {c : ON k} (h0 : (c : EN k) ≠ 0) {F : EN k → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ w, ∑' y : ON k, F (w + y) ≤ B) :
    ∑' z : ON k, F (z / c) ≤ ENNReal.ofReal (∏ v : Place (EN k), |v c|) * B := by
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {c}) (by simpa using h0)
  have := Fintype.ofFinite (ON k ⧸ Ideal.span {c})
  have hs : Function.Surjective fun p : (ON k ⧸ Ideal.span {c}) × ON k => p.1.out + p.2 * c := fun z => by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
      (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {c}) z)).symm)
    exact ⟨(_, y), (congrArg _ hy).trans (add_sub_cancel ..)⟩
  have hN : ∏ v : Place (EN k), |v c| = Fintype.card (ON k ⧸ Ideal.span {c}) := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
      ← Finset.abs_prod, ← norm_eq_prod, Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, Algebra.coe_norm_int]
  refine (ENNReal.tsum_le_tsum_comp_of_surjective hs _).trans ?_
  rw [ENNReal.tsum_prod', tsum_fintype, hN, ENNReal.ofReal_natCast, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun q _ => le_of_eq_of_le (tsum_congr fun y => ?_) (h ((q.out : ON k) / c))
  simp only [map_add, map_mul, add_div, mul_div_cancel_right₀ _ h0]

namespace Pair

variable {d : Pair k ι} {M : HermitianLattice (EN k) ι}

/-- PAPER. Lemma 22.9: `H' = q + 2 χ²/𝗄'²` is a metric if `0 < 𝗄' ≤ 𝗄`. -/
theorem Valid.exists_metric (h : d.Valid M) {k' : ℝ} (h0 : 0 < k') (hk : k' ≤ d.kk) :
    ∃ H : Metric (EN k) ι, ∀ v, H.gram v = d.q.map v + (2 / k' ^ 2) • sqf (atPlace v d.χ) :=
  ⟨.ofReal _ fun v => (h.K_pos v).of_le (d.K_le (by gcongr; norm_num) v), fun _ => rfl⟩

namespace Valid

variable (h : d.Valid M) {ς : Place (EN k) → ℝ} (hς : ∀ v, 0 < ς v)

/-- The metric `Φ_ς = Φ' + (ς² - Φ'(u, u)) χ²`. -/
private noncomputable def stretched : Metric (EN k) ι :=
  .ofReal (fun v => stretch (d.Φ'.map v) (atPlace v d.χ) (ς v ^ 2))
    fun v => stretch_posDef (h.Φ'_pos v) (h.χ_place_ne v) (pow_pos (hς v) 2)

/-- Change of `ς`: the weight of `x = ξ + (y - w) χ` is `γ_ς(x(u))` times a number that depends only on `ξ°`. -/
private theorem exp_dualSq (ξ : ι → EN k) (y w : EN k) :
    exp (-π * (h.stretched hς).dualSq (fun v => v w • atPlace v d.χ) (ξ + y • d.χ)) =
      gam ς (fun v => v (d.t ξ) + v y - v w) *
        exp (-π * mean fun v => quad (d.Φ'.map v)⁻¹ (Descent.circ (d.Φ'.map v) (atPlace v d.χ) (atPlace v ξ))) := by
  rw [gam, ← exp_add, ← mul_add, ← mean_add, Metric.dualSq]
  congr 3 with v
  have hu : atPlace v d.u = axis (d.Φ'.map v) (atPlace v d.χ) := comp_axis v d.Φ' d.χ
  rw [map_add, map_smulₛₗ, add_sub_assoc, ← sub_smul, quad_apply, stretched, Metric.ofReal,
    quad_stretch_inv (h.Φ'_pos v) (h.χ_place_ne v) (pow_pos (hς v) 2),
    Descent.circ_add_smul (h.Φ'_pos v) (h.χ_place_ne v), add_dotProduct, smul_dotProduct,
    dot_axis (h.Φ'_pos v) (h.χ_place_ne v), t, map_dotProduct, hu, smul_eq_mul, mul_one,
    add_sub_assoc, quad_apply]

private theorem prod_sqrt_det : ∏ v, √((h.stretched hς).gram v).det =
    (∏ v : Place (EN k), √((d.Φ'.map v).det / axisVal (d.Φ'.map v) (atPlace v d.χ))) * ∏ v, ς v := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [stretched, Metric.ofReal, det_stretch (h.Φ'_pos v) (h.χ_place_ne v), mul_div_left_comm, mul_comm,
    sqrt_mul' _ (sq_nonneg _), sqrt_sq (hς v).le]

/-- The Gaussian mass: `ρ_(Φ_ς)(𝓞^♯ Σ) ≤ 3/2`. -/
private theorem mass_le [M.Full] {k' : ℝ} {H : Metric (EN k) ι} (hH : d.NoLine M k' H) (hw : ∀ v, d.width k' ≤ ς v) :
    (h.stretched hς).mass (sharpMod M.carrierModule) ≤ 3 / 2 := by
  have hk := hH.pos
  have hs (v : Place (EN k)) : axisVal (d.Φ'.map v) (atPlace v d.χ) + 2 ^ 8 * 2 ^ k / k' ^ 2 ≤ ς v ^ 2 :=
    calc _ ≤ (⨆ v : Place (EN k), v d.uu) + 2 ^ 8 * 2 ^ k / k' ^ 2 := by
          gcongr
          exact (map_axisVal v d.Φ' d.χ).ge.trans (le_ciSup (Finite.bddAbove_range fun v : Place (EN k) => v d.uu) v)
      _ ≤ ς v ^ 2 := (sqrt_le_left (hς v).le).1 (hw v)
  have tr (v) : (((h.stretched hς).gram v)⁻¹ * H.gram v).trace ≤
      ((d.Φ'.map v)⁻¹ * d.K.map v).trace + 1 / 2 ^ 7 / 2 ^ k := by
    have hp := axisVal_pos (h.Φ'_pos v) (h.χ_place_ne v)
    have Φ'_le := le_stretch ((le_add_of_nonneg_right (by positivity)).trans (hs v))
    have le_sq : 2 ^ 8 * 2 ^ k / k' ^ 2 ≤ ς v ^ 2 := (le_add_of_nonneg_left hp.le).trans (hs v)
    have le : H.gram v ≤ d.K.map v + (2 / k' ^ 2) • sqf (atPlace v d.χ) :=
      hH.gram_eq v ▸ add_le_add_left (d.q_le_K v) _
    refine (trace_stretch_inv_mul_le (h.Φ'_pos v) (h.χ_place_ne v) (pow_pos (hς v) 2) Φ'_le (h.K_pos v).posSemidef
      le).trans (add_le_add_right ?_ _)
    calc 2 / k' ^ 2 / ς v ^ 2 ≤ 2 / k' ^ 2 / (2 ^ 8 * 2 ^ k / k' ^ 2) := by gcongr
      _ = _ := by field_simp
  have sum_le : ∑ v, (((h.stretched hς).gram v)⁻¹ * H.gram v).trace ≤ 1 / 2 ^ 6 :=
    (h.sum_le_of_trace_le tr).trans_eq (by norm_num)
  have short (x) (hx : x ∈ M.carrierModule) (h0 : x ≠ 0) : 1 ≤ H.inner x x := by
    have pos : 0 < H.inner x x := mean_pos fun v => H.squaredNormAt_pos v h0
    have short_line : -log √(H.inner x x) ≤ H.degree (M.line x).1 := (M.withMetric H).neg_log_norm_le_deg_line hx h0
    have deg_nonpos : H.degree (M.line x).1 ≤ 0 := hH.deg_le _ (M.rk_line (Submodule.subset_span hx) h0)
    calc 1 ≤ exp (-2 * H.degree (M.line x).1) := one_le_exp (by linarith)
      _ ≤ H.inner x x := (le_log_iff_exp_le pos).1 (by linarith [log_sqrt pos.le])
  linarith [mass_sharpMod_sub_one_le (S := h.stretched hς) (one_le_four_mul_inner short) sum_le]

section Shift

variable [M.Full] {s : ℝ} (hs0 : ∀ _ : Place (EN k), 0 < s) (hs : s ^ 2 = 2 ^ 8 * 2 ^ k)
include hs0 hs

omit hς in
/-- `Φ = Φ_s` for `s² = 2⁸ N`. -/
private theorem law_eq (ξ : dualModule M.carrierModule) :
    h.law ξ = .ofReal (exp (-π * (h.stretched hs0).dualSq 0 ξ) / dualModMass M.carrierModule (h.stretched hs0) 0) := by
  have metric_eq : Metric.ofE d.Φ h.Φ_pos = h.stretched hs0 := Metric.ext (funext fun v => (d.map_Φ v).trans (hs ▸ rfl))
  rw [← ENNReal.ofReal_toReal (h.law.apply_ne_top ξ), Valid.law, metric_eq]
  exact congrArg _ (gaussianLaw_real (gaussSummable_dualSq M _ _) ξ)

/-- Translation of `ξ` by `y χ` exchanges the widths `ς` and `s`. -/
private theorem tsum_shift (w : EN k) (y : ON k) :
    ∑' ξ, h.law ξ * .ofReal (gam ς fun v => v (d.t ξ - (w + y))) = ∑' ξ : dualModule M.carrierModule,
      ENNReal.ofReal (exp (-π * (h.stretched hς).dualSq (fun v => v w • atPlace v d.χ) ξ) /
        dualModMass M.carrierModule (h.stretched hs0) 0) * .ofReal (gam (fun _ => s) fun v => v (d.t ξ) + v y) := by
  have mass_pos : 0 < dualModMass M.carrierModule (h.stretched hs0) 0 := gaussianSum_pos (gaussSummable_dualSq M _ _)
  rw [← (Equiv.addRight (y • (⟨d.χ, h.χ_mem⟩ : dualModule M.carrierModule))).tsum_eq]
  refine tsum_congr fun ξ => ?_
  have weight_s := h.exp_dualSq hs0 ξ y 0
  have weight_ς := h.exp_dualSq hς ξ 0 w
  simp only [map_zero, zero_smul, add_zero, sub_zero] at weight_s weight_ς
  rw [h.law_eq hs0 hs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), weight_ς]
  change ENNReal.ofReal (exp (-π * (h.stretched hs0).dualSq (fun _ => 0) (ξ + (y : EN k) • d.χ)) / _ *
    gam ς fun v => v (d.t (ξ + (y : EN k) • d.χ) - (w + y))) = _
  simp only [weight_s, h.t_add_smul, add_sub_add_right_eq_sub, map_sub]
  congr 1
  ring

/-- The sum over one coset `w + 𝓞`, by Poisson summation for `Φ_ς` and `Φ_s`. -/
private theorem tsum_coset_le (hs1 : 1 ≤ s) (mass : (h.stretched hς).mass (sharpMod M.carrierModule) ≤ 3 / 2)
    (w : EN k) :
    ∑' y : ON k, ∑' ξ, h.law ξ * .ofReal (gam ς fun v => v (d.t ξ - (w + y))) ≤
      .ofReal (3 / 2 * 2 ^ 2 ^ k * ∏ v, ς v) := by
  have mass_pos : 0 < dualModMass M.carrierModule (h.stretched hs0) 0 := gaussianSum_pos (gaussSummable_dualSq M _ _)
  have prod_pos : 0 < ∏ v, ς v := Finset.prod_pos fun v _ => hς v
  obtain ⟨C, hC, poisson⟩ := exists_dualModMass_bounds M
  have lower := (poisson (h.stretched hs0)).1
  have upper := (poisson (h.stretched hς)).2 fun v => v w • atPlace v d.χ
  rw [prod_sqrt_det] at lower upper
  rw [Finset.prod_const, Finset.card_univ, card_place, finrank_EN] at lower
  replace upper := upper.trans (mul_le_mul_of_nonneg_left mass (by positivity))
  simp only [h.tsum_shift hς hs0 hs]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun ξ => mul_le_mul_right (tsum_gam_le hs1 _) _).trans ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((gaussSummable_dualSq M _ _).div_const _), tsum_div_const, ← ENNReal.ofReal_mul' (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set D := ∏ v : Place (EN k), √((d.Φ'.map v).det / axisVal (d.Φ'.map v) (atPlace v d.χ))
  have D_pos : 0 < D := Finset.prod_pos fun v _ =>
    sqrt_pos.2 (div_pos (h.Φ'_pos v).det_pos (axisVal_pos (h.Φ'_pos v) (h.χ_place_ne v)))
  calc _ ≤ C * (D * ∏ v, ς v) * (3 / 2) / (C * (D * s ^ 2 ^ k)) * (2 * s) ^ 2 ^ k := by gcongr; exact upper
    _ = _ := by rw [mul_pow]; field_simp

end Shift

end Valid

/-- Proof of Lemma 22.9, Step 1: (22.5). -/
theorem Valid.meanValue [M.Full] (h : d.Valid M) {k' : ℝ} {H : Metric (EN k) ι} (hH : d.NoLine M k' H) {c : EN k}
    (hc : IsIntegral ℤ c) (h0 : c ≠ 0) {ς : Place (EN k) → ℝ} (hς : ∀ v, d.width k' ≤ ς v) :
    ∑' ξ, h.law ξ * ∑' z : ON k, ENNReal.ofReal (gam ς fun v => v (d.t ξ - z / c)) ≤
      ENNReal.ofReal (3 / 2 * 2 ^ 2 ^ k * (∏ v : Place (EN k), |v c|) * ∏ v, ς v) := by
  have hk := hH.pos
  have sup_nonneg : 0 ≤ ⨆ v : Place (EN k), v d.uu := Real.iSup_nonneg fun v =>
    (axisVal_pos (h.Φ'_pos v) (h.χ_place_ne v)).le.trans_eq (map_axisVal v d.Φ' d.χ).symm
  have ς_pos (v) : 0 < ς v := (sqrt_pos.2 (by positivity)).trans_le (hς v)
  have one_le : 1 ≤ √(2 ^ 8 * 2 ^ k) := by logs
  have coset := h.tsum_coset_le ς_pos (fun _ => one_pos.trans_le one_le) (sq_sqrt (by positivity)) one_le
    (h.mass_le ς_pos hH hς)
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine (tsum_le_norm_mul (c := ⟨c, hc⟩) h0
    (F := fun w => ∑' ξ, h.law ξ * .ofReal (gam ς fun v => v (d.t ξ - w))) coset).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_comm (∏ v, _)]
  rfl

end Pair

/-! ## Step 2: the first moment -/

variable {d : Pair k ι} {M : HermitianLattice (EN k) ι}

/-- The number `exp(-π ‖z‖² / θ²)` for `z = (z₁, c)` and the metric `𝔤_{r,t}` if `c ≠ 0`, and `0` if `c = 0`. -/
private noncomputable def term (r θ : ℝ) (t : EN k) (c z₁ : ON k) : ℝ≥0∞ :=
  open Classical in if (c : EN k) = 0 then 0 else
    .ofReal (exp (-π * ((mean fun v : Place (EN k) => r * (v z₁ - v t * v c) ^ 2 + v c ^ 2 / r) / θ ^ 2)))

section Plane

variable {r : ℚ} {hr : 0 < r} {t : EN k} {ℓ : (plane hr t).Saturated} (hℓ : moduleRank ℓ.1 = 1)

private theorem sqAt_plane (v : Place (EN k)) (z : Fin 2 → EN k) :
    (plane hr t).metric.squaredNormAt v z = r * (v (z 0) - v t * v (z 1)) ^ 2 + v (z 1) ^ 2 / r :=
  (dot_gram_map r t v (atPlace v z) (atPlace v z)).trans (by simp [sq])

include hℓ

omit hℓ in
/-- PAPER. The text after Construction 22.10; proof of Lemma 22.9, Step 2: the line that contains `(1, 0)` has degree
`-(log r)/2`. -/
theorem deg_eq_of_snd {hr : 0 < r} {ℓ : (plane hr t).Saturated} (hℓ : moduleRank ℓ.1 = 1) {z : Fin 2 → EN k}
    (hz : z ∈ ℓ.1) (hz0 : z ≠ 0) (e : z 1 = 0) :
    (plane hr t).metric.degree ℓ.1 = -log r / 2 := by
  have h0 : z 0 ≠ 0 := fun e' => hz0 (funext (Fin.forall_fin_two.2 ⟨e', e⟩))
  have hs := (finrank_eq_one_iff_of_nonzero' ⟨z, Submodule.subset_span hz⟩ (mt Subtype.ext_iff.1 hz0)).1 hℓ
  have line_eq : ℓ.1 = idealLine 1 ![1, 0] := by
    ext x
    refine ⟨fun hx => ⟨x 0, isIntegral_iff_mem_one.1 ((mem_plane hr t).1 (ℓ.2.le hx) 0), ?_⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hs ⟨x, Submodule.subset_span hx⟩
      obtain rfl : a • z = x := Subtype.ext_iff.1 ha
      ext i; fin_cases i <;> simp [e]
    · rintro ⟨a, ha, rfl⟩
      refine ℓ.2.mem _ ((mem_plane hr t).2 (Fin.forall_fin_two.2
        ⟨by simpa using isIntegral_iff_mem_one.2 ha, by simpa using isIntegral_zero⟩)) ?_
      convert Submodule.smul_mem _ (a / z 0) (Submodule.subset_span hz) using 1
      ext i; fin_cases i <;> simp [e, h0]
  have log_norm (v : Place (EN k)) : log ((plane hr t).metric.normAt v ![1, 0]) = log r / 2 := by
    rw [eq_div_iff two_ne_zero, mul_comm, ← Nat.cast_ofNat, ← log_pow, Metric.normAt_sq, sqAt_plane]
    simp
  rw [line_eq, Metric.deg_idealLine _ one_ne_zero (by simp)]
  simp [log_norm, mean_const, neg_div]

/-- The map `(z₁, z₂) ↦ z₂` to the lattice `(𝓞, z₂²/r)` of degree `(log r)/2` does not increase norms; so a line that
does not contain `(1, 0)` has degree at most `(log r)/2`. -/
private theorem deg_le_of_snd (h : ∀ z ∈ ℓ.1, z ≠ 0 → z 1 ≠ 0) : (plane hr t).metric.degree ℓ.1 ≤ log r / 2 := by
  have hr' : (0 : ℝ) < r := Rat.cast_pos.2 hr
  let L : HermitianLattice (EN k) (Fin 1) :=
    .free (.ofReal (fun _ => (r : ℝ)⁻¹ • 1) fun _ => PosDef.one.smul (inv_pos.2 hr'))
  have hL : L.deg = log r / 2 := by simp [L, HermitianLattice.deg_free, Metric.ofReal]
  have snd (z : Fin 2 → EN k) : !![0, 1] *ᵥ z = ![z 1] := by
    ext i
    fin_cases i
    simp [mulVec, dotProduct]
  have inj : ∀ z ∈ ℓ.1, !![0, 1] *ᵥ z = 0 → z = 0 :=
    fun z hz e' => by_contra fun h0 => h z hz h0 (congrFun (snd z ▸ e') 0)
  have le : imageUnder !![0, 1] ℓ.1 ≤ L.carrierModule := by
    rintro _ ⟨z, hz, rfl⟩
    change _ *ᵥ z ∈ _
    rw [snd]
    exact HermitianLattice.mem_free.2 (Fin.forall_fin_one.2 ((mem_plane hr t).1 (ℓ.2.le hz) 1))
  have contraction :=
    (plane hr t).metric.deg_le_deg_imageUnder ((plane hr t).fg_of_le ℓ.2.le) inj L.metric (u := fun _ => 1)
      (fun _ => one_pos)
    fun v z _ => by
      rw [sqAt_plane, snd, one_mul]
      refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
      simp [L, HermitianLattice.free, HermitianLattice.ofIdeals, Metric.ofReal, Metric.squaredNormAt_real, smul_mulVec,
        dotProduct, sq, div_eq_inv_mul, mul_left_comm]
  have : L.Full := inferInstanceAs (HermitianLattice.free _).Full
  have index := L.metric.deg_le_of_rk_eq L.finitelyGenerated le (by rw [rk_imageUnder inj, hℓ]; exact L.rk_eq_card.symm)
  simpa using contraction.trans (add_le_add_left (index.trans_eq hL) _)

variable {ϰ : ℝ} (hϰ : ϰ ≤ (plane hr t).metric.degree ℓ.1)
include hϰ

/-- A line of degree at least `ϰ ≥ 0` does not contain `(1, 0)`. -/
private theorem snd_ne_zero (h1 : 1 < r) (h0 : 0 ≤ ϰ) {z : Fin 2 → EN k} (hz : z ∈ ℓ.1) (hz0 : z ≠ 0) : z 1 ≠ 0 := by
  intro e
  have := deg_eq_of_snd hℓ hz hz0 e
  linarith [log_pos (show (1 : ℝ) < r by exact_mod_cast h1)]

/-- If there is a line of degree at least `ϰ ≥ 0`, then `e^{2ϰ} ≤ r`. -/
private theorem exp_le (h1 : 1 < r) (h0 : 0 ≤ ϰ) : exp (2 * ϰ) ≤ r := by
  have le_log : 2 * ϰ ≤ log r := by linarith [deg_le_of_snd hℓ fun z => snd_ne_zero hℓ hϰ h1 h0]
  exact (le_log_iff_exp_le (mod_cast hr)).1 le_log

/-- A line of degree at least `ϰ` has covolume at most `2^{N/2} e^{-N ϰ}`. -/
private theorem covol_le : (plane hr t).metric.covol ℓ.1 ≤ (√2 * exp (-ϰ)) ^ 2 ^ k := by
  rw [Metric.covol_eq_exp _ ((plane hr t).fg_of_le ℓ.2.le), hℓ]
  logs

/-- The Gaussian mass of a line of degree at least `ϰ` for the width `θ = 8^(1/2) e^(-ϰ)`: `θ^N/covol ℓ - 1 ≥ 1`. -/
private theorem two_le_mass :
    2 ≤ gaussianSum fun x : ℓ.1 => (plane hr t).metric.inner x x / (2 * (√2 * exp (-ϰ))) ^ 2 := by
  have fg := (plane hr t).fg_of_le ℓ.2.le
  refine le_trans ?_ ((plane hr t).metric.pow_div_covol_le fg (by positivity))
  rw [hℓ, one_mul, finrank_EN]
  calc (2 : ℝ) ≤ 2 ^ 2 ^ k := le_self_pow₀ one_le_two (by positivity)
    _ = (2 * (√2 * exp (-ϰ))) ^ 2 ^ k / (√2 * exp (-ϰ)) ^ 2 ^ k := by rw [mul_pow 2]; field_simp
    _ ≤ _ := by gcongr; exacts [(plane hr t).metric.covol_pos fg, covol_le hℓ hϰ]

/-- The sum over the nonzero vectors of a line of degree at least `ϰ ≥ 0` is at least one. -/
private theorem one_le_tsum_term (h1 : 1 < r) (h0 : 0 ≤ ϰ) :
    1 ≤ ∑' c, ∑' z₁, term r (2 * (√2 * exp (-ϰ))) t c z₁ := by
  have hO (x : ℓ.1) := (mem_plane hr t).1 (ℓ.2.le x.2)
  have h2 := ENNReal.ofReal_le_ofReal (two_le_mass hℓ hϰ)
  rw [gaussianSum, ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le)
    ((plane hr t).metric.gaussSummable ((plane hr t).fg_of_le ℓ.2.le) (by positivity)), ENNReal.tsum_eq_add_tsum_ite 0,
    ENNReal.ofReal_ofNat, ← one_add_one_eq_two] at h2
  have e : (plane hr t).metric.inner (0 : ℓ.1) (0 : ℓ.1) = 0 := by simp [Metric.inner, Metric.bilinearAt_real]
  beta_reduce at h2
  rw [e, zero_div, mul_zero, exp_zero, ENNReal.ofReal_one, ENNReal.add_le_add_iff_left ENNReal.one_ne_top] at h2
  rw [← ENNReal.tsum_prod]
  refine h2.trans ((ENNReal.tsum_le_tsum fun x => ?_).trans (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun x : ℓ.1 => ((⟨x.1 1, hO x 1⟩, ⟨x.1 0, hO x 0⟩) : ON k × ON k)) (fun x y e => ?_) _))
  · split_ifs with hx
    · exact zero_le
    · have e : (plane hr t).metric.inner x x = mean fun v => (plane hr t).metric.squaredNormAt v x := rfl
      simp only [e, sqAt_plane]
      exact (ite_eq_right (snd_ne_zero hℓ hϰ h1 h0 x.2 fun e => hx (Subtype.ext e))).ge
  · exact Subtype.ext (funext (Fin.forall_fin_two.2 ⟨congrArg (·.2.1) e, congrArg (·.1.1) e⟩))

end Plane

section FirstMoment

variable {s θ B w : ℝ} {c : ON k} (hs : 0 < s) (hθ : 0 < θ) (hc : (c : EN k) ≠ 0)
include hs hθ hc

/-- A term splits into a factor for `c` and a value of `γ_ς`, for `r = s²` and `ς_v ≥ θ/(s |c_v|)`. -/
private theorem term_le {ς : Place (EN k) → ℝ} (hς : ∀ v, θ / (s * |v c|) ≤ ς v) (t : EN k) (z : ON k) :
    term (s ^ 2) θ t c z ≤ .ofReal (exp (-π * mean fun v : Place (EN k) => v c ^ 2 / (s * θ) ^ 2)) *
      .ofReal (gam ς fun v => v (t - z / c)) := by
  rw [term, ite_eq_right hc, ← ENNReal.ofReal_mul (exp_pos _).le, gam, ← exp_add, ← mul_add, ← mean_add,
    div_eq_inv_mul, ← mean_mul_left]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonpos_left (mean_le_mean fun v => ?_)
    (neg_nonpos.2 pi_pos.le)))
  have c_ne : v c ≠ 0 := (map_ne_zero v).2 hc
  have le_ς := hς v
  calc _ ≤ v c ^ 2 / (s * θ) ^ 2 + v (t - z / c) ^ 2 / (θ / (s * |v c|)) ^ 2 := by gcongr
    _ = _ := by
      rw [div_pow θ, mul_pow s |v c|, sq_abs, map_sub, map_div₀]
      field

/-- The product of the `|c_v| ς_v`, by `max {1, x} ≤ exp(x²/2)` and `r ς_0²/B² ≤ 1/(N r)`. -/
private theorem prod_max_le (hw : 0 ≤ w) (hB0 : 0 < B) (hB : √(2 ^ k) * s ^ 2 * w ≤ B) :
    (∏ v : Place (EN k), |v c|) * ∏ v : Place (EN k), max (B * θ / (s * |v c|)) w ≤
      (B * θ / s) ^ 2 ^ k * exp ((mean fun v : Place (EN k) => v c ^ 2 / (s * θ) ^ 2) / 2) := by
  have prod_eq : (∏ v : Place (EN k), |v c|) * ∏ v : Place (EN k), max (B * θ / (s * |v c|)) w =
      (B * θ / s) ^ 2 ^ k * ∏ v : Place (EN k), max 1 (s * |v c| * w / (B * θ)) := by
    rw [← finrank_EN (k := k), ← card_place (𝕜 := ℝ), ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have abs_pos : 0 < |v c| := abs_pos.2 ((map_ne_zero v).2 hc)
    rw [mul_max_of_nonneg _ _ abs_pos.le, mul_max_of_nonneg _ _ (by positivity)]
    congr 1 <;> field_simp
  have max_le_exp (x : ℝ) : max 1 x ≤ exp (x ^ 2 / 2) :=
    max_le (one_le_exp (by positivity)) (by nlinarith [add_one_le_exp (x ^ 2 / 2), sq_nonneg (x - 1)])
  have width_le : s ^ 2 * w ^ 2 / B ^ 2 ≤ 1 / (2 ^ k * s ^ 2) := by logs
  rw [prod_eq, mean, finrank_EN, Finset.sum_div, Finset.sum_div, exp_sum]
  gcongr with v
  refine (max_le_exp _).trans (exp_le_exp.2 ?_)
  calc _ = s ^ 2 * w ^ 2 / B ^ 2 * (v c ^ 2 / θ ^ 2) / 2 := by rw [← sq_abs (v c)]; field_simp
    _ ≤ 1 / (2 ^ k * s ^ 2) * (v c ^ 2 / θ ^ 2) / 2 := by gcongr
    _ = _ := by push_cast; field_simp

end FirstMoment

/-- The first moment for one `c`. -/
private theorem tsum_term_le [M.Full] (h : d.Valid M) {k' : ℝ} {H : Metric (EN k) ι} (hH : d.NoLine M k' H) {θ B : ℝ}
    (hθ : 0 < θ) (h1 : 1 ≤ B) (hB : √(2 ^ k) * d.r * d.width k' ≤ B) (c : ON k) :
    ∑' ξ, h.law ξ * ∑' z₁, term d.r θ (d.t ξ) c z₁ ≤ .ofReal (3 / 2 * (2 * B * θ / √d.r) ^ 2 ^ k) *
      .ofReal (gam (fun _ => √2 * √d.r * θ) fun v : Place (EN k) => 0 + v c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [term]
  have hc' : (c : EN k) ≠ 0 := fun e => hc (Subtype.ext e)
  obtain ⟨s, hs, hr⟩ : ∃ s : ℝ, 0 < s ∧ (d.r : ℝ) = s ^ 2 :=
    ⟨√d.r, sqrt_pos.2 (Rat.cast_pos.2 h.r_pos), (sq_sqrt (Rat.cast_pos.2 h.r_pos).le).symm⟩
  rw [hr] at hB ⊢
  rw [sqrt_sq hs.le]
  have hB0 := one_pos.trans_le h1
  have hp := prod_max_le (w := d.width k') hs hθ hc' (sqrt_nonneg _) hB0 hB
  set ς : Place (EN k) → ℝ := fun v => max (B * θ / (s * |v c|)) (d.width k')
  have key := term_le (ς := ς) hs hθ hc' fun v =>
    le_max_of_le_left (by gcongr; exact le_mul_of_one_le_left hθ.le h1)
  set m : ℝ := mean fun v : Place (EN k) => v c ^ 2 / (s * θ) ^ 2 with hm
  calc _ ≤ ∑' ξ, .ofReal (exp (-π * m)) * (h.law ξ * ∑' z : ON k, .ofReal (gam ς fun v => v (d.t ξ - z / c))) := by
        refine ENNReal.tsum_le_tsum fun ξ => ?_
        rw [mul_left_comm, ← ENNReal.tsum_mul_left (a := .ofReal _)]
        gcongr with z
        exact key _ z
    _ ≤ .ofReal (exp (-π * m)) * .ofReal (3 / 2 * 2 ^ 2 ^ k * (∏ v : Place (EN k), |v c|) * ∏ v, ς v) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact h.meanValue hH c.2 hc' fun v => le_max_right _ _
    _ ≤ _ := by
        have hm0 : 0 ≤ m := mean_nonneg fun v => by positivity
        have e : (mean fun v : Place (EN k) => (0 + v c) ^ 2 / (√2 * s * θ) ^ 2) = 1 / 2 * m := by
          rw [hm, ← mean_mul_left]
          congr 1 with v
          rw [mul_assoc, mul_pow (√2), sq_sqrt zero_le_two]
          ring
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), gam, e, mul_assoc 2 B,
          mul_div_assoc 2, mul_pow 2, mul_assoc _ (∏ v : Place (EN k), |v c|)]
        refine ENNReal.ofReal_le_ofReal ?_
        have half_pi_le : π / 2 ≤ π - 1 / 2 := by linarith [pi_gt_three]
        calc _ ≤ exp (-π * m) * (3 / 2 * 2 ^ 2 ^ k * ((B * θ / s) ^ 2 ^ k * exp (m / 2))) := by gcongr
          _ = 3 / 2 * (2 ^ 2 ^ k * (B * θ / s) ^ 2 ^ k) * exp (-((π - 1 / 2) * m)) := by
              rw [show -((π - 1 / 2) * m) = -π * m + m / 2 by ring, exp_add]
              ring
          _ ≤ 3 / 2 * (2 ^ 2 ^ k * (B * θ / s) ^ 2 ^ k) * exp (-(π / 2 * m)) := by gcongr
          _ = _ := by congr 2; ring

/-- PAPER. Lemma 22.9, with `C = 68`. -/
theorem Pair.Valid.count [M.Full] (h : d.Valid M) {k' : ℝ} {H : Metric (EN k) ι} (hH : d.NoLine M k' H) {ϰ : ℝ}
    (hϰ : 0 ≤ ϰ) :
    (dualModLaw M.carrierModule (.ofE d.Φ h.Φ_pos) 0).prob {ξ | h.HasLine ϰ ξ} ≤
      (68 * exp (-2 * ϰ) * max 1 (√(2 ^ k) * d.r * d.width k')) ^ 2 ^ k := by
  change h.law.prob _ ≤ _
  set B := max 1 (√(2 ^ k) * d.r * d.width k')
  have hB : 1 ≤ B := le_max_left _ _
  have one_lt : 1 < d.r := one_lt_two.trans_le h.two_le_r
  have hr : (0 : ℝ) < d.r := Rat.cast_pos.2 h.r_pos
  rcases Set.eq_empty_or_nonempty {ξ : dualModule M.carrierModule | h.HasLine ϰ ξ} with e | ⟨ξ₀, ℓ₀, hℓ₀, hd₀⟩
  · rw [e, PMF.pr_empty]
    positivity
  set θ := 2 * (√2 * exp (-ϰ)) with hθ
  have θ_sq : θ ^ 2 = 8 * exp (-2 * ϰ) := by logs [θ]
  have exp_le_r : exp (2 * ϰ) ≤ d.r := exp_le hℓ₀ hd₀ one_lt hϰ
  have hς : 1 ≤ √2 * √d.r * θ := by logs
  have const_le : (3 / 2 * 2 ^ (11 / 2 : ℝ) : ℝ) ≤ 68 := by logs
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), PMF.ofReal_pr, PMF.toOuterMeasure_apply]
  calc _ ≤ ∑' ξ, ∑' c, h.law ξ * ∑' z₁, term d.r θ (d.t ξ) c z₁ := by
        refine ENNReal.tsum_le_tsum fun ξ => Set.indicator_apply_le' (fun ⟨ℓ, hℓ, hd⟩ => ?_) fun _ => zero_le
        rw [ENNReal.tsum_mul_left]
        exact le_mul_of_one_le_right zero_le (one_le_tsum_term hℓ hd one_lt hϰ)
    _ ≤ .ofReal (3 / 2 * (2 * B * θ / √d.r) ^ 2 ^ k) * .ofReal ((2 * (√2 * √d.r * θ)) ^ 2 ^ k) := by
        rw [ENNReal.tsum_comm]
        refine (ENNReal.tsum_le_tsum (tsum_term_le h hH (by positivity) hB (le_max_right _ _))).trans ?_
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact tsum_gam_le hς fun _ => 0
    _ = .ofReal (3 / 2 * (2 ^ (11 / 2 : ℝ) * B * exp (-2 * ϰ)) ^ 2 ^ k) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_pow]
        congr 3
        logs
    _ ≤ .ofReal ((3 / 2 * (2 ^ (11 / 2 : ℝ) * B * exp (-2 * ϰ))) ^ 2 ^ k) := by
        rw [mul_pow (3 / 2)]
        gcongr
        exact le_self_pow₀ (by norm_num) (by positivity)
    _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc, mul_right_comm]
        gcongr

end QL.Descent
