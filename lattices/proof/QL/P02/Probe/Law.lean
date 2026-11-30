/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Probe.Steps
public import QL.Num.Real.LogNear
import QL.P02.Haar.Hom
import QL.P02.Probe.Walk
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
public import QL.LinAlg.Matrix.Inverse
import QL.Lattice.Gauss.Tail.Basic

/-! # Paper 2, Section 14.2: the distribution of the query -/

public section

namespace QL.P02.Rand

open Euclid Real Submodule Matrix End
open scoped Matrix.Norms.L2Operator Pointwise

/-! ## Proof of Theorem 14.4: tools, the event, the inequality (14.1) -/

section
variable {n : ℕ} {B B' U₁ V : QMat n} {H H' : IMat n} {s : ℚ} {σ : ℝ} {U : RMat n}

/-- Completing the square. -/
theorem Law.gaussianWeight_mul_gaussianWeight {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (e : c ^ 2 = a ^ 2 + b ^ 2) (z u o : F) :
    gaussianWeight a (z - o) * gaussianWeight b (u - z) =
      gaussianWeight c (u - o) * gaussianWeight (a * b / c) (z - (u - (b / c) ^ 2 • (u - o))) := by
  have c_ne : c ^ 2 ≠ 0 := by rw [e]; positivity
  have weight : a ^ 2 / c ^ 2 = 1 - (b / c) ^ 2 := by rw [div_pow, one_sub_div c_ne, e, add_sub_cancel_right]
  have := gaussianWeight_mul_gaussianWeight_sub ha.ne' hb.ne' e (z - o) (u - o)
  rw [sub_sub_sub_cancel_right, weight] at this
  exact this.trans (by congr 2; module)

/-- A factor in `[1 - δ, 1 + δ]`, on the logarithmic scale. -/
private theorem logNear_of_mem {x y δ : ℝ} (h : x ∈ Set.Icc (y * (1 - δ)) (y * (1 + δ))) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (hy : 0 ≤ y) : LogNear (δ * (1 + δ)) x y :=
  .of_relative (by grw [abs_of_nonneg hy, abs_le]; constructor <;> linarith [h.1, h.2]) h0 h1

/-- The converse. -/
private theorem mem_of_logNear {d x y δ : ℝ} (h : LogNear d x y) (hy : 0 ≤ y) (hd : d ≤ 1) (le : d + d ^ 2 ≤ δ) :
    x ∈ Set.Icc (y * (1 - δ)) (y * (1 + δ)) := by
  have upper := le_of_abs_le (abs_exp_sub_one_sub_id_le ((abs_of_nonneg h.exponent_nonneg).trans_le hd))
  refine ⟨le_trans ?_ h.ge, h.le.trans ?_⟩ <;> rw [mul_comm] <;> gcongr
  · linarith [add_one_le_exp (-d), sq_nonneg d]
  · linarith

section
variable {r r' t : ℝ} (hr : 0 < r) (hr' : 0 < r') (e : r' ^ 2 = r ^ 2 + t ^ 2)
include hr hr' e

/-- `(r/r')^N ≥ 1 - N t²/r²` -/
private theorem ratio_pow_mem (N : ℕ) (small : t ^ 2 / r ^ 2 ≤ 1) :
    (r / r') ^ N ∈ Set.Icc (1 - N * (t ^ 2 / r ^ 2)) 1 := by
  have le : r ≤ r' := le_of_sq_le_sq (by linarith [sq_nonneg t]) hr'.le
  have ratio : 1 - t ^ 2 / r ^ 2 ≤ r / r' :=
    calc 1 - t ^ 2 / r ^ 2 ≤ 1 - t ^ 2 / r' ^ 2 := by gcongr
      _ = (r / r') ^ 2 := by field_simp; linarith
      _ ≤ r / r' := pow_le_of_le_one (by positivity) ((div_le_one hr').2 le) two_ne_zero
  refine ⟨?_, pow_le_one₀ (by positivity) ((div_le_one hr').2 le)⟩
  calc 1 - N * (t ^ 2 / r ^ 2) = 1 + N * -(t ^ 2 / r ^ 2) := by ring
    _ ≤ (1 + -(t ^ 2 / r ^ 2)) ^ N := one_add_mul_le_pow (by linarith) N
    _ ≤ (r / r') ^ N := pow_le_pow_left₀ (by linarith) ratio N

/-- If `‖v‖² ≤ x`, the ratio `ρ_r'(v) / ρ_r(v)` lies between `1` and `exp (π x t²/r⁴)`. -/
private theorem gaussianWeight_div_mem {F : Type} [NormedAddCommGroup F] {v : F} {x : ℝ} (hv : ‖v‖ ^ 2 ≤ x) :
    gaussianWeight r' v / gaussianWeight r v ∈ Set.Icc 1 (exp (π * x * t ^ 2 / r ^ 4)) := by
  have le : r ^ 2 ≤ r' ^ 2 := by linarith [sq_nonneg t]
  have ratio : gaussianWeight r' v / gaussianWeight r v = exp (π * ‖v‖ ^ 2 * t ^ 2 / (r ^ 2 * r' ^ 2)) := by
    rw [gaussianWeight, gaussianWeight, ← exp_sub, show t ^ 2 = r' ^ 2 - r ^ 2 by linarith]
    congr 1
    field_simp
    ring
  rw [ratio, show r ^ 4 = r ^ 2 * r ^ 2 by ring]
  exact ⟨one_le_exp (by positivity), by have := (sq_nonneg _).trans hv; gcongr⟩

end

/-- The mass of the points of `Λ ⊗ ℤ^n` in a set that contains the ball of radius `t n w` around the center: the whole
mass by Fact 2.3 (a), the fraction outside the ball by Fact 2.3 (b). -/
theorem logNear_mass {Λ : Submodule ℤ (Vec (Fin n))} (hΛ : IsFullRankLattice Λ) {w e t : ℝ} (hw : 0 < w)
    (he : e ≤ 1 / 6) (ht : 1 ≤ t) (flat : gaussianMass w⁻¹ ((dual (colLat Λ) : Set (MS n)) \ {0}) ≤ e)
    (tail : 2 * tailFn t ^ (n ^ 2) ≤ e) (c : MS n) {A : Set (MS n)} (hA : ∀ Z ∉ A, t * n * w ≤ ‖Z - c‖) :
    LogNear (6 * e) (∑' Z : colLat Λ, A.indicator (fun Z => gaussianWeight w (Z - c)) Z)
    (w ^ (n ^ 2) / covolume Λ ^ n) := by
  obtain ⟨lattice, rank, -⟩ := colLat_full hΛ
  have e0 : 0 ≤ e := (gaussianMass_nonneg ..).trans flat
  have pos : 0 < covolume Λ := hΛ.isLattice.covol_pos
  have all : Summable fun Z : colLat Λ => gaussianWeight w (Z - c : MS n) := by
    simpa only [sub_eq_add_neg] using summable_rho lattice hw (-c)
  have part : Summable fun Z : colLat Λ => A.indicator (fun Z => gaussianWeight w (Z - c)) Z :=
    all.indicator {Z | Z.1 ∈ A}
  have rest : Summable fun Z : colLat Λ => Aᶜ.indicator (fun Z => gaussianWeight w (Z - c)) Z :=
    all.indicator {Z | Z.1 ∈ Aᶜ}
  set x := w ^ (n ^ 2) / covolume Λ ^ n
  have x_pos : 0 < x := by positivity
  have whole : ∑' Z : colLat Λ, gaussianWeight w (Z - c : MS n) ∈ Set.Icc (x * (1 - e)) (x * (1 + e)) := by
    simpa only [rhoCoset, ← sub_eq_add_neg] using rhoCoset_colLat_mem hΛ hw flat (-c)
  have fraction : ∑' Z : colLat Λ, Aᶜ.indicator (fun Z => gaussianWeight w (Z - c)) Z ≤
      e * ∑' Z : colLat Λ, gaussianWeight w (Z - c : MS n) := by
    have centered : gaussianMass w (colLat Λ : Set (MS n)) ≤ 2 * ∑' Z : colLat Λ, gaussianWeight w (Z - c : MS n) := by
      nlinarith [rhoCoset_zero w (colLat Λ) ▸ (rhoCoset_colLat_mem hΛ hw flat 0).2, whole.1]
    have far := gaussianWeight_tail lattice hw rank.le (t := t) (by linarith [inv_sqrt_two_pi_lt]) (-c)
    rw [Nat.cast_pow, sqrt_sq n.cast_nonneg] at far
    refine le_trans (rest.tsum_le_tsum (fun Z => ?_) (summable_indicator_gaussianWeight lattice hw (-c) _))
      (far.trans ?_)
    · rw [← sub_eq_add_neg]
      exact Set.indicator_apply_le' (fun h => (Set.indicator_of_mem (by exact hA _ h) (gaussianWeight w)).ge)
        fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _
    · grw [centered, ← tail, ← mul_assoc, mul_comm 2]
  have split : ∑' Z : colLat Λ, A.indicator (fun Z => gaussianWeight w (Z - c)) Z +
      ∑' Z : colLat Λ, Aᶜ.indicator (fun Z => gaussianWeight w (Z - c)) Z = ∑' Z : colLat Λ,
        gaussianWeight w (Z - c : MS n) := by
    rw [← part.tsum_add rest]
    exact tsum_congr fun Z => Set.indicator_self_add_compl_apply ..
  have outside : 0 ≤ ∑' Z : colLat Λ, Aᶜ.indicator (fun Z => gaussianWeight w (Z - c)) Z :=
    tsum_nonneg fun Z => Set.indicator_nonneg (fun _ _ => by positivity) _
  rw [show 6 * e = 2 * (3 * e) by ring]
  refine .of_mem ⟨?_, ?_⟩ (by positivity) (by linarith)
  · nlinarith [mul_le_mul_of_nonneg_left whole.2 e0, whole.1, mul_nonneg x_pos.le e0]
  · nlinarith [whole.2, mul_nonneg x_pos.le e0]

/-! ### The event that the query is `ℒ` and `Ũ = σ U` -/

/-- PAPER. P02 Section 14.1, before (14.2), for the outcomes `(S⁻¹ B', Ũ)` of step 3 and `M' = B H' ℤ^n`: the lattice
`Y = S ℒ^*` has the basis `S N⁻¹ = Ũ⁻¹ B'`, so `Ũ Y = M'` and `Ũ ∈ Hom(Y, M)`; and `w̄ ∈ M'`. -/
theorem rounding_spec (hn : 1 ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) (hH : H'.det ≠ 0) {C : QMat n}
    (out : some (C, V) ∈ (rounding (exact n) B s U₁ H').support) :
    let B' := redOf (B * ratM H')
    let N := coords C V
    let H := hnfCols Nᵀ
    C = (dilation n : ℚ)⁻¹ • B' ∧
      ((dilation n : ℚ) • (ratM N)⁻¹ = V⁻¹ * B' ∧ (V⁻¹ * B').det ≠ 0 ∧ yLat H = Common.latticeOf (V⁻¹ * B')) ∧
      linearImage (lin (matR V)) (yLat H) = Common.latticeOf (B * ratM H') ∧
        ofMat (matR V) ∈ homLat (yLat H) (Common.latticeOf B) ∧
      ∀ u, toSpace u ∈ dual (latI H) → toSpace ((dilation n : ℚ) • V *ᵥ u) ∈ Common.latticeOf (B * ratM H') :=
  have rounded := (sound_exact.rounding hn hB hs hH).2 _ out _ rfl
  ⟨rounded.basis, rounded.yLat_eq hB hH, rounded.img_yLat hB hH,
    ofMat_mem_homLat.2 ((rounded.img_yLat hB hH).trans_le (Common.latP_le_latP_iff.2 ⟨H', rfl⟩)),
    fun _ => rounded.smul_mulVec_mem hB hH⟩

theorem rounding_real (hB : B.det ≠ 0) (hs : 0 < s) (hH : H'.det ≠ 0) (hV : V.det ≠ 0)
    (test : 4 * n * gsOf (redOf (B * ratM H')) ≤ sZero n s * dilation n) :
    (rounding (exact n) B s U₁ H').real (some ((dilation n : ℚ)⁻¹ • redOf (B * ratM H'), V)) =
      (colsLaw ((dilation n : ℚ)⁻¹ • redOf (B * ratM H')) (sZero n s) (matR U₁)).real V := by
  have single := real_bind_pure (μ := (exact n).cols ((dilation n : ℚ)⁻¹ • redOf (B * ratM H')) (sZero n s ^ 2) U₁)
    (f := fun U => if U.det = 0 then none else some ((dilation n : ℚ)⁻¹ • redOf (B * ratM H'), U)) V
    (by simp +contextual [hV])
  rw [ite_eq_right hV] at single
  simp only [rounding, exact_step, exact_reduce, exact_draw, exact_failIf, pure_bind, ← apply_ite pure]
  rw [ite_eq_right ((test_iff (det_redOf_ne (det_mul_ratM_ne hB hH)) hs).2 test), single, exact_cols (by positivity)]

theorem stepFour_real {C : QMat n} (hH : Eligible H) (e : dualHnf C V = H) (index : H.det = |(coords C V).det|) :
    (stepFour (exact n) (C, V)).real (some (H, V)) = tent (|(coords C V).det| / dilation n ^ n : ℚ) := by
  have passed := (eligible_iff hH.hnf).1 hH
  rw [index] at passed
  simp only [stepFour, testEligible, exact_step, exact_reduce, exact_draw, pure_bind, show hnfCols _ = H from e, passed,
    and_self, decide_true, ite_true, ← apply_ite pure]
  exact real_keep (tent_mem _) _

/-- The probability, given `U₁`, that step 2 produces `M' = B H' ℤ^n`, step 3 produces `V` and step 4 keeps `ℒ`. -/
@[expose] noncomputable def givenNoise (B : QMat n) (s : ℚ) (H H' : IMat n) (V U₁ : QMat n) : ℝ :=
  if U₁.det ≠ 0 ∧ 0.49 < H'.det / (|U₁.det| / |B.det|) ∧ H'.det / (|U₁.det| / |B.det|) < 2.05 then
    (H'.det : ℝ)⁻¹ ^ n / (4 * Zn n) *
      (colsLaw ((dilation n : ℚ)⁻¹ • redOf (B * ratM H')) (sZero n s) (matR U₁)).real V * tent (H.det / dilation n ^ n)
  else 0

/-- The probability of the event, given `U₁`: step 2 produces `M' = Ũ Y`, step 3 produces `Ũ`, step 4 does not fail. -/
theorem toQuery_real (hn : 1 ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) (hH : Eligible H) (hV : V.det ≠ 0) (hH' :
    IsHermiteForm H')
    (image : linearImage (lin (matR V)) (yLat H) = Common.latticeOf (B * ratM H'))
    (test : 4 * n * gsOf (redOf (B * ratM H')) ≤ sZero n s * dilation n) :
    (toQuery (exact n) B s U₁).real (some (H, V)) = givenNoise B s H H' V U₁ := by
  have same {H''} (hH'' : IsHermiteForm H'') (e : Common.latticeOf (B * ratM H'') = Common.latticeOf (B * ratM H')) :
      H'' = H' :=
    hH''.eq_of_latM hH' (det_matR_ne hB) (by simpa only [lat_eq_latM, Matrix.map_mul, map_intCast_map] using e)
  have hB' : (B * ratM H').det ≠ 0 := det_mul_ratM_ne hB hH'.det_ne_zero
  have hC : ((dilation n : ℚ)⁻¹ • redOf (B * ratM H')).det ≠ 0 := det_smul_ne (det_redOf_ne hB')
  obtain ⟨le, query⟩ := dualHnf_eq hC hV hH.hnf (img_yLat_eq_iff.1 (image.trans (lat_redOf hB').symm))
  rw [givenNoise, toQuery, real_orFail ((dilation n : ℚ)⁻¹ • redOf (B * ratM H'), V) fun x hx hq => ?_,
    stepFour_real hH query (query ▸ (dualHnf_spec hC hV le).2.2.2), ← (dualHnf_spec hC hV le).2.2.2, query,
    toRound, exact_step, pure_bind, exact_failIf]
  · by_cases zero : U₁.det = 0
    · rw [ite_eq_left zero, ite_eq_right fun h => h.1 zero, PMF.real_eq_zero, zero_mul]
      exact fun h => nomatch (PMF.mem_support_pure_iff ..).1 h
    have hm : 0 < |U₁.det| / |B.det| := by positivity
    rw [ite_eq_right zero, real_orFail H' fun H'' hH'' hx => ?_, rounding_real hB hs hH'.det_ne_zero hV test,
      sparsify_real hn (by positivity) hH']
    · simp [zero]
    · have hermite : IsHermiteForm H'' := isHermite_of_mem_support hm hH''
      have basis : redOf (B * ratM H') = redOf (B * ratM H'') := smul_right_injective _ (by positivity)
        ((sound_exact.rounding hn hB hs hermite.det_ne_zero).2 _ hx _ rfl).basis
      exact same hermite (by rw [← lat_redOf (det_mul_ratM_ne hB hermite.det_ne_zero), ← basis, lat_redOf hB'])
  · obtain ⟨H'', hermite, rounded⟩ := (sound_exact.toRound hn hB hs).2 _ hx x rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((sound_exact.stepFour hB hermite.det_ne_zero rounded).2 _ hq _ rfl).1
    obtain rfl := same hermite ((rounded.img_yLat hB hermite.det_ne_zero).symm.trans image)
    exact Prod.ext rounded.basis rfl

/-- What the proof uses of an eligible lattice, whichever LLL-reduced bases the test reads. -/
structure Queryable (H : IMat n) : Prop where
  hnf : IsHermiteForm H
  range : InRange H
  dual : successiveMinimum (dual (latI H)) n ≤ √n * (2 ^ n / dilation n)

theorem Queryable.of_reduces (hn : 1 ≤ n) (hnf : IsHermiteForm H) (range : InRange H) {R : QMat n}
    (h : Reduces R (ratM H)⁻¹ᵀ) (short : gsOf R ≤ 2 ^ n / dilation n) : Queryable H := by
  have basis : (ratM H)⁻¹ᵀ.det ≠ 0 := by simpa using det_ratM_ne hnf.det_ne_zero
  refine ⟨hnf, range, lam_le_of_latM_le hn (det_matR_ne (h.det_ne basis)) ?_ fun j =>
    (h.norm_col_le j).trans (mul_le_mul_of_nonneg_left short (sqrt_nonneg _))⟩
  rw [← lat_eq_latM, h.lat, ← dual_latI hnf.det_ne_zero]

theorem Eligible.queryable (hn : 1 ≤ n) (h : Eligible H) : Queryable H :=
  .of_reduces hn h.hnf h.range (reduces_redOf (by simpa using det_ratM_ne h.hnf.det_ne_zero)) h.dual

section
variable (h : ProbeInput B s σ) (hH : Queryable H) (near : ‖U - 1‖ ≤ 0.9)
include h hH near

/-- The matrix `Ũ = σ U` is rational, and `M' = Ũ Y` is a sublattice `B H' ℤ^n` of `M`. -/
theorem exists_image (hU : ofMat U ∈ homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) : ∃ (V : QMat n) (H' : IMat n),
    matR V = σ • U ∧ IsHermiteForm H' ∧ linearImage (lin (σ • U)) (yLat H) = Common.latticeOf (B * ratM H') := by
  have hσ : 0 < σ := h.sigma_pos
  have hd : (σ • U).det ≠ 0 := by simp [hσ.ne', det_ne_zero_of_near_one near (by norm_num)]
  have le : linearImage (lin (σ • U)) (yLat H) ≤ Common.latticeOf B := by
    rintro _ ⟨y, hy, rfl⟩
    have mem : evalAt (ofMat U) y ∈ σ⁻¹ • Common.latticeOf B := hU y hy
    rwa [mem_smul_iff (inv_ne_zero hσ.ne'), inv_inv, evalAt_ofMat, ← LinearMap.smul_apply,
      ← map_smul] at mem
  have basis : yLat H = Common.latticeOf ((dilation n : ℚ) • (ratM H)⁻¹ᵀ) := by
    rw [lat_smul, ← dual_latI hH.hnf.det_ne_zero, Rat.cast_natCast]
  have unit : ((dilation n : ℚ) • (ratM H)⁻¹ᵀ).det ≠ 0 := by simp [det_ratM_ne hH.hnf.det_ne_zero, dilation]
  rw [basis, lat_eq_latM, ← latM_mul] at le ⊢
  obtain ⟨N, e⟩ := (latM_le_iff (A := matR B)).1 le
  have hN : N.det ≠ 0 :=
    fun z => mul_ne_zero hd (det_matR_ne unit) (by rw [← det_mul, e, det_mul, det_map_ringHom _ N, z, map_zero,
      mul_zero])
  refine ⟨B * ratM N * ((dilation n : ℚ) • (ratM H)⁻¹ᵀ)⁻¹, hnfCols N, ?_, (hnfCols_spec hN).1, ?_⟩
  · rw [matR, Matrix.map_mul, Matrix.map_mul, map_intCast_map, ← matR, ← realM, ← e, ← inv_map_ringHom,
      mul_nonsing_inv_cancel_right _ _ (det_matR_ne unit).isUnit]
  · rw [e, lat_mul, lat_ratM, (hnfCols_spec hN).2.1, latM_mul]

/-- Proof of Theorem 14.4: the inequality (14.1) holds. -/
theorem gs_le (hH' : H'.det ≠ 0) (image : linearImage (lin (σ • U)) (yLat H) = Common.latticeOf (B * ratM H'))
    (reduced : Reduces B' (B * ratM H')) : 4 * n * gsOf B' ≤ sZero n s * dilation n := by
  have hn : 1 ≤ n := h.one_le
  have hσ : 0 < σ := h.sigma_pos
  have hB' : (B * ratM H').det ≠ 0 := det_mul_ratM_ne h.det_ne hH'
  have hU := det_ne_zero_of_near_one near (by norm_num)
  have full := (full_latI hH.hnf.det_ne_zero).dual
  have injective : Function.Injective (lin (σ • U)) := lin_injective (by simp [hσ.ne', hU])
  have minimum : successiveMinimum (Common.latticeOf (B * ratM H')) n ≤ 2 * σ * √n * 2 ^ n :=
    calc _ ≤ ‖σ • U‖ * (dilation n * successiveMinimum (dual (latI H)) n) := by
          rw [← image, ← Nat.abs_cast (R := ℝ) (dilation n), ← lam_smul full.isLattice]
          exact lam_map_le (full_yLat hH.hnf.det_ne_zero).isLattice
            (LinearMap.ker_eq_bot.2 injective ▸ disjoint_bot_right)
            (norm_nonneg _) (fun x _ => norm_lin_le (σ • U) x) n
      _ ≤ 2 * σ * √n * 2 ^ n := by
          grw [hH.dual, norm_smul, norm_of_nonneg hσ.le, norm_le_of_near_one near]
          logs
  calc 4 * n * gsOf B' ≤ 4 * n * (√2 ^ (n - 1) * successiveMinimum (Common.latticeOf (B * ratM H')) n) := by
        grw [reduced.gsOf_le hn hB']
    _ ≤ 2 ^ (3 * n) * σ := by
        grw [minimum, sqrt_two_pow_le (n.sub_le 1), sqrt_natCast_le]
        logs [large_real h.large]
    _ ≤ 2 ^ (5 * n) * s := by logs [h.le']
    _ = _ := by logs [sZero, dilation, h.pos]

end

/-- If `U₁` is close to `Ũ`, then `|det U₁| / |det Ũ|` lies in `[e^(-0.002), e^0.002]`, as `‖Ũ⁻¹‖ ≤ 10/σ`. -/
theorem logNear_det (hn : 1 ≤ n) (hσ : 0 < σ) (near : ‖U - 1‖ ≤ 0.9) {Z : RMat n}
    (close : frob (Z - σ • U) ≤ σ / (10 ^ 4 * n)) : LogNear 0.002 |Z.det| |(σ • U).det| := by
  have hd : (σ • U).det ≠ 0 := by simp [hσ.ne', det_ne_zero_of_near_one near (by norm_num)]
  have small : 1 / (10 ^ 3 * (n : ℝ)) ≤ 1 / 2 := by logs
  have inverse : ‖(σ • U)⁻¹‖ ≤ 10 / σ := by
    grw [Matrix.inv_smul_of_ne hσ.ne', norm_smul, norm_of_nonneg (by positivity),
      norm_inv_le_of_near_one near (by norm_num)]
    exact le_of_eq (by field_simp; norm_num)
  have ratio : ‖(σ • U)⁻¹ * Z - 1‖ ≤ 1 / (10 ^ 3 * n) := by
    grw [← nonsing_inv_mul _ hd.isUnit, ← Matrix.mul_sub, norm_mul_le, inverse, l2_opNorm_le_frob, close]
    exact le_of_eq (by field_simp)
  have lower := le_abs_det_of_near_one ratio (by linarith)
  have upper := abs_det_le_of_near_one ratio
  rw [Fintype.card_fin, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', abs_mul, abs_inv] at lower upper
  have total : n * (1 / (10 ^ 3 * (n : ℝ))) = 0.001 := by field_simp; norm_num
  have low := exp_le_one_sub_pow (by positivity) small n
  have up := one_add_pow_le_exp (x := 1 / (10 ^ 3 * (n : ℝ))) (neg_one_lt_zero.le.trans (by positivity)) n
  rw [total] at low up
  refine .of_bounds ((le_inv_mul_iff₀' (abs_pos.2 hd)).1 (le_trans ?_ lower))
    ((inv_mul_le_iff₀' (abs_pos.2 hd)).1 (upper.trans ?_))
  · exact le_trans (by norm_num) low
  · exact up.trans (exp_le_exp.2 (by norm_num))

end

/-! ## Proof of Theorem 14.4: the sum over `U₁`, the comparison of `r'` with `r` -/

variable {n : ℕ} {B V : QMat n} {H H' : IMat n} {s : ℚ} {σ : ℝ} {U : RMat n}

/-- The matrices `U₁` that pass steps 1 and 2: `0.49 < m'/m₀ < 2.05`. -/
private def passes (B : QMat n) (H' : IMat n) : Set (MS n) := {Z | Z.mat.det ≠ 0 ∧
  0.49 < H'.det / (|Z.mat.det| / |(B.det : ℝ)|) ∧ H'.det / (|Z.mat.det| / |(B.det : ℝ)|) < 2.05}

private theorem toMS_mem_passes {U₁ : QMat n} : toMS U₁ ∈ passes B H' ↔
    U₁.det ≠ 0 ∧ 0.49 < H'.det / (|U₁.det| / |B.det|) ∧ H'.det / (|U₁.det| / |B.det|) < 2.05 := by
  rw [passes, Set.mem_ofPred_eq, toMS, mat_ofMat, det_map_ringHom]
  generalize H'.det = x, U₁.det = y, B.det = z
  simp only [← Rat.cast_lt (K := ℝ)]
  push_cast
  norm_num

/-- The term `ρ_(rσ)(U₁ - σ Id) ρ_s₀(Ũ - U₁)` for `U₁ = Z`, if `Z` passes. -/
private noncomputable def term (B : QMat n) (H' : IMat n) (s : ℚ) (σ : ℝ) (U : RMat n) : MS n → ℝ :=
  (passes B H').indicator fun Z =>
    gaussianWeight (rW n * σ) (Z - ofMat (σ • 1)) * gaussianWeight (sZero n s) (ofMat (σ • U) - Z)

/-- The relative error in the displayed expression and in the comparison of `r'` with `r`. -/
private noncomputable abbrev err (n : ℕ) : ℝ := 2⁻¹ ^ (17 * n)

/-- The relative error of the normalizing constants. -/
private noncomputable abbrev fine (n : ℕ) : ℝ := exp (-30 * n ^ 2)

private theorem err_le (hn : nZero ≤ n) : err n ≤ 10⁻¹ ^ 30 := inv_pow_le_of_large hn (by omega)

private theorem exp_le_fine (hn : nZero ≤ n) : exp (-4 ^ n) ≤ fine n :=
  exp_le_exp.2 (by logs [large_real hn, 30 * (n : ℝ) ^ 2 ≤ 4 ^ n])

private theorem fine_le_err (hn : nZero ≤ n) : 20 * fine n ≤ err n := by
  logs [err, fine, large_real hn, 18 * (n : ℝ) ≤ n ^ 2]

/-! ### The widths `r σ`, `s₀` and `h₀` -/

section
variable (h : ProbeInput B s σ)
include h

private theorem ratio_le : (sZero n s : ℝ) ^ 2 / (rW n * σ) ^ 2 ≤ 100 * n * 2⁻¹ ^ (18 * n) := by
  grw [h.sZero_le, mul_pow, mul_pow, rW_sq, ← pow_mul, show 9 * n * 2 = 18 * n by ring]
  exact le_of_eq (by field_simp)

private theorem shift_le :
    2 ^ (8 * n) * sZero n s + (sZero n s : ℝ) ^ 2 / (rW n * σ) ^ 2 * (n * σ) ≤ σ / (10 ^ 4 * n) := by
  grw [ratio_le h, h.sZero_le]
  logs [large_real h.large]

/-- `r' ∈ [1, 2] · r`, for `c = r' σ` -/
private theorem width_mem {c : ℝ} (c0 : 0 < c) (ec : c ^ 2 = (rW n * σ) ^ 2 + (sZero n s : ℝ) ^ 2) :
    rW n * σ ≤ c ∧ c ≤ 2 * (rW n * σ) := by
  have narrow : (sZero n s : ℝ) ^ 2 ≤ (rW n * σ) ^ 2 :=
    (div_le_one (by positivity)).1 ((ratio_le h).trans (by logs [large_real h.large]))
  exact ⟨le_of_sq_le_sq (by linarith [sq_nonneg (sZero n s : ℝ)]) c0.le,
    le_of_sq_le_sq (by linarith [sq_nonneg (rW n * σ)]) (by positivity)⟩

end

private theorem norm_sub_le_sqrt (hσ : 0 < σ) (near : ‖U - 1‖ ≤ 0.9) : ‖ofMat (σ • U) - ofMat (σ • 1)‖ ≤ √n * σ := by
  grw [← ofMat_sub, ← smul_sub, norm_ofMat, frob_smul, abs_of_pos hσ, frob_le_opNorm, near]
  logs

section
variable {Y : Submodule ℤ (Vec (Fin n))} (hY : IsFullRankLattice Y) (hU : U.det ≠ 0) (hB : B.det ≠ 0)
  (hH' : IsHermiteForm H') (image : linearImage (lin U) Y = Common.latticeOf (B * ratM H'))
include hY hU hB hH' image

/-- `|det Ũ| det Y = m' det M` if `Ũ Y = M'`, where `M' = B H' ℤ^n` has index `m' = det H'` in `M = B ℤ^n`. -/
theorem abs_det_mul_covol : |U.det| * covolume Y = |(B.det : ℝ)| * H'.det := by
  rw [← (hY.linearImage_lin hU).2, image, covol_lat (det_mul_ratM_ne hB hH'.det_ne_zero), det_mul,
    det_map_ringHom, eq_intCast,
    Rat.cast_mul, abs_mul, Rat.cast_intCast, abs_of_pos hH'.det_cast_pos]

omit hY hU hB hH' image in
/-- PAPER. P02 Section 14.1, second sentence: `det Y ∈ (1/2, 2)` if and only if the index of `M' = Ũ Y` is within a
factor `2` of `|det Ũ| / det M`. -/
theorem covol_mem_iff_index (hY : IsFullRankLattice Y) (hU : U.det ≠ 0) (hB : B.det ≠ 0) (hH' : IsHermiteForm H')
    (image : linearImage (lin U) Y = Common.latticeOf (B * ratM H')) : covolume Y ∈ Set.Ioo (1 / 2 : ℝ) 2 ↔
    (H'.det : ℝ) ∈ Set.Ioo (1 / 2 * (|U.det| / |(B.det : ℝ)|)) (2 * (|U.det| / |(B.det : ℝ)|)) := by
  have pos : 0 < |U.det| / |(B.det : ℝ)| := by positivity
  have index : (H'.det : ℝ) = covolume Y * (|U.det| / |(B.det : ℝ)|) := by
    rw [← mul_div_assoc, mul_comm, abs_det_mul_covol hY hU hB hH' image, mul_div_cancel_left₀ _ (by positivity)]
  rw [index, Set.mem_Ioo, Set.mem_Ioo, mul_lt_mul_iff_left₀ pos, mul_lt_mul_iff_left₀ pos]

end

/-- The query `ℒ`, the matrix `Ũ = σ U` and the sublattice `M' = Ũ Y = B H' ℤ^n`. -/
structure Target (B : QMat n) (s : ℚ) (σ : ℝ) (H H' : IMat n) (U : RMat n) : Prop extends ProbeInput B s σ where
  eligible : Queryable H
  near : ‖U - 1‖ ≤ 0.9
  hermite : IsHermiteForm H'
  image : linearImage (lin (σ • U)) (yLat H) = Common.latticeOf (B * ratM H')

section
variable (h : Target B s σ H H' U)
include h

theorem Target.det_ne_of_eq (hV : matR V = σ • U) : V.det ≠ 0 := by
  rw [← det_map_ne_zero (f := Rat.castHom ℝ) Rat.cast_injective, ← matR, hV]
  simp [h.sigma_pos.ne', det_ne_zero_of_near_one h.near (by norm_num)]

/-- The inequality (14.1) for every LLL-reduced basis of `M'`. -/
theorem Target.gs_le {B' : QMat n} (reduced : Reduces B' (B * ratM H')) : 4 * n * gsOf B' ≤ sZero n s * dilation n :=
  Rand.gs_le h.toProbeInput h.eligible h.near h.hermite.det_ne_zero h.image reduced

/-- The probability as a sum over `U₁ ∈ h₀ ℤ^(n × n)`, with the normalizing constants of steps 1 and 3. -/
private theorem reach_eq_tsum (hV : matR V = σ • U) :
    (noiseLaw n s σ).expectation (givenNoise B s H H' V) =
      (H'.det : ℝ)⁻¹ ^ n / (4 * Zn n) * tent (H.det / dilation n ^ n) *
      ((rhoCoset (rW n * σ) (gridLat n s) (-ofMat (σ • 1)))⁻¹ * ∑' Z : gridLat n s, term B H' s σ U Z *
        (rhoCoset (sZero n s) (colLat (Common.latticeOf ((dilation n : ℚ)⁻¹ • redOf (B * ratM H')))) (-Z))⁻¹) := by
  classical
  have hn : 1 ≤ n := h.one_le
  have hs : 0 < s := h.pos
  have hσ : 0 < σ := h.sigma_pos
  have hB' : (B * ratM H').det ≠ 0 := det_mul_ratM_ne h.det_ne h.hermite.det_ne_zero
  have hC : ((dilation n : ℚ)⁻¹ • redOf (B * ratM H')).det ≠ 0 := det_smul_ne (det_redOf_ne hB')
  have ne := h.det_ne_of_eq hV
  have mem : Common.latticeOf V ≤ Common.latticeOf ((dilation n : ℚ)⁻¹ • redOf (B * ratM H')) :=
    (dualHnf_eq hC ne h.eligible.hnf (img_yLat_eq_iff.1 (hV ▸ h.image.trans (lat_redOf hB').symm))).1
  rw [PMF.expectation, ← tsum_colLat _ fun Z => term B H' s σ U Z * (rhoCoset _ _ (-Z))⁻¹, ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun U₁ => ?_
  rw [givenNoise, noiseLaw, colsLaw_real (det_grid_ne (by positivity)) (by positivity), colsLaw_real hC (by positivity),
    Set.indicator_of_mem (toMS_mem_colLat.2 mem)]
  simp only [term, Set.indicator_apply, toMS_mem_passes]
  split_ifs
  · simp only [toMS, hV]
    ring
  all_goals simp

/-- `|det Ũ| det Y = det M'` -/
private theorem abs_det_mul : |(σ • U).det| * (dilation n ^ n / H.det) = |(B.det : ℝ)| * H'.det := by
  have ne : (σ • U).det ≠ 0 := by simp [h.sigma_pos.ne', det_ne_zero_of_near_one h.near (by norm_num)]
  exact covol_yLat h.eligible.hnf ▸ abs_det_mul_covol (full_yLat h.eligible.hnf.det_ne_zero) ne h.det_ne
    h.hermite h.image

/-- The matrices `U₁` that are close to `Ũ` pass: `m'/m₀` lies in `(0.49, 2.05)`. -/
private theorem mem_passes {Z : MS n} (close : ‖Z - ofMat (σ • U)‖ ≤ σ / (10 ^ 4 * n)) : Z ∈ passes B H' := by
  have pos : 0 < |(σ • U).det| := by simp [h.sigma_pos.ne', det_ne_zero_of_near_one h.near (by norm_num)]
  have ratio : LogNear 0.002 |Z.mat.det| |(σ • U).det| :=
    logNear_det h.one_le h.sigma_pos h.near (by rwa [← norm_ofMat])
  obtain ⟨lower, upper⟩ := covol_yLat_mem h.eligible.hnf h.eligible.range
  have below : 0.998 ≤ exp (-0.002 : ℝ) := by interval
  have above : exp (0.002 : ℝ) ≤ 1.004 := by interval
  have index : H'.det / (|Z.mat.det| / |(B.det : ℝ)|) = |(σ • U).det| * covolume (yLat H) / |Z.mat.det| := by
    rw [covol_yLat h.eligible.hnf, abs_det_mul h, div_div_eq_mul_div, mul_comm]
  rw [passes, Set.mem_ofPred_eq, index, lt_div_iff₀ (ratio.pos pos), div_lt_iff₀ (ratio.pos pos)]
  exact ⟨abs_pos.1 (ratio.pos pos), by nlinarith [ratio.le], by nlinarith [ratio.ge]⟩

/-- The matrices `U₁` with `‖U₁ - Ũ‖_F > 10⁻⁴ σ/n` satisfy `‖U₁ - Ū‖_F ≥ 2^(8n) r''`. -/
private theorem le_norm_of_far {c w : ℝ} (ac : rW n * σ ≤ c) (hw : w ≤ sZero n s) {Z : MS n}
    (far : σ / (10 ^ 4 * n) < ‖Z - ofMat (σ • U)‖) :
    2 ^ (8 * n) * w ≤ ‖Z - (ofMat (σ • U) - (sZero n s / c) ^ 2 • (ofMat (σ • U) - ofMat (σ • 1)))‖ := by
  have hn : 1 ≤ n := h.one_le
  have hσ : 0 < σ := h.sigma_pos
  have short : ‖ofMat (σ • U) - ofMat (σ • 1)‖ ≤ n * σ := by grw [norm_sub_le_sqrt hσ h.near, sqrt_natCast_le]
  generalize ofMat (σ • U) - ofMat (σ • 1) = v at short ⊢
  have triangle := norm_sub_le (Z - (ofMat (σ • U) - (sZero n s / c) ^ 2 • v)) ((sZero n s / c) ^ 2 • v)
  rw [sub_sub, sub_add_cancel, norm_smul, norm_of_nonneg (sq_nonneg _)] at triangle
  have shift : (sZero n s / c) ^ 2 * ‖v‖ ≤ (sZero n s : ℝ) ^ 2 / (rW n * σ) ^ 2 * (n * σ) := by
    rw [div_pow]
    gcongr
  linarith [shift_le h.toProbeInput, mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ 2 ^ (8 * n))]

/-- The normalizing constant in step 1. -/
private theorem noise_mem : rhoCoset (rW n * σ) (gridLat n s) (-ofMat (σ • 1)) ∈
    Set.Icc ((rW n * σ / hZero n s) ^ (n ^ 2) * (1 - fine n)) ((rW n * σ / hZero n s) ^ (n ^ 2) * (1 + fine n)) := by
  have input := h.toProbeInput
  have mass := rhoCoset_colLat_mem (full_ratLat (det_grid_ne (show 0 < hZero n s by positivity))) (by positivity)
    ((div_one (rW n * σ) ▸ h.flat_noise one_pos one_le_two).trans (exp_le_fine h.large)) (-ofMat (σ • 1))
  rwa [covol_grid (by positivity), ← pow_mul, ← sq, ← div_pow] at mass

/-- The normalizing constants in step 3, by (14.5). -/
private theorem round_mem (Z : MS n) :
    let c := ((sZero n s : ℝ) * dilation n) ^ (n ^ 2) / (H'.det * |(B.det : ℝ)|) ^ n
    rhoCoset (sZero n s) (colLat (Common.latticeOf ((dilation n : ℚ)⁻¹ • redOf (B * ratM H')))) Z ∈
      Set.Icc (c * (1 - fine n)) (c * (1 + fine n)) := by
  have hs : 0 < s := h.pos
  have hB' : (B * ratM H').det ≠ 0 := det_mul_ratM_ne h.det_ne h.hermite.det_ne_zero
  have pos : (0 : ℝ) < H'.det := h.hermite.det_cast_pos
  have flat := flat_round_le h.large (det_redOf_ne hB') hs (h.gs_le (reduces_redOf hB'))
  have mass := rhoCoset_colLat_mem (full_ratLat (det_smul_ne (det_redOf_ne hB'))) (by positivity) flat Z
  have vol : covolume (Common.latticeOf ((dilation n : ℚ)⁻¹ • redOf (B * ratM H'))) =
      (dilation n : ℝ)⁻¹ ^ n * (|(B.det : ℝ)| * H'.det) := by
    rw [lat_smul, lat_redOf hB',
      (full_ratLat hB').covol_smul_fin (by positivity), covol_lat hB', det_mul, det_map_ringHom, eq_intCast,
      Rat.cast_mul, abs_mul, Rat.cast_intCast, abs_of_pos pos, Rat.cast_inv, Rat.cast_natCast]
  rw [vol] at mass
  have constant : (sZero n s : ℝ) ^ (n ^ 2) / ((dilation n : ℝ)⁻¹ ^ n * (|(B.det : ℝ)| * H'.det)) ^ n =
      (sZero n s * dilation n) ^ (n ^ 2) / (H'.det * |(B.det : ℝ)|) ^ n := by
    rw [sq n, pow_mul, pow_mul, ← div_pow, ← div_pow, mul_pow, inv_pow]
    congr 1
    field_simp
  rwa [constant] at mass

/-- The first displayed expression. -/
private theorem reach_mem_sum (hV : matR V = σ • U) (summable : Summable fun Z : gridLat n s => term B H' s σ U Z) :
    let x := (H'.det : ℝ)⁻¹ ^ n / (4 * Zn n) * tent (H.det / dilation n ^ n) *
      ((H'.det * |(B.det : ℝ)|) ^ n / (sZero n s * dilation n) ^ (n ^ 2)) * (hZero n s / (rW n * σ)) ^ (n ^ 2) *
      ∑' Z : gridLat n s, term B H' s σ U Z
    (noiseLaw n s σ).expectation (givenNoise B s H H' V) ∈ Set.Icc (x * (1 - 3 * fine n)) (x * (1 + 3 * fine n)) := by
  intro x
  have input := h.toProbeInput
  have index : (0 : ℝ) < H'.det := h.hermite.det_cast_pos
  have hB := h.det_ne
  have weight := (tent_mem (H.det / dilation n ^ n)).1
  have pos : 0 < fine n := exp_pos _
  have small : fine n ≤ 10⁻¹ ^ 30 := by linarith [err_le h.large, fine_le_err h.large]
  have nonneg (Z : MS n) : 0 ≤ term B H' s σ U Z := Set.indicator_nonneg (fun _ _ => by positivity) _
  have total : 0 ≤ ∑' Z : gridLat n s, term B H' s σ U Z := tsum_nonneg fun Z => nonneg Z
  have first := logNear_of_mem (noise_mem h) pos.le (by linarith) (by positivity)
  have third := LogNear.tsum_div summable (fun Z => nonneg Z)
    (fun Z => logNear_of_mem (round_mem h (-Z)) pos.le (by linarith) (by positivity)) (by positivity)
  have both : LogNear (2 * (fine n * (1 + fine n))) ((noiseLaw n s σ).expectation (givenNoise B s H H' V))
      x := by
    convert (first.inv.mul third).const_mul ((H'.det : ℝ)⁻¹ ^ n / (4 * Zn n) * tent (H.det / dilation n ^ n)) using 1
    exacts [two_mul _, reach_eq_tsum h hV, by rw [← inv_pow, inv_div, inv_div]; ring]
  have linear : 2 * (fine n * (1 + fine n)) ≤ 2.1 * fine n := by nlinarith
  exact mem_of_logNear (both.mono linear) (by positivity) (by linarith) (by nlinarith)

/-- The sum of `ρ_r''(U₁ - Ū)` over the matrices that pass; `c = r' σ`. -/
private theorem logNear_sum {c : ℝ} (c0 : 0 < c) (ec : c ^ 2 = (rW n * σ) ^ 2 + (sZero n s : ℝ) ^ 2) :
    let Ubar := ofMat (σ • U) - (sZero n s / c) ^ 2 • (ofMat (σ • U) - ofMat (σ • 1))
    LogNear (6 * exp (-4 ^ n)) (∑' Z : gridLat n s,
      (passes B H').indicator (fun Z => gaussianWeight (rW n * σ * sZero n s / c) (Z - Ubar)) Z)
      ((rW n * σ * sZero n s / c / hZero n s) ^ (n ^ 2)) := by
  have hn : 1 ≤ n := h.one_le
  have hs : 0 < s := h.pos
  have hσ : 0 < σ := h.sigma_pos
  obtain ⟨ac, ca⟩ := width_mem h.toProbeInput c0 ec
  clear ec
  have lower : 2 ^ (3 * n - 1) * hZero n s ≤ rW n * σ * sZero n s / c := by
    obtain ⟨k, hk⟩ : ∃ k, 3 * n = k + 1 := ⟨3 * n - 1, by omega⟩
    have grid : (sZero n s : ℝ) = 2 ^ (3 * n) * hZero n s := by logs [hZero, sZero]
    grw [ca, grid, hk, Nat.add_sub_cancel, pow_succ]
    exact le_of_eq (by field_simp)
  have wide : 2 ^ n * n * (hZero n s : ℝ) ≤ 2 ^ (3 * n - 1) * hZero n s := by
    grw [n.cast_le_two_pow, ← pow_add, show n + n ≤ 3 * n - 1 by omega]
    exact one_le_two
  have upper : rW n * σ * sZero n s / c ≤ sZero n s := by grw [← ac]; exact le_of_eq (by field_simp)
  have radius : (2 : ℝ) ^ n ≤ 2 ^ (8 * n) / n := by logs
  have two_le : (2 : ℝ) ≤ 2 ^ (8 * n) / n := by logs
  have tail : 2 * tailFn (2 ^ (8 * n) / n) ^ (n ^ 2) ≤ exp (-4 ^ n) :=
    calc _ ≤ 2 * tailFn (2 ^ (8 * n) / n) := by
          gcongr
          exact pow_le_of_le_one (tailFn_nonneg (by positivity))
            (tailFn_lt_one (by linarith [inv_sqrt_two_pi_lt])).le (by positivity)
      _ ≤ 2 * exp (-2 * (2 ^ (8 * n) / n) ^ 2) := by grw [tailFn_le_exp two_le]
      _ ≤ exp (-4 ^ n) := two_mul_exp_le (by logs [4 ^ n ≤ ((2 : ℝ) ^ (8 * n) / n) ^ 2, (1 : ℝ) ≤ 4 ^ n])
  have grid : IsFullRankLattice (Common.latticeOf (hZero n s • (1 : QMat n))) :=
    full_ratLat (det_grid_ne (by positivity))
  have inside := logNear_mass grid (by positivity) (by linarith [exp_neg_four_pow_le h.large]) (by linarith)
    (flat_grid_le (by positivity) hn (wide.trans lower)) tail _
    fun Z hZ => by
      simpa only [div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)] using
        le_norm_of_far h ac upper (not_le.1 (mt (mem_passes h) hZ))
  rwa [covol_grid (by positivity), ← pow_mul, ← sq, ← div_pow] at inside

/-- The second displayed expression. -/
private theorem reach_mem (hV : matR V = σ • U) {r' : ℝ} (pos : 0 < r') (e : r' ^ 2 = rW n ^ 2 + (sZero n s / σ) ^ 2) :
    let x := tent (H.det / dilation n ^ n) / (4 * Zn n) * (|(B.det : ℝ)| ^ n / (r' * σ * dilation n) ^ (n ^ 2)) *
      gaussianWeight r' (ofMat (U - 1))
    (noiseLaw n s σ).expectation (givenNoise B s H H' V) ∈ Set.Icc (x * (1 - err n)) (x * (1 + err n)) := by
  intro x
  have input := h.toProbeInput
  have hσ : 0 < σ := h.sigma_pos
  have hB := h.det_ne
  have index : (0 : ℝ) < H'.det := h.hermite.det_cast_pos
  have weight := (tent_mem (H.det / dilation n ^ n)).1
  have ec : (r' * σ) ^ 2 = (rW n * σ) ^ 2 + (sZero n s : ℝ) ^ 2 := by rw [mul_pow, e]; field_simp
  set Ubar := ofMat (σ • U) - (sZero n s / (r' * σ)) ^ 2 • (ofMat (σ • U) - ofMat (σ • 1))
  have square (Z : MS n) : term B H' s σ U Z = gaussianWeight r' (ofMat (U - 1)) *
      (passes B H').indicator (fun Z => gaussianWeight (rW n * σ * sZero n s / (r' * σ)) (Z - Ubar)) Z := by
    rw [term, ← Set.indicator_const_mul, ← gaussianWeight_smul hσ.ne' r', ← ofMat_smul, smul_sub, ofMat_sub, mul_comm σ]
    exact congrFun
      (congrArg _ (funext fun Z => Law.gaussianWeight_mul_gaussianWeight (by positivity) (by positivity) ec ..)) Z
  have summable : Summable fun Z : gridLat n s => term B H' s σ U Z := by
    simp only [square, sub_eq_add_neg _ Ubar]
    exact ((summable_rho (isLat_gridLat h.pos) (by positivity) _).indicator {Z | Z.1 ∈ passes B H'}).mul_left _
  have errors := fine_le_err h.large
  have small := err_le h.large
  have total : 0 ≤ ∑' Z : gridLat n s, term B H' s σ U Z :=
    tsum_nonneg fun Z => Set.indicator_nonneg (fun _ _ => by positivity) _
  have first := LogNear.of_mem (reach_mem_sum h hV summable) (by positivity) (by linarith)
  simp only [square, tsum_mul_left] at first
  have both : LogNear (2 * (3 * fine n) + 6 * exp (-4 ^ n)) ((noiseLaw n s σ).expectation (givenNoise B s H H' V))
      x := by
    convert first.trans (((logNear_sum h (by positivity) ec).const_mul _).const_mul _) using 1
    simp only [x, mul_pow, div_pow, inv_pow]
    field_simp
  have half : 2 * (3 * fine n) + 6 * exp (-4 ^ n) ≤ 0.6 * err n := by linarith [exp_le_fine h.large]
  exact mem_of_logNear (both.mono half) (by positivity) (by linarith) (by nlinarith [(by positivity : 0 ≤ err n)])

end

/-- The number in the theorem is the displayed expression with `r` in place of `r'`. -/
private theorem target_eq (h : ProbeInput B s σ) (hH : IsHermiteForm H) (U : RMat n) :
    cW n / 4 * (WnZ n).real H * covolume (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) * phi U =
      tent (H.det / dilation n ^ n) / (4 * Zn n) * (|(B.det : ℝ)| ^ n / (rW n * σ * dilation n) ^ (n ^ 2)) *
        gaussianWeight (rW n) (ofMat (U - 1)) := by
  have hσ : 0 < σ := h.sigma_pos
  have c_pos : 0 < cW n := cW_pos (one_le_of_large h.large)
  have full : IsFullRankLattice (Common.latticeOf B) := full_ratLat h.det_ne
  have volume : covolume (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) =
      (σ⁻¹ ^ n * |(B.det : ℝ)| * H.det / dilation n ^ n) ^ n := by
    rw [(homLat_eq (full_yLat hH.det_ne_zero) (full.smul (by positivity))).2.2.2.2, covol_yLat hH,
      full.covol_smul_fin (by positivity), covol_lat h.det_ne, div_div_eq_mul_div]
  rw [WnZ_real_of_isHermite (one_le_of_large h.large) hH, volume, phi, sq n, pow_mul, pow_mul]
  simp only [mul_pow, div_pow, inv_pow]
  field_simp

/-- Theorem 14.4 for the mean over `U₁` of the probability of the event. -/
theorem Target.mean_eq (target : Target B s σ H H' U) (hV : matR V = σ • U) :
    ∃ θ : ℝ, |θ| ≤ 2⁻¹ ^ (9 * n) ∧ (noiseLaw n s σ).expectation (givenNoise B s H H' V) =
      (1 + θ) * (cW n / 4) * (WnZ n).real H * covolume (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) * phi U := by
  have h := target.toProbeInput
  have near := target.near
  have hσ : 0 < σ := h.sigma_pos
  have small : err n ≤ 10⁻¹ ^ 30 := err_le h.large
  have hr := rW_pos h.one_le
  have err_nonneg : 0 ≤ err n := by positivity
  have weight := (tent_mem (H.det / dilation n ^ n)).1
  obtain ⟨r', pos, e⟩ : ∃ r', 0 < r' ∧ r' ^ 2 = rW n ^ 2 + (sZero n s / σ) ^ 2 :=
    ⟨√_, by positivity, sq_sqrt (by positivity)⟩
  have displayed := LogNear.of_mem (reach_mem target hV pos e) err_nonneg (by linarith)
  have narrow : sZero n s / σ ≤ 2⁻¹ ^ (9 * n) := (div_le_iff₀ hσ).2 h.sZero_le
  have t_nonneg : 0 ≤ sZero n s / σ := by positivity
  generalize sZero n s / σ = t at e narrow t_nonneg
  have frobenius : ‖ofMat (U - 1)‖ ^ 2 ≤ n := by
    grw [norm_ofMat, frob_le_opNorm, near]
    logs
  have power_err : (n ^ 2 : ℕ) * (t ^ 2 / rW n ^ 2) ≤ err n := by
    grw [narrow]
    logs [err, rW, large_real h.large]
  have ratio_err : exp (π * n * t ^ 2 / rW n ^ 4) ≤ 1 + err n := by
    have exponent : π * n * t ^ 2 / rW n ^ 4 ≤ err n / 2 := by
      grw [narrow]
      logs [err, rW, large_real h.large]
    have bound := abs_exp_sub_one_le (x := err n / 2) (by rw [abs_of_nonneg] <;> linarith)
    rw [abs_of_nonneg (a := err n / 2) (by positivity)] at bound
    linarith [le_of_abs_le bound, exp_le_exp.2 exponent]
  have ratio_le_one : t ^ 2 / rW n ^ 2 ≤ 1 := by
    grw [narrow]
    logs [rW, large_real h.large]
  have power := ratio_pow_mem hr pos e (n ^ 2) ratio_le_one
  have ratio := gaussianWeight_div_mem hr pos e frobenius
  have nearPower : LogNear (2 * err n) ((rW n / r') ^ n ^ 2) 1 :=
    .of_mem ⟨by linarith [power.1], by linarith [power.2]⟩ err_nonneg (by linarith)
  have nearRatio : LogNear (2 * err n) (gaussianWeight r' (ofMat (U - 1)) / gaussianWeight (rW n) (ofMat (U - 1))) 1 :=
    .of_mem ⟨by linarith [ratio.1], by linarith [ratio.2]⟩ err_nonneg (by linarith)
  have total : LogNear (2 * err n + (2 * err n + 2 * err n)) ((noiseLaw n s σ).expectation (givenNoise B s H H' V))
      (cW n / 4 * (WnZ n).real H * covolume (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) * phi U) := by
    rw [target_eq h target.eligible.hnf]
    refine displayed.trans ?_
    convert (nearPower.mul nearRatio).const_mul (tent (H.det / dilation n ^ n) / (4 * Zn n) *
      (|(B.det : ℝ)| ^ n / (rW n * σ * dilation n) ^ (n ^ 2)) * gaussianWeight (rW n) (ofMat (U - 1))) using 1
    · simp only [mul_pow, div_pow]
      field_simp
    · ring
  have final : 12 * err n ≤ 2⁻¹ ^ (9 * n) := by logs [err, large_real h.large]
  obtain ⟨θ, hθ, law⟩ := total.exists_eq (by linarith)
  exact ⟨θ, by linarith, law.trans (by ring)⟩

/-- PAPER. P02 Theorem 14.4. -/
theorem reach_eq (h : ProbeInput B s σ) (hH : Eligible H) {U : RMat n}
    (hU : ofMat U ∈ homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) (near : ‖U - 1‖ ≤ 0.9) :
    ∃ θ : ℝ, |θ| ≤ 2⁻¹ ^ (9 * n) ∧ reach B s σ H (σ • U) = (1 + θ) * (cW n / 4) * (WnZ n).real H *
      covolume (homLat (yLat H) (σ⁻¹ • Common.latticeOf B)) * phi U := by
  obtain ⟨V, H', hV, hH', image⟩ := exists_image h (hH.queryable h.one_le) near hU
  have target : Target B s σ H H' U := ⟨h, hH.queryable h.one_le, near, hH', image⟩
  have event : {o | ∃ V' : QMat n, o = some (H, V') ∧ V'.map Rat.cast = σ • U} = {some (H, V)} := by
    ext o
    simp [← show V.map Rat.cast = _ from hV, (Matrix.map_injective Rat.cast_injective).eq_iff]
  have given U₁ := toQuery_real (U₁ := U₁) h.one_le h.det_ne h.pos hH (target.det_ne_of_eq hV) hH' (hV ▸ image)
    (target.gs_le (reduces_redOf (det_mul_ratM_ne h.det_ne hH'.det_ne_zero)))
  rw [reach, event, PMF.pr_singleton, PMF.real_bind, funext given]
  exact target.mean_eq hV

end QL.P02.Rand
