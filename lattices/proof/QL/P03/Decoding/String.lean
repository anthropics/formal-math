/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Decoding.Accuracy
public import QL.P03.Decoding.Advice
import QL.Data.Matrix.Definite
import QL.Data.Matrix.Det
import QL.Text.Alg.Course.Meets
import QL.P03.ExtrapolateWeights
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Rat.Plane
import QL.Lattice.Reduce.Reduced

/-! # Paper 3, Lemma 11.6: decoding in finite precision -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Matrix Real Alg MeasureTheory
open scoped InnerProductSpace

variable {n p : ℕ}

namespace Str

variable {s : Str n p} {D : Grid p n → PMF Bool} {t : Fin s.ψ.k → ℚ}

private theorem rounds_le : s.rounds + 1 ≤ n + 2 := by
  have := s.ψ.le
  have := s.ψ.pos
  unfold rounds
  omega

/-- `‖c_j‖² ≤ ‖c̃_j‖² + (1/4) ∑_(i<j) ‖c̃_i‖² < 2^k H²`, by (8.3). -/
private theorem Good.normSq_c_lt (h : s.Good D) (j) : ‖Sp.c (s.ψ.G s.B s.τ2) j‖ ^ 2 < 2 ^ s.ψ.k * hSq n s.δ := by
  have hH : (0 : ℝ) < hSq n s.δ := one_half_pos.trans_le h.range.params.sq_mem.1
  have profile (i : Fin s.ψ.k) :
      ‖gramSchmidt ℝ (Sp.c (s.ψ.G s.B s.τ2)) i‖ ^ 2 ≤ 2 ^ s.ψ.k * hSq n s.δ / 2 * (1 / 2) ^ (i : ℕ) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h.profile i).2.le 2).trans ?_
    rw [re_rat]
    logs
  calc _ ≤ ‖gramSchmidt ℝ (Sp.c (s.ψ.G s.B s.τ2)) j‖ ^ 2 + 1 / 4 * ∑ i ∈ Finset.Iio j,
    ‖gramSchmidt ℝ (Sp.c (s.ψ.G s.B s.τ2)) i‖ ^ 2 :=
        h.red.size.norm_sq_le j
    _ ≤ 2 ^ s.ψ.k * hSq n s.δ / 2 * 1 + 1 / 4 * (2 ^ s.ψ.k * hSq n s.δ / 2 * 2) := by
        grw [Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _,
          Finset.sum_le_sum fun i _ => profile i, profile, ← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range fun i => (1 / 2 : ℝ) ^ i, sum_geometric_two_le,
          pow_le_one₀ (a := 1 / 2) (by norm_num) (by norm_num)]
    _ < _ := by linarith [show (0 : ℝ) < 2 ^ s.ψ.k * hSq n s.δ by positivity]

/-- `2^(-N') r ‖c_j‖ ≤ 1/4`, as Algorithm 10.2 requires, because `r H ≤ 1/2`. -/
private theorem Good.norm_c_le (h : s.Good D) (j) :
    (2 ^ s.rounds)⁻¹ * (1 / (2 * s.J)) * ‖Sp.c (s.ψ.G s.B s.τ2) j‖ ≤ (1 / 4 : ℝ) := by
  have hH : (0 : ℝ) < hSq n s.δ := one_half_pos.trans_le h.range.params.sq_mem.1
  have norm_le : ‖Sp.c (s.ψ.G s.B s.τ2) j‖ ≤ 2 ^ ((s.ψ.k + 1) / 2) * √(hSq n s.δ) := by
    logs [h.normSq_c_lt j, s.ψ.k ≤ 2 * ((s.ψ.k + 1) / 2)]
  calc _ ≤ (2 ^ s.rounds)⁻¹ * (1 / (2 * s.J)) * (2 ^ ((s.ψ.k + 1) / 2) * √(hSq n s.δ)) := by gcongr
    _ = 1 / 2 * (1 / (2 * s.J) * √(hSq n s.δ)) := by
        rw [rounds, pow_succ]
        field
    _ ≤ 1 / 2 * (1 / 2) := by gcongr; exact h.range.sqrt_hSq_le
    _ = _ := by norm_num

variable (s) in
/-- The point with the given rational coordinates. -/
private noncomputable def point : (Fin s.ψ.k → ℚ) →+ s.V :=
  .mk' (s.ψ.pt s.B s.τ2) fun x y => Sp.co.injective (by ext; simp [Rep.pt])

private theorem co_point (x j) : Sp.co (s.point x) j = x j := rfl

private theorem point_smul (a : ℚ) (x) : s.point (a • x) = (a : ℝ) • s.point x :=
  Sp.co.injective (by ext; simp [co_point])

/-- The least-squares solution is computed exactly. -/
private theorem Good.point_solve (h : s.Good D) (y) : s.point (s.plus *ᵥ y) = pinv s.row (toSpace y) := by
  have θ : (0 : ℝ) < s.θ := mod_cast h.range.theta_pos
  have rows : (of s.g)ᵀ *ᵥ y = ∑ i, y i • s.g i := by
    ext j
    simp [mulVec, dotProduct, mul_comm]
  rw [plus, ← mulVec_mulVec, rows]
  exact (Rep.pinv_eq_pt h.data h.bounded.valid _ (rowMap_injective (by positivity) h.system.inj) y).symm

variable (s D) in
/-- The algorithm has approximations `t` of the coordinates of the target `T`. Its estimates are accurate if they are so
for `T` and for the targets `2^i (T - z_i)`. -/
private def accurateFor (T : s.V) (t : Fin s.ψ.k → ℚ) :
    AllowedAnswers (decSig (Fin s.ψ.k → ℚ) (Fin s.rows.length → ℚ)) :=
  fun q y => accurateDecoding s.J s.θ (s.f D) s.ζ (q.1, s.point q.2 + (2 ^ q.1.getD 0 : ℝ) • (T - s.point t))
    (toSpace y)

/-- The points `z_i` are computed exactly: they are those of a run of Algorithm 10.2 on the target `T`. -/
private theorem Good.out_refine [Enc s.V] (h : s.Good D) {T : s.V} {N : ℕ} :
    (refine ℚ s.plus.mulVec N t).Sure (s.accurateFor D T t) fun z =>
      (refine ℝ (pinv s.row) N T).Out (accurateDecoding s.J s.θ (s.f D) s.ζ) (s.point z) := by
  rintro z ⟨y, accurate, rounds⟩
  replace rounds := out_step_bind.1 rounds
  have target : s.point t + (2 ^ 0 : ℝ) • (T - s.point t) = T := by simp
  refine ⟨toSpace y, out_ask.2 (by rw [← target]; exact accurate), out_step_bind.2 ?_⟩
  let S := decSig s.V (Vec (Fin s.rows.length))
  let step (i : ℕ) (z : s.V) : Alg S s.V := (Alg.step [10, 2, 2, 1] ((2 ^ i : ℝ) • (T - z))).bind fun target =>
    (ask (S := S) (some i, target)).bind fun y => .step [10, 2, 2] (z + ((2 ^ i)⁻¹ : ℝ) • pinv s.row y)
  refine Sure.forEach (fun v z => (forEach v (pinv s.row (toSpace y)) step).Out (accurateDecoding s.J s.θ (s.f D) s.ζ)
    (s.point z)) (.stop (congrArg Sum.inr (h.point_solve y))) ?_ z rounds
  rintro v i _ z - reached _ round
  obtain ⟨y, accurate, next⟩ := out_step_bind.1 round
  have target : s.point ((2 ^ i : ℚ) • (t - z)) + (2 ^ i : ℝ) • (T - s.point t) = (2 ^ i : ℝ) • (T - s.point z) := by
    simp [point_smul, ← smul_add]
  refine out_forEach_snoc reached (out_step_bind.2 ⟨toSpace y, out_ask.2 ?_, out_step.2 ?_⟩)
  · rw [← target]
    exact accurate
  · simp [out_step.1 next, point_smul, h.point_solve]

section
variable (h : s.Good D) {l : Fin s.ψ.k → ℤ} {u : s.V} (ht : ∀ i, |t i - (l i + Sp.co u i)| ≤ 2⁻¹ ^ s.hTwo)
include h ht

/-- The approximations of the coordinates of `t - z`, which the algorithm rounds. -/
private theorem Good.near_coordinate (z j) :
    |((t - z) j : ℝ) - ⟪Sp.c _ j, Sp.of _ (fun j => (l j : ℝ)) + u - s.point z⟫_ℝ| < 1 / 4 := by
  have near := (ht j).trans (half_pow_le (show 3 ≤ s.hTwo by unfold hTwo; omega))
  simp only [Sp.inner_c h.posDef, map_sub, map_add, Pi.sub_apply, Pi.add_apply, Sp.co_of, co_point, Rat.cast_sub,
    sub_sub_sub_cancel_right]
  linarith

/-- An estimate is accurate, except with probability `ε'`: the scaled target is known to `h₁` bits. -/
private theorem Good.estimate_prob {q : (decSig (Fin s.ψ.k → ℚ) (Fin s.rows.length → ℚ)).Query}
    (hq : q.1.getD 0 ≤ n + 3) :
    (s.estimate q).prob (meanTask p D).laws (¬s.accurateFor D (Sp.of _ (fun j => (l j : ℝ)) + u) t q ·) ≤
      .ofReal s.ε' := by
  refine (prob_mono fun y _ hy => ?_).trans ((tiltEst_spec h.check.site h.check.errs).2 D
    (u := s.point q.2 + (2 ^ q.1.getD 0 : ℝ) • (Sp.of _ (fun j => (l j : ℝ)) + u - s.point t)) h.check.mid fun j => ?_)
  · have θr_pos : (0 : ℝ) < s.θ * (1 / (2 * s.J)) := by logs [h.range.theta_pos, h.check.site.J]
    have accurate : (s.ε : ℝ) ≤ 1 / 8 * s.θ * (1 / (2 * s.J)) := by
      rw [ε]
      push_cast
      linarith
    exact accurate.trans_lt (not_le.1 hy)
  · simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, co_point, Sp.co_of, smul_eq_mul,
      sub_add_cancel_left, abs_neg, abs_mul, abs_pow, abs_two]
    grw [abs_sub_comm, ht j, hq, hTwo, add_assoc, mul_comm, half_pow_add]
    exacts [half_pow_le (hTarget_mono h.check.errs.pos h.lt.le), one_le_two]

/-- With accurate estimates, Theorem 10.3 applies; there are `N' + 1` estimates. -/
private theorem Good.decodeFin_prob (hu : GoodErr s.J s.θ (s.f D) s.ζ s.row u) :
    (s.decodeFin t).prob (meanTask p D).laws (· ≠ l) ≤ .ofReal 1e-5 := by
  have lattice := Sp.dual_c h.posDef
  have basis := isBasis_spannedLattice (Sp.linearIndependent_c h.posDef)
  have mem : Sp.of _ (fun j => (l j : ℝ)) ∈ Euclid.dual (spannedLattice (Sp.c (s.ψ.G s.B s.τ2))) :=
    lattice ▸ Sp.mem_lat_e.2 fun j => ⟨l j, rfl⟩
  have gradients : Gradients (spannedLattice (Sp.c (s.ψ.G s.B s.τ2))) (s.f D) s.θ s.ζ s.row s.J :=
    ⟨s.ψ.pos.trans_eq Sp.finrank_eq.symm, Sp.spans_c h.posDef, lattice ▸ h.isAcceptOn, mod_cast h.range.theta_pos,
      h.system, h.fineJ⟩
  let _ := Enc.unread s.V
  have within := ((exactDecoding basis gradients h.norm_c_le).1 _ mem u hu).1
  have found : (decode ℚ s.plus.mulVec s.rounds t fun x j => round (x j)).Sure
      (s.accurateFor D (Sp.of _ (fun j => (l j : ℝ)) + u) t) (· = l) := by
    refine h.out_refine.bind fun z run => .step (funext fun j => ?_)
    obtain ⟨lower, upper⟩ := abs_le.1 (within _ run j)
    obtain ⟨below, above⟩ := abs_lt.1 (h.near_coordinate ht z j)
    rw [Sp.inner_c h.posDef j (Sp.of _ _), Sp.co_of] at lower upper
    refine (Rat.round_cast (α := ℝ) _).symm.trans (round_eq_iff.2 ⟨?_, ?_⟩) <;> linarith
  have total : ((s.rounds : ENNReal) + 1) * (.ofReal s.ε' + 0) = .ofReal 1e-5 := by
    rw [add_zero, ← Nat.cast_succ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ε']
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  refine h.check.wp_decodeFin.trans_le ((prob_subst_le_total (δ := fun _ => .ofReal s.ε')
    (fun q hq => h.estimate_prob ht ?_) (fun _ => id) found).trans
      (wp_on_le_top.trans ((refine_events _ 0).trans_eq total)))
  have asked := refine_asks q (hq.resolve_right fun ⟨_, _, e⟩ => Asks.step (ok := ⊥) _ e)
  have := s.rounds_le
  obtain ⟨_ | i, x⟩ := q
  exacts [Nat.zero_le _, asked.1.le.trans (by omega)]

end

variable (s D) in
/-- The vectors that are not good error vectors. -/
@[expose] def badErr : Set s.V := {u | GoodErr s.J s.θ (s.f D) s.ζ s.row u}ᶜ

theorem Good.measurableSet_badErr (h : s.Good D) : MeasurableSet (s.badErr D) :=
  (isClosed_goodErr h.isAcceptOn.toIsAcceptanceFunction).measurableSet.compl

/-- By Lemma 10.1 (b), a vector `u ∼ ν_r` is a good error vector, except with probability `8.4 · 10^(-5)`. -/
theorem Good.gauss_badErr (h : s.Good D) : gaussianMeasure s.V (1 / (2 * s.J)) (s.badErr D) ≤ .ofReal 8.4e-5 := by
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).2
    (h.system.ls_gauss (mod_cast h.range.theta_pos) h.isAcceptOn.toIsAcceptanceFunction h.fineJ)

/-- `1/ε = 18 J / θ` -/
private theorem Check.inv_ε (h : s.Check) : (s.ε : ℝ)⁻¹ = 18 * s.J / s.θ := by
  have J_pos : (0 : ℝ) < s.J := mod_cast h.site.J
  rw [ε]
  push_cast
  field

private theorem cast_rounds_le : (s.rounds + 1 : ℝ) ≤ 3 * n := by
  have := s.rounds_le
  have := s.ψ.pos.trans_le s.ψ.le
  exact_mod_cast (by omega : s.rounds + 1 ≤ 3 * n)

/-- `2m/ε' = O(m̄ n)` -/
private theorem Check.log_le (h : s.Check) : log (2 * s.rows.length / s.ε' : ℝ) ≤ 6 * log (2 * mbar n s.δ * n) := by
  have ratio : (2 * s.rows.length / s.ε' : ℝ) ≤ 3e5 * (2 * mbar n s.δ * n) := by
    logs [ε', s.cast_rounds_le, h.lt.le]
  have large : (16 : ℝ) ≤ 2 * mbar n s.δ * n := by logs [h.range.eight_le_mbar, h.range.one_le]
  generalize (2 * mbar n s.δ * n : ℝ) = x at *
  logs [h.errs.pos']

/-- One estimate takes `O(m̄² (1 + C_J)² J² θ⁻² log (2 m̄ n))` runs. -/
private theorem Check.estimate_runs_le (h : s.Check) :
    (40 * s.rows.length ^ 2 * (1 + cJ s.J) ^ 2 / s.ε ^ 2 * log (2 * s.rows.length / s.ε') : ℝ) ≤
      77760 * (mbar n s.δ ^ 2 * (1 + cJ s.J) ^ 2 * s.J ^ 2 / s.θ ^ 2 * log (2 * mbar n s.δ * n)) := by
  have log_nonneg : 0 ≤ log (2 * mbar n s.δ * n) := by logs [h.range.eight_le_mbar, h.range.one_le]
  grw [h.log_le, h.lt.le, div_eq_mul_inv, ← inv_pow, h.inv_ε]
  exact le_of_eq (by ring)

/-- One estimate takes `O(m̄^(3/2) (1 + C_J) J θ⁻¹ log (2 m̄ n))` coherent calls. -/
private theorem Check.estimate_calls_le (h : s.Check) :
    (520 * s.rows.length * √s.rows.length * (1 + cJ s.J) / s.ε * log (2 * s.rows.length / s.ε') : ℝ) ≤
      56160 * (mbar n s.δ * √(mbar n s.δ) * (1 + cJ s.J) * s.J / s.θ * log (2 * mbar n s.δ * n)) := by
  have C_pos : (0 : ℝ) < cJ s.J := mod_cast cJ_pos h.site.J
  have ε_pos : (0 : ℝ) < s.ε := mod_cast h.errs.pos
  have root_le : √s.rows.length ≤ √(mbar n s.δ) := sqrt_le_sqrt (mod_cast h.lt.le)
  have log_nonneg : 0 ≤ log (2 * mbar n s.δ * n) := by logs [h.range.eight_le_mbar, h.range.one_le]
  grw [h.log_le, root_le, h.lt.le, div_eq_mul_inv, h.inv_ε]
  exact le_of_eq (by ring)

/-- `log (2 m̄ n) = O(log (2 n ℓ))` -/
private theorem Check.log_mbar_le (h : s.Check) : log (2 * mbar n s.δ * n) ≤ 13 * log (2 * n * ell n s.δ) := by
  have large := log_two_gt_d9.trans_le h.range.log_two_le_ell
  logs [h.range.mbar_le.1, h.range.mbar_le.2, h.range.one_le]

/-- The runs for `N' + 1` estimates. -/
private theorem Check.runs_le (h : s.Check) :
    (s.rounds + 1 : ℕ) * (40 * s.rows.length ^ 2 * (1 + cJ s.J) ^ 2 / s.ε ^ 2 * log (2 * s.rows.length / s.ε') : ℝ) ≤
      decodeRuns n s.δ := by
  have large := log_two_gt_d9.trans_le h.range.log_two_le_ell
  have ⟨n_pos, δ_pos, δ_le⟩ := h.range
  have inv : 1 / s.δ ≤ ⌈1 / s.δ⌉₊ := Nat.le_ceil _
  have hℓ : ell n s.δ ≤ 2 * n * ⌈1 / s.δ⌉₊ := by logs [ell]
  have hC : (1 + cJ s.J : ℝ) ≤ 60 * ell n s.δ := by
    linarith [h.range.cJ_le, log_le_self (x := 2 * ell n s.δ) (by positivity)]
  have lg_le : log (2 * n) ≤ ell n s.δ := by logs [ell]
  have hL : log (2 * mbar n s.δ * n) ≤ 26 * ell n s.δ := h.log_mbar_le.trans (by logs)
  have C_pos := cJ_pos h.site.J
  push_cast
  grw [h.estimate_runs_le, hL, s.cast_rounds_le, h.range.mbar_le.2, hC, h.range.bigJ_le]
  logs [decodeRuns, θ, theta]

/-- The coherent calls for `N' + 1` estimates. -/
private theorem Check.calls_le (h : s.Check) :
    (s.rounds + 1 : ℕ) *
      (520 * s.rows.length * √s.rows.length * (1 + cJ s.J) / s.ε * log (2 * s.rows.length / s.ε') : ℝ) ≤
      decodeCalls n s.δ := by
  have large := log_two_gt_d9.trans_le h.range.log_two_le_ell
  have ⟨log_pos, log_pos'⟩ : 0 < log (2 * ell n s.δ) ∧ 0 < log (2 * n * ell n s.δ) := by logs [h.range.one_le]
  have C_pos := cJ_pos h.site.J
  have θ_pos := h.range.theta_pos
  have root_le : √(mbar n s.δ) ≤ √(40 * n * ell n s.δ) := sqrt_le_sqrt h.range.mbar_le.2
  push_cast
  grw [h.estimate_calls_le, h.log_mbar_le, s.cast_rounds_le, root_le, h.range.mbar_le.2, h.range.cJ_le, h.range.bigJ_le]
  rw [decodeCalls_eq]
  logs [θ, theta, h.range.pos, h.range.one_le]

/-- There are `N' + 1` estimates. -/
private theorem uses_decodeFin :
    Uses (s.decodeFin t) (tiltErr s.rows.length s.J s.ε) (decodeRuns n s.δ) (decodeCalls n s.δ) := by
  classical
  refine .step_bind ?_
  split
  · have h : s.Check := of_decide_eq_true ‹_›
    have count : (refine ℚ s.plus.mulVec s.rounds t).wp ((Laws.on ⊤).fn fun _ => 1) 0 0 ≤ (s.rounds + 1 : ℕ) :=
      (refine_events 1 0).trans_eq (by simp)
    refine .step_bind ((Uses.subst count (fun _ _ _ _ => trivial) fun q _ => ?_).step _ |>.mono h.runs_le h.calls_le)
    simpa [estimate] using (tiltEst_spec h.site h.errs).1
  · exact .pure _

/-- P03 Lemma 11.6: the numbers of runs and of coherent calls for every string, and the output for a good string,
whichever algorithm answers the calls for means (`Uses.prob_meanC_le`, `MeanQ.prob_subst`; counts and time:
`time_meanC`, `MeanQ.subst` with `brisk_decodeFin`); the integer `h₂`: `poly_hTwo`, `pbd_hTwo`. -/
theorem decodeFin_spec : Uses (s.decodeFin t) (tiltErr s.rows.length s.J s.ε) (decodeRuns n s.δ) (decodeCalls n s.δ) ∧
    ∀ {D} {l : Fin s.ψ.k → ℤ} {u : s.V}, s.Good D → (∀ i, |t i - (l i + Sp.co u i)| ≤ 2⁻¹ ^ s.hTwo) →
      GoodErr s.J s.θ (s.f D) s.ζ s.row u →
        (s.decodeFin t).prob (meanTask p D).laws (· ≠ l) ≤ .ofReal 1e-5 :=
  ⟨uses_decodeFin, fun h ht hu => h.decodeFin_prob ht hu⟩

/-- Lemma 11.6 for a target `l + u` to which Gaussian noise in finite precision is added. -/
theorem Good.lex_noise_le (h : s.Good D) {c₁ c₂ : ℚ} (h₁ : c₁ ∈ Set.Icc 0 1) (h₂ : c₂ ∈ Set.Icc 0 1) {h' : ℕ}
    {l : Fin s.ψ.k → ℤ} {u : s.V} {b : ℝ} (ht : ∀ i, |t i - (l i + Sp.co u i)| ≤ b) (hb : b + 2⁻¹ ^ h' ≤ 2⁻¹ ^ s.hTwo) :
    (𝔼⁻ ω ← PMF.uniformOfFintype _, (s.decodeFin (t + (s.ψ.noise s.B s.τ2 c₁ c₂ h' s.hψ).run ω)).prob
      (meanTask p D).laws (· ≠ l)) ≤ s.ψ.noiseLaw s.B s.τ2 c₁ c₂ {v | u + v ∈ s.badErr D} + .ofReal (1e-5 + 1e-6) := by
  have bad : MeasurableSet {v | u + v ∈ s.badErr D} := measurable_const_add u h.measurableSet_badErr
  refine (congrFun (PMF.lex_eq_lintegral _) _).trans_le ?_
  rw [← lintegral_indicator_one bad, ENNReal.ofReal_add (by norm_num) (by norm_num)]
  refine (h.bounded.near_noise h.data h₁ h₂ h').lifts.le_add (fun _ => Alg.prob_le_one) (measurable_one.indicator bad)
    fun ω v near => ?_
  by_cases hv : u + v ∈ s.badErr D
  · exact prob_le_one.trans (le_add_right (Set.indicator_of_mem (s := {v | u + v ∈ s.badErr D}) hv 1).ge)
  · refine le_add_left (decodeFin_spec.2 h (fun i => le_trans ?_ hb) (not_not.1 hv))
    rw [Pi.add_apply, Rat.cast_add, map_add, Pi.add_apply, ← add_assoc, add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (ht i) (near i))

/-- The bound `2 l T` for the coherent calls of the circuits for one mean. -/
@[expose] noncomputable def callsEach (s : Str n p) : ℕ :=
  2 * reps (s.ε' / s.rows.length) * 2 ^ lgT (tiltErr s.rows.length s.J s.ε)

/-- The bound for the coherent calls of the circuits for all `N' + 1` estimates. -/
@[expose] noncomputable def callsAll (s : Str n p) : ℕ := (s.rounds + 1) * (s.rows.length * s.callsEach)

theorem Check.callsAll_le (h : s.Check) : s.callsAll ≤ decodeCalls n s.δ := by
  grw [← h.calls_le, ← tilt_calls_le h.site.J h.errs, ← (h.errs.tilt h.site.J _).mul_calls_le]
  simp [callsAll, callsEach]

/-! ## Time and sizes -/

private theorem check_iff : s.Check ↔ (s.B.det ≠ 0 ∧ 0 < s.τ2) ∧ Range n s.δ ∧ Bounded s.B s.τ2 s.ψ s.hψ ∧
    (∀ j, 0.45 ≤ s.τ2 * quad s.Γ⁻¹ (s.w j) ∧ s.τ2 * quad s.Γ⁻¹ (s.w j) ≤ 0.5) ∧
    s.rows.length < mbar n s.δ ∧ (checkS (List.ofFn s.g) - (3 / 4 * s.θ) ^ 2 • s.Γ⁻¹).PosSemidef :=
  ⟨fun c => ⟨⟨c.data.unit.ne_zero, c.data.pos⟩, c.range, c.bounded, c.midQ, c.lt, c.psd⟩,
    fun ⟨⟨det, pos⟩, range, bounded, size, lt, psd⟩ =>
      ⟨⟨⟨det.isUnit, pos⟩, range, bounded.valid⟩, bounded, size, lt, psd⟩⟩

/-- A summand `2^(-i) Ĝ⁺ Ŷ` of one of the points `z_j`. -/
private def Summand (s : Str n p) (v : Fin s.ψ.k → ℚ) : Prop :=
  ∃ x : UnaryNumber × _, (x.1.n ≤ s.rounds ∧ ∃ q, (s.estimate q).Out meanAns x.2) ∧
    v = ((2 ^ x.1.n)⁻¹ : ℚ) • s.plus *ᵥ x.2

private theorem sure_refine {N : ℕ} (hN : N ≤ s.rounds) (t) :
    (refine ℚ s.plus.mulVec N t).Sure (fun q => (s.estimate q).Out meanAns)
      fun z => ∃ l : List _, (l.length ≤ N + 1 ∧ ∀ v ∈ l, s.Summand v) ∧ z = l.sum := by
  rintro z ⟨y, hy, o⟩
  replace o := out_step_bind.1 o
  have first : s.Summand (s.plus *ᵥ y) := ⟨(⟨0⟩, y), ⟨Nat.zero_le _, _, hy⟩, by simp⟩
  rw [← List.length_range (n := N)]
  refine Sure.forEach (l := List.range N)
    (fun u z => ∃ l : List _, (l.length ≤ u.length + 1 ∧ ∀ v ∈ l, s.Summand v) ∧ z = l.sum)
    ⟨[s.plus *ᵥ y], ⟨le_rfl, List.forall_mem_singleton.2 first⟩, List.sum_singleton.symm⟩ ?_ z o
  rintro u x v _ e ⟨l, ⟨len, all⟩, rfl⟩ _ round
  obtain ⟨y, hy, o'⟩ := out_step_bind.1 round
  obtain rfl := out_step.1 o'
  have next : s.Summand _ := ⟨(⟨x⟩, y), ⟨(List.mem_range.1 (by simp [e])).le.trans hN, _, hy⟩, rfl⟩
  exact ⟨_ :: l, ⟨by simpa, List.forall_mem_cons.2 ⟨next, all⟩⟩, add_comm ..⟩

end Str

namespace Str

variable {Γ : Ctx} {n p : Γ.ι → ℕ} {s : ∀ i, Str (n i) (p i)}

/-- P03 Lemma 11.6: `h₂` is polynomial in `n`, `p` and the size of `(B, τ², δ)`. -/
theorem pbd_hTwo (hp : PBd Γ p) (hs : PBd Γ fun i => leafCount ((s i).B, (s i).τ2, (s i).δ))
    (r : ∀ i, Range (n i) (s i).δ) :
    PBd Γ fun i => (s i).hTwo := by
  have known := Poly.knowing hs
  have dim i : n i ≤ (s i).hψ :=
    le_trans (by omega) ((Nat.le_self_pow (n := 5) (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
  have hh : PBd Γ fun i => (s i).hψ := PolyU.bd (Γ := Γ.knowing _) (by poly [hRep])
  have target := pbd_hTarget (m := fun i => mbar (n i) (s i).δ) (J := fun i => (s i).J) (ε := fun i => (s i).ε) hp hh
    (PBd.size (Γ := Γ.knowing _) (by poly)) (PBd.size (Γ := Γ.knowing _) (by poly))
    (LogBd.of_poly (Γ := Γ.knowing _) (by poly [ε])) dim
  exact (target.add (hh.of_le dim)).add (.const 3)

@[poly] theorem poly_w (h : Poly Γ s) : Poly Γ fun i => (s i).w := by
  unfold w
  poly

@[poly] theorem poly_g (h : Poly Γ s) : Poly Γ fun i => (s i).g := by
  unfold g
  poly

@[poly] theorem poly_rounds (h : Poly Γ s) : PolyU Γ fun i => (s i).rounds :=
  .of_le (n := fun i => (s i).ψ.k + 2) (by poly [rounds]) (by poly) fun i => by unfold rounds; omega

derive_poly ε'

derive_poly ε rSq given unary s.J

variable (h : Poly Γ s)
include h

@[poly_fwd] theorem poly_p : PolyU Γ p := by
  have : Poly Γ fun i => (((s i).B, (s i).τ2, (s i).δ, UnaryNumber.mk (p i)), (s i).ψ, UnaryNumber.mk (s i).hψ,
      (s i).rows) :=
    h.of_enc fun _ => rfl
  poly

omit h in
/-- What the algorithms form from the string once, before they use it: `J`, `D`, `Γ`, `Γ⁻¹` and `Š`. -/
@[expose] noncomputable def derived {n p : ℕ} (s : Str n p) :=
  (UnaryNumber.mk s.J, s.ψ.D s.B, s.Γ, s.Γ⁻¹, checkS (List.ofFn s.g))

omit h in
variable (Γ s) in
/-- These objects are at hand. -/
abbrev Known : Prop := Poly Γ fun i => (s i).derived

theorem poly_J (r : ∀ i, Range (n i) (s i).δ) : PolyU Γ fun i => (s i).J :=
  poly_bigJ (Rep.poly_n (poly_ψ h)) (poly_δ h) r

theorem known (r : ∀ i, Range (n i) (s i).δ) : Known Γ s := by
  have basis : Poly Γ fun i => (s i).ψ.D (s i).B := by poly
  have gram : Poly Γ fun i => (s i).Γ := Rep.poly_gram_of (by poly) (by poly) (by poly) basis
  have inverse := Poly.matrix_inv gram
  have rows : Poly Γ fun i => checkS (List.ofFn (s i).g) := by poly
  exact (poly_J h r).mk (basis.mk (gram.mk (inverse.mk rows)))

section
omit h
variable (k : Known Γ s)
include k

theorem Known.J : PolyU Γ fun i => (s i).J := k.fst

theorem Known.D : Poly Γ fun i => (s i).ψ.D (s i).B := k.snd.fst

theorem Known.gram : Poly Γ fun i => (s i).Γ := k.snd.snd.fst

theorem Known.inv : Poly Γ fun i => (s i).Γ⁻¹ := k.snd.snd.snd.fst

theorem Known.rows : Poly Γ fun i => checkS (List.ofFn (s i).g) := k.snd.snd.snd.snd

theorem Known.κ : PolyU Γ fun i => (s i).κ := by
  have hJ := k.J
  poly [Str.κ, kappa]

end

theorem poly_plus (k : Known Γ s) : Poly Γ fun i => (s i).plus := by
  have rows := k.rows
  poly [plus]

theorem poly_check (k : Known Γ s) : Poly Γ fun i => (s i).Check := by
  have bounded : Poly Γ fun i => Bounded (s i).B (s i).τ2 (s i).ψ (s i).hψ :=
    poly_bounded (by poly) (by poly) (by poly) (by poly) k.gram
  have inverse := k.inv
  have rows := k.rows
  poly [check_iff]

theorem poly_hTwo_of (hJ : PolyU Γ fun i => (s i).J) : PolyU Γ fun i => (s i).hTwo := by poly [hTwo]

/-- P03 Lemma 11.6: `h₂` is computed from the string. -/
@[poly] theorem poly_hTwo (r : ∀ i, Range (n i) (s i).δ) : PolyU Γ fun i => (s i).hTwo :=
  Poly.share (poly_J h r) (poly_hTwo_of h.weaken)

private theorem small_estimate (c : ∀ i, (s i).Check) :
    Small Γ (fun i => Fin (s i).rows.length → ℚ) fun i y => ∃ q, ((s i).estimate q).Out meanAns y :=
  have hm : PBd Γ fun i => (s i).rows.length := by poly
  have hJ : Poly Γ fun i => (s i).J := by poly
  have hε : Poly Γ fun i => (s i).ε := by poly
  (small_tiltRead hm (.size hJ) (.of_poly hε) (.of_poly (ε'.poly h)) (fun i => (c i).site.J) fun i => (c i).errs).mono
    fun _ _ ⟨_, o⟩ => ⟨_, _, o⟩

/-- The points `z_i` have polynomial size: they are sums of at most `N' + 1` vectors `2^(-i) Ĝ⁺ Ŷ` of polynomial size,
by (Precision). -/
theorem small_refine (c : ∀ i, (s i).Check) : Small Γ (fun i => Fin (s i).ψ.k → ℚ) fun i z => ∃ t, ∃ N ≤ (s i).rounds,
    ((refine ℚ (s i).plus.mulVec N t).subst (s i).estimate).Out meanAns z := by
  have hN := (poly_rounds h).bd
  have plus := poly_plus h (known h fun i => (c i).range)
  have summand : Small Γ _ fun i => (s i).Summand := ((Small.un hN).prod (small_estimate h c)).image (by poly)
  refine ((summand.list (hN.add (.const 1))).image (f := fun _ l => l.sum) (by poly)).mono fun i z ⟨t, N, le, o⟩ => ?_
  obtain ⟨l, ⟨len, all⟩, e⟩ := sure_refine le t z (out_subst.1 o)
  exact ⟨l, ⟨len.trans (Nat.succ_le_succ le), all⟩, e⟩

omit h in
/-- The number of the current round, in unary. -/
theorem polyU_round {N : Γ.ι → ℕ} (hN : PolyU Γ N) {T : Γ.ι → Type} [∀ i, Enc (T i)]
    {P : ∀ i, ℕ × T i → Prop} (mem : ∀ i x, P i x → x.1 ∈ List.range (N i)) : PolyU (Γ.ext _ P) fun i => i.2.1.1 :=
  .of_le Poly.var.fst hN.weaken fun i => (List.mem_range.1 (mem _ _ i.2.2)).le

private theorem brisk_decode (c : ∀ i, (s i).Check) (plus : Poly Γ fun i => (s i).plus)
    {t : ∀ i, Fin (s i).ψ.k → ℚ} (ht : Poly Γ t) : Brisk Γ (fun i q => ((s i).estimate q).Out meanAns) fun i =>
      decode ℚ (s i).plus.mulVec (s i).rounds (t i) fun x j => round (x j) := by
  have hN := poly_rounds h
  have hk := Rep.polyU_k (poly_ψ h)
  have small := small_estimate h c
  refine Feas.brisk ?_ ⟨_, (hN.bd.add (.const 1)).mul (.const 2), fun _ => (refine_events 1 1).trans_eq (by norm_num)⟩
  poly [decode, refine]
  case small =>
    refine (small_refine h c).weaken.weaken.mono fun i z ⟨u, v, e, o⟩ => ?_
    have le : u.length ≤ (s i.1.1).rounds := by simpa using (congrArg List.length e).ge.trans' (by simp)
    have range : List.range u.length = u := by simpa [List.take_range, le] using congrArg (List.take u.length) e
    exact ⟨t i.1.1, u.length, le, out_subst.2 ⟨_, i.1.2.2, _, i.2.2, range.symm ▸ o⟩⟩
  · exact .ask ((Poly.const (none : Option ℕ)).mk ht :) (small.mono fun _ _ o => ⟨_, o⟩)
  · exact polyU_round hN.weaken.weaken fun _ _ ⟨u, v, e, _⟩ => by simp [e]
  · exact .ask (by poly) (small.weaken.weaken.weaken.weaken.mono fun _ _ o => ⟨_, o⟩)

private theorem brisk_estimate (c : ∀ i, (s i).Check) (hJ : PolyU Γ fun i => (s i).J) (hε : Poly Γ fun i => (s i).ε)
    {q} (hq : Poly Γ q) : Brisk Γ (fun _ => meanAns) fun i => (s i).estimate (q i) :=
  tiltEst.brisk (by poly) (by poly) hJ (by poly) (by poly) (by poly) (by poly) (by poly) hε (by poly)
    (fun i => (c i).site.J) fun i => (c i).errs

/-- The time of the classical computations in Lemma 11.6, when the objects derived from the string are at hand. -/
theorem brisk_decodeFin_of (k : Known Γ s) {t : ∀ i, Fin (s i).ψ.k → ℚ} (ht : Poly Γ t) :
    Brisk Γ (fun _ => meanAns) fun i => (s i).decodeFin (t i) := by
  classical
  have check := Poly.decide (poly_check h k)
  refine .bind (.step _ check) (.ite Poly.var.eq_true ?_ (by poly))
  enter passes hpasses decided, passed
  have c i : (s i).Check := of_decide_eq_true ((out_step.1 (decided i)).symm.trans (passed i))
  have hε := ε.poly h k.J
  keep plus := poly_plus h k
  exact (brisk_decode h c plus ht).subst (brisk_estimate h.weaken (fun p => c p.1) k.J.weaken hε.weaken .var)
    (fun _ _ _ _ => id) fun _ _ => trivial

/-- P03 Lemma 11.6, the time of the classical computations. -/
theorem brisk_decodeFin (r : ∀ i, Range (n i) (s i).δ) {t : ∀ i, Fin (s i).ψ.k → ℚ} (ht : Poly Γ t) :
    Brisk Γ (fun _ => meanAns) fun i => (s i).decodeFin (t i) :=
  .share (known h r) fun k => brisk_decodeFin_of h.weaken k ht.weaken

end Str

end QL.P03
