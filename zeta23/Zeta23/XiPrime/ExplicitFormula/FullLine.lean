/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ExplicitFormula/FullLine.lean — (EF1) the R → ∞ limit, GENERIC in the function f.

For an ENTIRE f with: logDeriv f (1−s) = −logDeriv f s; all zeros in 1−c < Re s < c; good heights
R_j ∈ [j+j₀, j+j₀+1] with f ≠ 0 and ‖f′/f‖ ≤ C log²(j+j₀+3) on Im s = ±R_j, 1−c ≤ Re ≤ c; and a line
bound ‖f′/f(c+it)‖ ≤ M log(2+|t|), the rectangle identity (Contour.lean) passes to the limit:
    (1/2π) ∫ [H(c+it) + H(1−c−it)] · f′/f(c+it) dt = Σ'_ρ ord_ρ(f) · H(ρ)      (H = WeilEF.Hfn k),
the horizontal sides vanishing (‖H‖ ≤ C_H/(1+R²) on −1 ≤ Re ≤ 2, WeilEF.norm_Hfn_le), the left vertical
folding onto the right one by the symmetry, and the finite zero sums exhausting the (assumed absolutely
convergent) tsum.  Pattern: Zeta23/WeilEF/{FullLine,Horizontal,ZeroSumLimit,FullLineAssembly}.lean.
Instances (§ Instances): f = s(s−1) → rational_line;  f = ξ′ → (EF1) full_line_identity.
-/
import Zeta23.XiPrime.ExplicitFormula.Contour
import Zeta23.XiPrime.ZeroCount.GoodHeights
import Zeta23.XiPrime.ExplicitFormula.LineBound
import Zeta23.WeilEF.ZeroSummabilityGen

noncomputable section

namespace Zeta23
namespace XiPrime

open Complex Topology Filter Set MeasureTheory
open Zeta23.WeilEF (Hfn norm_Hfn_le continuous_Hfn_line continuous_Hfn_reflect one_sub_cast)

/-! ## Generic majorants & full-line identity -/

section Generic

variable {f : ℂ → ℂ} {k : ℝ → ℂ} {c : ℝ}

/-- the two-sided weight `t ↦ H(c+it) + H(1−c−it)` is continuous. -/
theorem continuous_weight (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (c : ℝ) :
    Continuous (fun t : ℝ => Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) :=
  (continuous_Hfn_line hk hkc c).add (continuous_Hfn_reflect hk hkc c)

/-- the two-sided weight decays like 1/(1+t²) when −1 ≤ 1−c and c ≤ 2. -/
theorem norm_weight_le (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (hc0 : -1 ≤ c) (hc2 : c ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)‖ ≤ C / (1 + t ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := norm_Hfn_le hk hkc
  refine ⟨2 * C, by positivity, fun t => ?_⟩
  have h1 := hC c t hc0 hc2
  have h2 := hC (1 - c) (-t) (by linarith) (by linarith)
  rw [← one_sub_cast, neg_sq] at h2
  calc ‖Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)‖
      ≤ ‖Hfn k ((c : ℂ) + t * I)‖ + ‖Hfn k (1 - c - t * I)‖ := norm_add_le _ _
    _ ≤ C / (1 + t ^ 2) + C / (1 + t ^ 2) := add_le_add h1 h2
    _ = (2 * C) / (1 + t ^ 2) := by ring

private lemma continuous_logDeriv_line (hf : Differentiable ℂ f) (σ : ℝ)
    (hne : ∀ t : ℝ, f ((σ : ℂ) + t * I) ≠ 0) :
    Continuous (fun t : ℝ => logDeriv f ((σ : ℂ) + t * I)) := by
  have hline : Continuous (fun t : ℝ => ((σ : ℂ) + t * I)) := by fun_prop
  have hd : Differentiable ℂ (deriv f) := fun z => (hf.analyticAt z).deriv.differentiableAt
  simp_rw [logDeriv_apply]
  exact (hd.continuous.comp hline).div (hf.continuous.comp hline) hne

/-- **Generic full-line identity.**  f entire, logDeriv f (1−s) = −logDeriv f s, all zeros of f
(the set Zset) in the open strip 1−c < Re < c (1/2 < c ≤ 2), good heights with a log² bound for f′/f on
the horizontal segments, a log bound for f′/f on Re s = c, and absolute convergence of the zero sum.
Then  (1/2π) ∫ [H(c+it) + H(1−c−it)]·f′/f(c+it) dt = Σ'_{ρ ∈ Zset} ord_ρ(f)·H(ρ). -/
theorem full_line_identity_of (hf : Differentiable ℂ f) (hc : 1 / 2 < c) (hc2 : c ≤ 2)
    (hsymm : ∀ s, logDeriv f (1 - s) = -logDeriv f s)
    {Zset : Set ℂ} (hZ : ∀ s, f s = 0 ↔ s ∈ Zset) (hstrip : ∀ ρ ∈ Zset, 1 - c < ρ.re ∧ ρ.re < c)
    (hGH : ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
      ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c →
        f s ≠ 0 ∧ ‖logDeriv f s‖ ≤ C * (Real.log ((j : ℝ) + 3)) ^ 2)
    (hline : ∃ M : ℝ, ∀ t : ℝ, ‖logDeriv f ((c : ℂ) + t * I)‖ ≤ M * Real.log (2 + |t|))
    (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    (hsum : Summable (fun ρ : Zset => (analyticOrderNatAt f ρ : ℂ) * Hfn k ρ)) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv f ((c : ℂ) + t * I))
      = ∑' ρ : Zset, (analyticOrderNatAt f ρ : ℂ) * Hfn k ρ := by
  have hcc : 1 - c < c := by linarith
  have hne : ∀ t : ℝ, f ((c : ℂ) + t * I) ≠ 0 := fun t h0 => by
    have h := (hstrip _ ((hZ _).mp h0)).2; simp at h
  have hLc := continuous_logDeriv_line hf c hne
  obtain ⟨Cg, hCg, j₀, hGH'⟩ := hGH
  obtain ⟨R, hR⟩ := Zeta23.WeilEF.exists_heights_reindex
    (P := fun x R => ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c →
      f s ≠ 0 ∧ ‖logDeriv f s‖ ≤ Cg * (Real.log x) ^ 2)
    (j₀ := j₀) (m := j₀ + 1) (by omega) hGH'
  have hRge : ∀ j : ℕ, (j : ℝ) ≤ R j := fun j => by
    linarith [(hR j).1, (Nat.cast_nonneg (j₀ + 1) : (0 : ℝ) ≤ ((j₀ + 1 : ℕ) : ℝ))]
  have hRmono : Monotone R :=
    Zeta23.WeilEF.monotone_of_unit_intervals (m := ((j₀ + 1 : ℕ) : ℝ)) fun j => ⟨(hR j).1, (hR j).2.1⟩
  choose Z hZc hE using fun j : ℕ =>
    rectangle_identity_of hf (differentiable_Hfn hk hkc) hcc hZ hstrip
      ((Nat.cast_nonneg j).trans (hRge j)) (fun s him h1 h2 => ((hR j).2.2 s him h1 h2).1)
  obtain ⟨hHtop, hHbot⟩ := Zeta23.WeilEF.horizontal_vanish_of_log_sq (f := f) hk hkc hcc.le hc2 hCg.le
    le_rfl (j₀ := j₀ + 1) (by omega) fun j =>
    ⟨(hR j).1, fun s him h1 h2 => by simpa only [one_mul] using ((hR j).2.2 s him h1 h2).2⟩
  have hVfold : ∀ j : ℕ,
      VIntegral (fun s => Hfn k s * logDeriv f s) c (-R j) (R j)
        - VIntegral (fun s => Hfn k s * logDeriv f s) (1 - c) (-R j) (R j)
      = I • ∫ t in (-R j)..R j, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
          * logDeriv f ((c : ℂ) + t * I) := fun j => by
    rw [Zeta23.WeilEF.verticals_fold_of hk hkc hLc hLc (fun y => by
      rw [show ((1 - c : ℝ) : ℂ) + y * I = 1 - ((c : ℂ) + ((-y : ℝ) : ℂ) * I) by push_cast; ring, hsymm]) (R j)]
    congr 1; exact intervalIntegral.integral_congr fun t _ => by ring
  have hInt : Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
      * logDeriv f ((c : ℂ) + t * I)) := by
    obtain ⟨C, hC0, hC⟩ := norm_weight_le hk hkc (by linarith) hc2
    obtain ⟨M, hM⟩ := hline
    exact Zeta23.WeilEF.integrable_decay_mul_log (continuous_weight hk hkc c) hLc hC0 hC
      (le_max_right M 0) fun t => (hM t).trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
        (Real.log_nonneg (by linarith [abs_nonneg t])))
  exact Zeta23.WeilEF.full_line_limit_of hE hVfold hHtop hHbot
    (Zeta23.WeilEF.tendsto_intervalIntegral_of_integrable hInt hRge)
    (Zeta23.WeilEF.zero_sum_limit_of (fun ρ => (analyticOrderNatAt f ρ : ℂ) * Hfn k ρ)
      hsum hRmono hRge hZc)

end Generic

/-! ## Instances -/

section Rational

/-- The rational-line identity (cf. `rational_line`) via `f(s) = s(s−1)` on rectangles `[1−c, c] × [−(j+1), j+1]`:
`(1/2π)∫[H(c+it)+H(1−c−it)]·(1/(c+it) + 1/(c+it−1)) dt = H(0) + H(1)`. -/
theorem rational_line_inst {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * (1 / ((c : ℂ) + t * I) + 1 / ((c : ℂ) + t * I - 1))) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * (1 / ((c : ℂ) + t * I) + 1 / ((c : ℂ) + t * I - 1)))
      = Hfn k 0 + Hfn k 1 := by
  let f : ℂ → ℂ := fun s => s * (s - 1)
  have hf : Differentiable ℂ f := by fun_prop
  have hlog : ∀ s, logDeriv f s = (2 * s - 1) / (s * (s - 1)) := fun s => by
    have hd : HasDerivAt f (2 * s - 1) s :=
      ((hasDerivAt_id s).fun_mul ((hasDerivAt_id s).sub_const 1)).congr_deriv (by simp only [id]; ring)
    rw [logDeriv_apply, hd.deriv]
  have hlog_eq : ∀ {s : ℂ}, s ≠ 0 → s ≠ 1 → logDeriv f s = 1 / s + 1 / (s - 1) := fun {s} h0 h1 => by
    have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [hlog]; field_simp; ring
  have hlog_line : ∀ t : ℝ, logDeriv f ((c : ℂ) + t * I)
      = 1 / ((c : ℂ) + t * I) + 1 / ((c : ℂ) + t * I - 1) := fun t =>
    hlog_eq (fun h => by have := congrArg Complex.re h; simp at this; linarith)
      (fun h => by have := congrArg Complex.re h; simp at this; linarith)
  have hne : ∀ t : ℝ, f ((c : ℂ) + t * I) ≠ 0 := fun t h => by
    simp only [f, mul_eq_zero, sub_eq_zero] at h
    rcases h with h | h <;> (have := congrArg Complex.re h; simp at this; linarith)
  have hbdd : ∀ t : ℝ, ‖logDeriv f ((c : ℂ) + t * I)‖ ≤ 1 / c + 1 / (c - 1) := fun t => by
    rw [hlog_line t]
    exact (norm_add_le _ _).trans (by
      simpa only [norm_div, norm_one] using add_le_add
        (one_div_le_one_div_of_le (by linarith) (by simpa using Complex.re_le_norm ((c : ℂ) + t * I)))
        (one_div_le_one_div_of_le (by linarith) (by simpa using Complex.re_le_norm ((c : ℂ) + t * I - 1))))
  obtain ⟨C, _, hC⟩ := norm_weight_le hk hkc (by linarith) (by linarith)
  have hintF : Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
      * logDeriv f ((c : ℂ) + t * I)) :=
    Zeta23.WeilEF.integrable_decay_mul_bdd (continuous_weight hk hkc c) (continuous_logDeriv_line hf c hne) hC hbdd
  have hsymm : ∀ s, logDeriv f (1 - s) = -logDeriv f s := fun s => by
    rw [hlog, hlog, ← neg_div, show (1 - s) * (1 - s - 1) = s * (s - 1) by ring]; congr 1; ring
  let S : Finset ℂ := {0, 1}
  have hZ : ∀ s, f s = 0 ↔ s ∈ (S : Set ℂ) := fun s => by simp [f, S, sub_eq_zero]
  have hstrip : ∀ ρ ∈ (S : Set ℂ), 1 - c < ρ.re ∧ ρ.re < c := fun ρ hρ => by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
    rcases hρ with rfl | rfl <;> (simp; constructor <;> linarith)
  have hord0 : analyticOrderNatAt f 0 = 1 := by
    have h : analyticOrderAt f 0 = (1 : ℕ) := (hf.analyticAt 0).analyticOrderAt_eq_natCast.mpr
      ⟨fun z => z - 1, by fun_prop, by simp, Eventually.of_forall fun z => by simp [f]⟩
    simp [analyticOrderNatAt, h]
  have hord1 : analyticOrderNatAt f 1 = 1 := by
    have h : analyticOrderAt f 1 = (1 : ℕ) := (hf.analyticAt 1).analyticOrderAt_eq_natCast.mpr
      ⟨fun z => z, by fun_prop, by simp, Eventually.of_forall fun z => by simp [f, mul_comm]⟩
    simp [analyticOrderNatAt, h]
  have hGH : ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
      ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c →
        f s ≠ 0 ∧ ‖logDeriv f s‖ ≤ C * (Real.log ((j : ℝ) + 3)) ^ 2 :=
    ⟨2, by norm_num, 1, fun j hj => ⟨j, le_rfl, by linarith, fun s him _ _ => by
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have habs : |s.im| = j := by
        rcases him with h | h <;> (rw [h]; simp [abs_of_pos (by linarith : (0 : ℝ) < j)])
      have hs : s.im ≠ 0 := fun h => by rw [h, abs_zero] at habs; linarith
      have hlog1 : 1 ≤ Real.log ((j : ℝ) + 3) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      refine ⟨fun h0 => by
        simp only [f, mul_eq_zero, sub_eq_zero] at h0; rcases h0 with rfl | rfl <;> exact hs (by simp), ?_⟩
      rw [hlog_eq (fun h => hs (by simp [h])) (fun h => hs (by simp [h]))]
      have h1 : ‖1 / s‖ ≤ 1 := by
        rw [norm_div, norm_one, div_le_one (by linarith [habs ▸ Complex.abs_im_le_norm s])]
        linarith [habs ▸ Complex.abs_im_le_norm s]
      have h2 : ‖1 / (s - 1)‖ ≤ 1 := by
        have : (j : ℝ) ≤ ‖s - 1‖ := by simpa [habs] using Complex.abs_im_le_norm (s - 1)
        rw [norm_div, norm_one, div_le_one (by linarith)]; linarith
      nlinarith [norm_add_le (1 / s) (1 / (s - 1))]⟩⟩
  have hline : ∃ M : ℝ, ∀ t : ℝ, ‖logDeriv f ((c : ℂ) + t * I)‖ ≤ M * Real.log (2 + |t|) :=
    ⟨(1 / c + 1 / (c - 1)) / Real.log 2, fun t => by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hc0 : 0 < c := by linarith
      have hc1' : 0 < c - 1 := by linarith
      calc ‖logDeriv f ((c : ℂ) + t * I)‖ ≤ 1 / c + 1 / (c - 1) := hbdd t
        _ = (1 / c + 1 / (c - 1)) / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
        _ ≤ (1 / c + 1 / (c - 1)) / Real.log 2 * Real.log (2 + |t|) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith [abs_nonneg t])) (by positivity)⟩
  have hsum : Summable (fun ρ : (S : Set ℂ) => (analyticOrderNatAt f ρ : ℂ) * Hfn k ρ) :=
    summable_of_hasFiniteSupport
      (S.attach.finite_toSet.subset fun ρ _ => Finset.mem_coe.mpr (Finset.mem_attach S ρ))
  have hid := full_line_identity_of hf (by linarith) (by linarith) hsymm hZ hstrip hGH hline hk hkc hsum
  change _ = ∑' (ρ : S), (analyticOrderNatAt f ρ : ℂ) * Hfn k ρ at hid
  rw [tsum_eq_sum (s := S.attach) (fun ρ hρ => (hρ (Finset.mem_attach S ρ)).elim),
    Finset.sum_attach S (fun ρ => (analyticOrderNatAt f ρ : ℂ) * Hfn k ρ),
    show S = {0, 1} from rfl, Finset.sum_pair zero_ne_one, hord0, hord1, Nat.cast_one, one_mul, one_mul] at hid
  simp_rw [hlog_line] at hintF hid
  exact ⟨hintF, hid⟩

end Rational

section XiDeriv

/-! ### f = ξ′: (EF1) [XF′ Prop. 4.1] -/

open Zeta23.WeilEF (EF_zero_sum_summable_gen)

/-- **(EF1) on a general line Re s = c ∈ (1, 3/2]**, conditional on (F2), with the line bound
‖ξ″/ξ′(c+it)‖ ≤ M log(2+|t|) as an explicit hypothesis (in tree only for c = 5/4:
LineBound.norm_logDeriv_xiDeriv_line).  Good heights: ZeroCount.xiDeriv_good_heights;
absolute convergence: WeilEF.EF_zero_sum_summable_gen plus the local zero count. -/
theorem full_line_identity_gen (hF2 : XiDerivZerosInStrip) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2)
    (hline : ∃ M : ℝ, ∀ t : ℝ, ‖logDeriv xiDeriv ((c : ℂ) + t * I)‖ ≤ M * Real.log (2 + |t|)) :
    Summable (fun ρ : {ρ : ℂ | IsXiDerivZero ρ} => (xiDerivMult (ρ : ℂ) : ℂ) * Hfn k ρ) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv xiDeriv ((c : ℂ) + t * I))
      = ∑' ρ : {ρ : ℂ | IsXiDerivZero ρ}, (xiDerivMult (ρ : ℂ) : ℂ) * Hfn k ρ := by
  have hs : XiDerivSeam := xiDerivSeam_of_strip hF2
  obtain ⟨A₀, hA₀, hloc⟩ := (xiDeriv_riemannVonMangoldt hF2 hs).local_count
  have hsum : Summable (fun ρ : {ρ : ℂ | IsXiDerivZero ρ} => (xiDerivMult (ρ : ℂ) : ℂ) * Hfn k ρ) :=
    EF_zero_sum_summable_gen (xiDerivZeros hF2 hs) hA₀ hloc hk hkc
  refine ⟨hsum, ?_⟩
  have hGH' : ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
      ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c →
        xiDeriv s ≠ 0 ∧ ‖logDeriv xiDeriv s‖ ≤ C * (Real.log ((j : ℝ) + 3)) ^ 2 := by
    obtain ⟨C, hC, j₀, h⟩ := ZeroCount.xiDeriv_good_heights hF2
    exact ⟨C, hC, j₀, fun j hj => let ⟨R, h1, h2, h3⟩ := h j hj; ⟨R, h1, h2, fun s him hr1 hr2 => h3 s him (by linarith) (by linarith)⟩⟩
  exact full_line_identity_of xiDeriv_differentiable (by linarith) (by linarith)
    logDeriv_xiDeriv_one_sub (Zset := {ρ : ℂ | IsXiDerivZero ρ}) (fun _ => Iff.rfl)
    (fun ρ hρ => ⟨by linarith [(hF2 ρ hρ).1], by linarith [(hF2 ρ hρ).2]⟩) hGH'
    hline hk hkc hsum

/-- **(EF1) The full-line identity for ξ″/ξ′** [XF′ Prop. 4.1] on the line Re s = 5/4,
conditional on (F2) only:  Σ'_{ξ′(ρ)=0} m_ρ H(ρ) converges absolutely and equals
(1/2π) ∫ [H(5/4+it) + H(−1/4−it)]·ξ″/ξ′(5/4+it) dt.  No pole terms: ξ′ is entire. -/
theorem full_line_identity (hF2 : XiDerivZerosInStrip) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) :
    Summable (fun ρ : {ρ : ℂ | IsXiDerivZero ρ} => (xiDerivMult (ρ : ℂ) : ℂ) * Hfn k ρ) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k (((5 / 4 : ℝ) : ℂ) + t * I)
        + Hfn k (1 - (5 / 4 : ℝ) - t * I)) * logDeriv xiDeriv (((5 / 4 : ℝ) : ℂ) + t * I))
      = ∑' ρ : {ρ : ℂ | IsXiDerivZero ρ}, (xiDerivMult (ρ : ℂ) : ℂ) * Hfn k ρ := by
  obtain ⟨C, _, hC⟩ := norm_logDeriv_xiDeriv_line hF2
  exact full_line_identity_gen hF2 hk hkc (by norm_num) (by norm_num) ⟨C, hC⟩

end XiDeriv

end XiPrime
end Zeta23
