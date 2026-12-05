/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Zeta23.PrimeSideB.PPKernel
import Mathlib.NumberTheory.AbelSummation

/-!
# Prime side, part B/PP — paper §5 [prop:PP] (§5.4): the term 𝓜[P_X,P_X]

Consumed by `Zeta23/PrimeSideB.lean` ([thm:traces]) and `Zeta23/ThmE/PPChi.lean`:

* `prop_PP_vonMangoldt_bound`: Chebyshev specialization of `prop_PP_c` for any `‖c n‖ ≤ Λ n`.
* `prop_PP`        [prop:PP] first form (§5.4):
      𝓜[P_X,P_X] = (T/π) Σ_{n≤X} Λ(n)²/n · g(log n) + O(L²X);
* `sum_a2g_lower`, `sum_a2g_upper`  (§5.4, the "Finally" step, from [eq:gbounds]+[eq:cheb2]):
      (L−2w)³/6 − C·L² ≤ Σ_{n≤X} Λ(n)²/n · g(log n) ≤ L³/6 + C·L².
-/

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

variable {cϱ lam : ℝ}

/-- `Σ_{n ≤ X} Λ(n)²/n · g(log n)` — the sum in the first form of [prop:PP] (§5.4). -/
def sumA2g (X : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ primeRange X, (Λ n : ℝ) ^ 2 / n * g (Real.log n)

section Basics
variable {p : Setting} {F : LocalFun}

/-- `log X = L` (`X := e^L`). -/
lemma Setting.log_X (p : Setting) : Real.log p.X = p.L := Real.log_exp _

/-- `X = e^L ≥ 1 + L`; with `L ≥ 8` [eq:wrange] this gives `X ≥ 2` and `L ≤ X`. -/
lemma LocalHypsCore.L_add_one_le_X (_hF : LocalHypsCore cϱ p F) : p.L + 1 ≤ p.X :=
  Real.add_one_le_exp _

lemma LocalHypsCore.two_le_X (hF : LocalHypsCore cϱ p F) : 2 ≤ p.X := by
  linarith [hF.L_add_one_le_X, hF.eight_le_L]

lemma LocalHypsCore.L_le_X (hF : LocalHypsCore cϱ p F) : p.L ≤ p.X := by
  linarith [hF.L_add_one_le_X]

end Basics

section Sandwich
variable {p : Setting} {F : LocalFun}

/-- Generic filtered upper g-sandwich over `LocalHypsCore`: given `[eq:cheb2]` on `pred`,
`Σ_{n≤X, pred n} a_n² g(y_n) ≤ L³/6 + C·L²`. -/
theorem sum_a2g_upper_filter (pred : ℕ → Prop) [DecidablePred pred]
    (hcheb : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * (Real.log x - Real.log n)
        - Real.log x ^ 3 / 6| ≤ C * Real.log x ^ 2)
    (_hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      (∑ n ∈ (Finset.Ioc 0 ⌊p.X⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * F.g (Real.log n))
        ≤ p.L ^ 3 / 6 + C * p.L ^ 2) := by
  obtain ⟨C, hC⟩ := hcheb
  refine ⟨C, 0, fun p F _ _ hF => ?_⟩
  have hX1 : (1 : ℝ) ≤ p.X := by linarith [hF.two_le_X]
  have h1 : (∑ n ∈ (Finset.Ioc 0 ⌊p.X⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * F.g (Real.log n))
      ≤ ∑ n ∈ (Finset.Ioc 0 ⌊p.X⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * (p.L - Real.log n) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' : n ∈ primeRange p.X := (Finset.mem_filter.mp hn).1
    refine mul_le_mul_of_nonneg_left ?_ (a2_nonneg n)
    calc F.g (Real.log n) ≤ F.Aphi (Real.log n) := hF.g_le_Aphi _
      _ ≤ max (p.L - |Real.log n|) 0 := hF.Aphi_le _
      _ = p.L - Real.log n := by
          rw [abs_of_nonneg (log_nonneg_of_mem_primeRange hn'), max_eq_left]
          have := log_le_of_mem_primeRange hX1 hn'
          rw [p.log_X] at this; linarith
  have h2 := hC p.X hF.two_le_X
  rw [p.log_X] at h2
  have h3 := (abs_le.mp h2).2
  linarith

/-- Generic filtered lower g-sandwich over `LocalHyps`: given `[eq:cheb2]` on `pred`,
`(L−2w)³/6 − C·L² ≤ Σ_{n≤X, pred n} a_n² g(y_n)`. -/
theorem sum_a2g_lower_filter (pred : ℕ → Prop) [DecidablePred pred]
    (hcheb : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * (Real.log x - Real.log n)
        - Real.log x ^ 3 / 6| ≤ C * Real.log x ^ 2)
    (_hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAt cϱ lam (fun p F =>
      (p.L - 2 * p.w) ^ 3 / 6 - C * p.L ^ 2
        ≤ ∑ n ∈ (Finset.Ioc 0 ⌊p.X⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * F.g (Real.log n)) := by
  obtain ⟨C, hC⟩ := hcheb
  refine ⟨max C 0, 0, fun p F _ _ hF => ?_⟩
  set L' := p.L - 2 * p.w with hL'
  set x' := Real.exp L' with hx'
  have hL'pos : 6 ≤ L' := by have := hF.w_le; have := hF.eight_le_L; rw [hL']; linarith
  have hL'le : L' ≤ p.L := by rw [hL']; linarith [hF.one_le_w]
  have hx'2 : 2 ≤ x' := by linarith [Real.add_one_le_exp L']
  have hx'X : x' ≤ p.X := Real.exp_le_exp.mpr hL'le
  have hlogx' : Real.log x' = L' := Real.log_exp _
  have hsub : (Finset.Ioc 0 ⌊x'⌋₊).filter pred ⊆ (Finset.Ioc 0 ⌊p.X⌋₊).filter pred :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_le_floor hx'X))
  have h1 : ∑ n ∈ (Finset.Ioc 0 ⌊x'⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * (Real.log x' - Real.log n)
      ≤ ∑ n ∈ (Finset.Ioc 0 ⌊p.X⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * F.g (Real.log n) := by
    calc ∑ n ∈ (Finset.Ioc 0 ⌊x'⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * (Real.log x' - Real.log n)
        ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x'⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * F.g (Real.log n) := by
          refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (a2_nonneg n)
          have hn' : n ∈ primeRange x' := (Finset.mem_filter.mp hn).1
          calc Real.log x' - Real.log n ≤ max (p.L - 2 * p.w - |Real.log n|) 0 := by
                rw [hlogx', abs_of_nonneg (log_nonneg_of_mem_primeRange hn'), hL']
                exact le_max_left _ _
            _ ≤ F.g (Real.log n) := hF.g_lower _
      _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊p.X⌋₊).filter pred, (Λ n : ℝ) ^ 2 / n * F.g (Real.log n) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro n _ _
          exact mul_nonneg (a2_nonneg n) (le_trans (le_max_right _ _) (hF.g_lower _))
  have h2 := hC x' hx'2
  rw [hlogx'] at h2
  have h3 := (abs_le.mp h2).1
  have hCmax : C * L' ^ 2 ≤ max C 0 * p.L ^ 2 := by
    calc C * L' ^ 2 ≤ max C 0 * L' ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ max C 0 * p.L ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hL'le 2) (le_max_right _ _)
  rw [hlogx'] at h1
  linarith

theorem sum_a2g_upper' (hcheb : Zeta23.ChebyshevMertens) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      sumA2g p.X F.g ≤ p.L ^ 3 / 6 + C * p.L ^ 2) := by
  simpa [sumA2g, primeRange] using
    sum_a2g_upper_filter (cϱ := cϱ) (fun _ => True) (by simpa using hcheb.cheb2b) hlam

theorem sum_a2g_lower' (hcheb : Zeta23.ChebyshevMertens) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAt cϱ lam (fun p F =>
      (p.L - 2 * p.w) ^ 3 / 6 - C * p.L ^ 2 ≤ sumA2g p.X F.g) := by
  simpa [sumA2g, primeRange] using
    sum_a2g_lower_filter (cϱ := cϱ) (fun _ => True) (by simpa using hcheb.cheb2b) hlam

end Sandwich

section Results

/-- Chebyshev specialization of `prop_PP_c`: for any `c : ℕ → ℂ` with `∀ n, ‖c n‖ ≤ Λ n`,
`|𝓜[P_c, P_c] − (T/π) Σ ‖c_n‖²/n · g(log n)| ≤ C · L²X`, uniformly in `c`. -/
theorem prop_PP_vonMangoldt_bound (hcheb : Zeta23.ChebyshevMertens)
    (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C T₀ : ℝ, ∀ (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ Λ n) →
      ∀ (p : Setting) (F : LocalFun), p.lam = lam → T₀ ≤ p.T → LocalHypsCore cϱ p F →
      |Mform F.Phi p.T (PcDir p.X c) (PcDir p.X c)
          - p.T / π * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n * F.g (Real.log n)|
        ≤ C * (p.L ^ 2 * p.X) := by
  obtain ⟨CMV, hCMV, hMV⟩ := hMV
  obtain ⟨x₀, h1b⟩ := hcheb.cheb1b
  obtain ⟨C1d, h1d⟩ := hcheb.cheb1d
  obtain ⟨C2a, h2a⟩ := hcheb.cheb2a
  refine ⟨(1 / (2 * π ^ 2)) * ((8 + 8 * |cϱ|) * (1 / 2 + |C2a|) + (32 * π) * CMV * |C1d|
      + (2 * π / Real.log 2) * 9),
    max (2 * π * Real.exp (|x₀| / lam)) 1, fun c hc p F hplam hT hF => ?_⟩
  have hc1 : c 1 = 0 := by
    have h0 := hc 1
    rw [ArithmeticFunction.vonMangoldt_apply_one] at h0
    exact norm_le_zero_iff.mp h0
  have hT1 : 1 ≤ p.T := (le_max_right _ _).trans hT
  have hX0 : x₀ ≤ p.X := Setting.le_X_of_T (hplam ▸ hlam.1)
    (by rw [hplam]; exact (le_max_left _ _).trans hT)
  have hX2 : 2 ≤ p.X := hF.two_le_X
  have hL8 : 8 ≤ p.L := hF.eight_le_L
  have hL1 : 1 ≤ p.L := by linarith
  have hLX : p.L ≤ p.X := hF.L_le_X
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcϱ : 4 ≤ cϱ := hF.four_le_cϱ
  have hsumA : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n ≤ (1 / 2 + |C2a|) * p.L ^ 2 := by
    have hle : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Λ n : ℝ) ^ 2 / n :=
      Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc n) 2) (Nat.cast_nonneg _)
    have h2 := h2a p.X hX2
    rw [p.log_X] at h2
    have h3 := (abs_le.mp h2).2
    have h4 : C2a * p.L ≤ |C2a| * p.L ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
    linarith
  have hsumB : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 ≤ |C1d| * p.X * p.L := by
    have hle : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 ≤ ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Λ n : ℝ) ^ 2 :=
      Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hc n) 2
    have h1 := h1d p.X hX2
    rw [p.log_X] at h1
    have hXL : 0 ≤ p.X * p.L := by positivity
    calc ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 ≤ C1d * p.X * p.L := hle.trans h1
      _ = C1d * (p.X * p.L) := by ring
      _ ≤ |C1d| * (p.X * p.L) := mul_le_mul_of_nonneg_right (le_abs_self _) hXL
      _ = |C1d| * p.X * p.L := by ring
  have hsumS : (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n) ^ 2 ≤ 9 * p.X := by
    have hle : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n
        ≤ ∑ n ∈ primeRange p.X, acoef n :=
      Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (hc n) (Real.sqrt_nonneg _)
    have h1 : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n ≤ 3 * Real.sqrt p.X :=
      hle.trans (h1b p.X hX0)
    have hnn : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n :=
      Finset.sum_nonneg fun n _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    calc (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n) ^ 2
        ≤ (3 * Real.sqrt p.X) ^ 2 := pow_le_pow_left₀ hnn h1 2
      _ = 9 * p.X := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hmain := prop_PP_c hMV hCMV.le hF hT1 c hc1
  have hk : (0 : ℝ) ≤ 1 / (2 * π ^ 2) := by positivity
  have b1 : (1 / (2 * π ^ 2)) * (8 + 8 * cϱ) * p.L * (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n)
      ≤ (1 / (2 * π ^ 2)) * ((8 + 8 * |cϱ|) * (1 / 2 + |C2a|)) * (p.L ^ 2 * p.X) := by
    have hcϱ_abs : 8 + 8 * cϱ = 8 + 8 * |cϱ| := by rw [abs_of_nonneg (by linarith)]
    rw [hcϱ_abs]
    calc (1 / (2 * π ^ 2)) * (8 + 8 * |cϱ|) * p.L * (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n)
        ≤ (1 / (2 * π ^ 2)) * (8 + 8 * |cϱ|) * p.L * ((1 / 2 + |C2a|) * p.L ^ 2) := by gcongr
      _ = (1 / (2 * π ^ 2)) * ((8 + 8 * |cϱ|) * (1 / 2 + |C2a|)) * (p.L ^ 2 * p.L) := by ring
      _ ≤ (1 / (2 * π ^ 2)) * ((8 + 8 * |cϱ|) * (1 / 2 + |C2a|)) * (p.L ^ 2 * p.X) := by gcongr
  have b2 : (1 / (2 * π ^ 2)) * (32 * π) * CMV * p.L * (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2)
      ≤ (1 / (2 * π ^ 2)) * ((32 * π) * CMV * |C1d|) * (p.L ^ 2 * p.X) := by
    calc (1 / (2 * π ^ 2)) * (32 * π) * CMV * p.L * (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2)
        ≤ (1 / (2 * π ^ 2)) * (32 * π) * CMV * p.L * (|C1d| * p.X * p.L) := by gcongr
      _ = (1 / (2 * π ^ 2)) * ((32 * π) * CMV * |C1d|) * (p.L ^ 2 * p.X) := by ring
  have b3 : (1 / (2 * π ^ 2)) * (2 * π / Real.log 2) * p.L
        * (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n) ^ 2
      ≤ (1 / (2 * π ^ 2)) * ((2 * π / Real.log 2) * 9) * (p.L ^ 2 * p.X) := by
    have hLL : p.L ≤ p.L ^ 2 := by nlinarith
    calc (1 / (2 * π ^ 2)) * (2 * π / Real.log 2) * p.L
          * (∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / Real.sqrt n) ^ 2
        ≤ (1 / (2 * π ^ 2)) * (2 * π / Real.log 2) * p.L * (9 * p.X) := by gcongr
      _ = (1 / (2 * π ^ 2)) * ((2 * π / Real.log 2) * 9) * (p.L * p.X) := by ring
      _ ≤ (1 / (2 * π ^ 2)) * ((2 * π / Real.log 2) * 9) * (p.L ^ 2 * p.X) := by gcongr
  calc _ ≤ _ := hmain
    _ ≤ _ := add_le_add (add_le_add b1 b2) b3
    _ = _ := by ring

/-- **[prop:PP], first form** (§5.4, verbatim):
"𝓜[P_X,P_X] = (T/π) Σ_{n≤X} Λ(n)²/n · g(log n) + O(L²X)". -/
theorem prop_PP (hcheb : Zeta23.ChebyshevMertens) (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (Zeta23.PX p.X) (Zeta23.PX p.X) - p.T / π * sumA2g p.X F.g|
        ≤ C * (p.L ^ 2 * p.X)) := by
  obtain ⟨C, T₀, h⟩ := prop_PP_vonMangoldt_bound (cϱ := cϱ) hcheb hMV hlam
  refine ⟨C, T₀, fun p F hplam hT hF => ?_⟩
  let c : ℕ → ℂ := fun n => -((Λ n : ℝ) : ℂ)
  have hnorm : ∀ n, ‖c n‖ = Λ n := fun n => by
    simp [c, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hPX : Zeta23.PX p.X = PcDir p.X c := by
    funext τ; simp [PX_eq, PcDir, c, primeRange, acoef, ycoef, div_eq_mul_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hsum : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ ^ 2 / n * F.g (Real.log n) = sumA2g p.X F.g := by
    unfold sumA2g primeRange; exact Finset.sum_congr rfl fun n _ => by rw [hnorm]
  dsimp only
  rw [hPX, ← hsum]
  exact h c (fun n => (hnorm n).le) p F hplam hT hF

/-- **[prop:PP], the g-sandwich, lower half** (§5.4, verbatim). -/
theorem sum_a2g_lower (hcheb : Zeta23.ChebyshevMertens) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAt cϱ lam (fun p F =>
      (p.L - 2 * p.w) ^ 3 / 6 - C * p.L ^ 2 ≤ sumA2g p.X F.g) :=
  sum_a2g_lower' hcheb hlam

/-- **[prop:PP], the g-sandwich, upper half** (§5.4, verbatim). -/
theorem sum_a2g_upper (hcheb : Zeta23.ChebyshevMertens) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      sumA2g p.X F.g ≤ p.L ^ 3 / 6 + C * p.L ^ 2) :=
  sum_a2g_upper' hcheb hlam

/-- **General Abel summation against a continuous density `ρ` and error majorant `E`.**
If `c 0 = 0`, `|Σ_{k ≤ t} c_k − ∫_0^{log t} ρ| ≤ E(log t)` on `(1, e^L]`, and `g ∈ C¹` with
`|g'| ≤ 2` and `g ≡ 0` on `[L, ∞)`, then
`|Σ_{n ≤ e^L} c_n g(log n) − ∫_0^L g(y) ρ(y) dy| ≤ 2 · ∫_0^L E(y) dy`. -/
theorem abel_sum_density_general {c : ℕ → ℝ} (hc0 : c 0 = 0)
    {ρ E : ℝ → ℝ} (hρ : Continuous ρ) (hE : Continuous E)
    {L : ℝ} (hL : 0 < L)
    (hS : ∀ t ∈ Set.Ioc (1 : ℝ) (Real.exp L),
      |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k) - ∫ y in (0 : ℝ)..Real.log t, ρ y| ≤ E (Real.log t))
    {g : ℝ → ℝ} (hgd : Differentiable ℝ g) (hg'c : Continuous (deriv g))
    (hg'le : ∀ y : ℝ, |deriv g y| ≤ 2) (hgsupp : ∀ y : ℝ, L ≤ y → g y = 0) :
    |(∑ n ∈ Finset.Ioc 0 ⌊Real.exp L⌋₊, c n * g (Real.log n))
        - ∫ y in (0 : ℝ)..L, g y * ρ y| ≤ 2 * ∫ y in (0 : ℝ)..L, E y := by
  classical
  set X := Real.exp L with hX
  have hX1 : 1 < X := by rw [hX]; exact Real.one_lt_exp_iff.2 hL
  have hlogX : Real.log X = L := by rw [hX, Real.log_exp]
  set f : ℝ → ℝ := fun t => g (Real.log t) with hfdef
  have hfderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (deriv g (Real.log t) / t) t := fun t ht => by
    simpa [hfdef, Function.comp_def, div_eq_mul_inv] using
      ((hgd (Real.log t)).hasDerivAt).comp t (Real.hasDerivAt_log ht.ne')
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) X, DifferentiableAt ℝ f t := fun t ht =>
    (hfderiv t (by linarith [ht.1])).differentiableAt
  have hderiv_eq : Set.EqOn (deriv f) (fun t => deriv g (Real.log t) / t) (Set.Icc (1 : ℝ) X) :=
    fun t ht => (hfderiv t (by linarith [ht.1])).deriv
  have hlogcont_pos : ContinuousOn Real.log {t : ℝ | 0 < t} :=
    Real.continuousOn_log.mono fun t ht => ne_of_gt ht
  have hlogcont : ContinuousOn Real.log (Set.Icc (1 : ℝ) X) :=
    hlogcont_pos.mono fun t ht => show (0 : ℝ) < t by linarith [ht.1]
  have hinvcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc (1 : ℝ) X) :=
    continuousOn_inv₀.mono fun t ht => by have : (1 : ℝ) ≤ t := ht.1; exact ne_of_gt (by linarith)
  have hint : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) X) := by
    apply IntegrableOn.congr_fun _ (fun t ht => (hderiv_eq ht).symm) measurableSet_Icc
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    simp_rw [div_eq_mul_inv]
    exact (hg'c.comp_continuousOn hlogcont).mul hinvcont
  have hsubst : ∀ {h : ℝ → ℝ}, Continuous h →
      ∫ t in (1 : ℝ)..X, h (Real.log t) / t = ∫ y in (0 : ℝ)..L, h y := by
    intro h hh
    have himg : Real.exp '' Set.uIcc (0 : ℝ) L ⊆ {t : ℝ | 0 < t} := by
      rintro t ⟨y, _, rfl⟩; exact Real.exp_pos y
    have hcont : ContinuousOn (fun t => h (Real.log t) / t) {t : ℝ | 0 < t} :=
      (hh.comp_continuousOn hlogcont_pos).div continuousOn_id fun t ht => ne_of_gt ht
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (f := Real.exp) (f' := Real.exp)
      (g := fun t => h (Real.log t) / t) (a := (0 : ℝ)) (b := L)
      (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn (hcont.mono himg)
    rw [Real.exp_zero, show Real.exp L = X from rfl] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Function.comp_apply, Real.log_exp]
    have he : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    field_simp
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 (f := f) X hdiff hint
  have hfX : f X = 0 := by show g (Real.log X) = 0; rw [hlogX]; exact hgsupp L le_rfl
  rw [hfX, zero_mul, zero_sub] at habel
  have hsum_eq : (∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, c n * g (Real.log n)) =
      ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, f k * c k := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc0, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun n _ => by rw [hfdef, mul_comm]
  have hSIoc : ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = ∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k := fun t => by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc0, zero_add]
  set Iρ : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..u, ρ y with hIρ
  have hIρderiv : ∀ u, HasDerivAt Iρ (ρ u) u := fun u =>
    (hρ.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hIρcont : Continuous Iρ := continuous_iff_continuousAt.2 fun u => (hIρderiv u).continuousAt
  set M : ℝ → ℝ := fun t => Iρ (Real.log t)
  have hi1 : IntegrableOn (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc (1 : ℝ) X) :=
    (integrableOn_mul_sum_Icc c (by norm_num : (0 : ℝ) ≤ 1) hint).mono_set Set.Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun t => deriv f t * M t) (Set.Ioc (1 : ℝ) X) :=
    (hint.mul_continuousOn (hIρcont.comp_continuousOn hlogcont) isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have herr : |(∫ t in Set.Ioc (1 : ℝ) X, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      - ∫ t in Set.Ioc (1 : ℝ) X, deriv f t * M t| ≤ 2 * ∫ y in (0 : ℝ)..L, E y := by
    rw [← integral_sub hi1 hi2]
    have hmajint : IntegrableOn (fun t : ℝ => 2 * (E (Real.log t) / t)) (Set.Ioc (1 : ℝ) X) := by
      refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      simp_rw [div_eq_mul_inv]
      exact continuousOn_const.mul ((hE.comp_continuousOn hlogcont).mul hinvcont)
    have hptw : ∀ t ∈ Set.Ioc (1 : ℝ) X,
        |deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - deriv f t * M t| ≤
          2 * (E (Real.log t) / t) := fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hfdabs : |deriv f t| ≤ 2 / t := by
        rw [hderiv_eq ⟨ht.1.le, ht.2⟩, abs_div, abs_of_pos ht0]
        exact div_le_div_of_nonneg_right (hg'le _) ht0.le
      rw [← mul_sub, abs_mul, hSIoc t]
      calc |deriv f t| * |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k) - M t|
          ≤ (2 / t) * E (Real.log t) :=
            mul_le_mul hfdabs (hS t ht) (abs_nonneg _) (by positivity)
        _ = 2 * (E (Real.log t) / t) := by ring
    calc |∫ t in Set.Ioc (1 : ℝ) X, (deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - deriv f t * M t)|
        ≤ ∫ t in Set.Ioc (1 : ℝ) X, 2 * (E (Real.log t) / t) :=
          abs_integral_le_integral_abs.trans
            (setIntegral_mono_on (hi1.sub hi2).abs hmajint measurableSet_Ioc hptw)
      _ = 2 * ∫ t in (1 : ℝ)..X, E (Real.log t) / t := by
          rw [← intervalIntegral.integral_of_le hX1.le, intervalIntegral.integral_const_mul]
      _ = 2 * ∫ y in (0 : ℝ)..L, E y := by rw [hsubst hE]
  have hmain : ∫ t in Set.Ioc (1 : ℝ) X, deriv f t * M t = -∫ y in (0 : ℝ)..L, g y * ρ y := by
    rw [← intervalIntegral.integral_of_le hX1.le,
      intervalIntegral.integral_congr (g := fun t => (deriv g (Real.log t) * Iρ (Real.log t)) / t)
        (fun t ht => by
          rw [Set.uIcc_of_le hX1.le] at ht
          simp only [M, hderiv_eq ht]; ring),
      hsubst (h := fun y => deriv g y * Iρ y) (hg'c.mul hIρcont)]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := g) (u' := deriv g) (v := Iρ) (v' := ρ)
      (fun y _ => (hgd y).hasDerivAt) (fun y _ => hIρderiv y)
      (hg'c.intervalIntegrable 0 L) (hρ.intervalIntegrable 0 L)
    rw [hgsupp L le_rfl, show Iρ 0 = 0 by simp [hIρ]] at hparts
    linarith
  rw [hsum_eq, habel, show -(∫ t in Set.Ioc (1 : ℝ) X, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      - ∫ y in (0 : ℝ)..L, g y * ρ y
      = -((∫ t in Set.Ioc (1 : ℝ) X, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
          - ∫ t in Set.Ioc (1 : ℝ) X, deriv f t * M t) by rw [hmain]; ring,
    abs_neg]
  exact herr

end Results

end PrimeSide
end Zeta23
