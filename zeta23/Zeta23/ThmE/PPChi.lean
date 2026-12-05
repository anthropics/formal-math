/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of the paper
"More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.PrimeSideB.PP
import Zeta23.ThmE.PrimeSideChi

/-!
# [prop:PP] for L(s,chi)

Corollary of `PrimeSide.prop_PP_vonMangoldt_bound` (`PrimeSideB/PP.lean`) and the filtered
`g`-sandwiches `sum_a2g_upper_filter` / `sum_a2g_lower_filter`.
-/

noncomputable section

open MeasureTheory Real Set Finset ComplexConjugate
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace ThmE

open Zeta23.PrimeSide

variable {cϱ lam : ℝ} {q : ℕ} {c : ℕ → ℂ}

/-- `Σ_{n ≤ X, (n,q)=1} Λ(n)²/n · g(log n)` — the `[prop:PP]` main-term sum for `L(s, χ)`. -/
def sumA2gCoprime (q : ℕ) (X : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => Nat.Coprime n q),
    (Λ n : ℝ) ^ 2 / n * g (Real.log n)

/-- The weighted diagonal sum equals the coprime sum, for unimodular coefficients. -/
lemma sum_w_eq_sumA2gCoprime (hc : CoeffUnimodular q c) (X : ℝ) (g : ℝ → ℝ) :
    ∑ n ∈ primeRange X, acoef n ^ 2 * ‖c n‖ ^ 2 * g (Real.log n) = sumA2gCoprime q X g := by
  unfold sumA2gCoprime
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
  by_cases hcop : Nat.Coprime n q
  · rw [if_pos hcop, hc.norm_eq n hn0 hcop, acoef_sq]; ring
  · rw [if_neg hcop, hc.toCoeffOK.vanish n hcop]; simp

section SandwichChi

/-- Upper half, over the window-generic Core layer (uses only `g ≤ A_φ ≤ (L−|y|)₊`). -/
theorem sumA2gCoprime_upper (hchebq : ChebyshevMertensCoprime q) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      sumA2gCoprime q p.X F.g ≤ p.L ^ 3 / 6 + C * p.L ^ 2) :=
  sum_a2g_upper_filter (cϱ := cϱ) (fun n => Nat.Coprime n q) hchebq.cheb2b hlam

/-- Lower half, over the FULL taper layer (needs the flat-top bound `g_lower`, absent from Core). -/
theorem sumA2gCoprime_lower (hchebq : ChebyshevMertensCoprime q) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAt cϱ lam (fun p F =>
      (p.L - 2 * p.w) ^ 3 / 6 - C * p.L ^ 2 ≤ sumA2gCoprime q p.X F.g) :=
  sum_a2g_lower_filter (cϱ := cϱ) (fun n => Nat.Coprime n q) hchebq.cheb2b hlam

end SandwichChi

section Results

/-- **prop_PP_chi, q-uniform form** (hybrid range, `[rem:otherL](i)`): corollary of
`PrimeSide.prop_PP_vonMangoldt_bound`. -/
theorem prop_PP_chi_uniform (hcheb : Zeta23.ChebyshevMertens) (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C T₀ : ℝ, ∀ (q : ℕ) (c : ℕ → ℂ), CoeffUnimodular q c →
      ∀ (p : Setting) (F : LocalFun), p.lam = lam → T₀ ≤ p.T → LocalHypsCore cϱ p F →
      |Mform F.Phi p.T (PXc c p.X) (PXc c p.X) - p.T / π * sumA2gCoprime q p.X F.g|
        ≤ C * (p.L ^ 2 * p.X) := by
  obtain ⟨C, T₀, h⟩ := prop_PP_vonMangoldt_bound (cϱ := cϱ) hcheb hMV hlam
  refine ⟨C, T₀, fun q c hc p F hplam hT hF => ?_⟩
  let c' : ℕ → ℂ := fun n => -((Λ n : ℝ) : ℂ) * c n
  have hnorm : ∀ n, ‖c' n‖ = Λ n * ‖c n‖ := fun n => by
    simp [c', abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hle : ∀ n, ‖c' n‖ ≤ Λ n := fun n => by
    rw [hnorm]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hc.toCoeffOK.norm_le n)
  have hsum : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c' n‖ ^ 2 / n * F.g (Real.log n)
      = sumA2gCoprime q p.X F.g := by
    rw [← sum_w_eq_sumA2gCoprime hc p.X F.g]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hnorm, acoef_sq]; ring
  rw [PXc_eq_PcDir, ← hsum]
  exact h c' hle p F hplam hT hF

/-- **[prop:PP] for L(s,chi)** (`[thm:E]` (iii)). -/
theorem prop_PP_chi (hcheb : Zeta23.ChebyshevMertens) (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C)
    (hc : CoeffUnimodular q c) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (PXc c p.X) (PXc c p.X) - p.T / π * sumA2gCoprime q p.X F.g|
        ≤ C * (p.L ^ 2 * p.X)) := by
  obtain ⟨C, T₀, h⟩ := prop_PP_chi_uniform (cϱ := cϱ) hcheb hMV hlam
  exact ⟨C, T₀, fun p F hplam hT hF => h q c hc p F hplam hT hF⟩

end Results

end ThmE
end Zeta23
