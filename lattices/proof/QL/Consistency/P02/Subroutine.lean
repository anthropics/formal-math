/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.PartThree.Classical
public import QL.P02.PartThree.Gap
import QL.Text.Alg.Runs.History
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Part 3: the subroutine is called only on inputs for which its numbers and circuits are specified

`Precision.Allowed`, `Rounding.Makes` and `Writer.Decodes` bind the choices for inputs with `Job.Ok`. Whatever numbers
are picked in their windows and whatever the subroutine answers, the algorithms call it on such inputs only. -/

public section

namespace QL.P02

open Real Common End

attribute [local instance] Ties.upward

variable [picks : Picks] {n : ℕ} {I : Lwe} {ε₁ : ℚ}

/-- The parameters for a distinguisher. -/
theorem End.Lwe.Numbers.ok_forTest (allowed : Picks.Allowed constC) (h : I.Numbers n) (hε : 0 < ε₁ ∧ ε₁ < 1) :
    (I.forTest n ε₁).Ok n := by
  have count_nonneg := (Nat.cast_nonneg _).trans (allowed.count _ h.δ_mem.1 h.δ_mem.2).2
  exact ⟨h.nums h.m_pos (by linarith) ⟨by linarith [h.δ_mem.1], h.δ_mem.2⟩ (allowed.eps I n h) hε, h.le_k⟩

/-- The parameters for a solver. -/
theorem End.Lwe.Numbers.ok_forSolver (allowed : Picks.Allowed constC) (h : I.Numbers n) (hε : 0 < ε₁ ∧ ε₁ < 1) :
    (I.forSolver n ε₁).Ok n := by
  have m_le : ((I.m + Picks.count I.δ : ℕ) : ℝ) ≤ I.m + 2 * (solverC * log (2 / I.δ)) := by
    push_cast
    linarith [(allowed.count _ h.δ_mem.1 h.δ_mem.2).2]
  exact ⟨h.nums (δ' := 0.8 * I.δ) (le_add_right h.m_pos) m_le ⟨le_rfl, by linarith [h.δ_mem.2]⟩
    (allowed.eps I n h) hε, h.le_k⟩

/-- The numbers of Corollary 18.2, for every prime that is found. -/
theorem GapOk.numbers_gapInput (allowed : Picks.Allowed constC) {m q : ℕ} {γ : ℚ} (h : GapOk n m γ)
    (hq : GapPrime m γ q) [NeZero q] : (gapInput n m q γ).Numbers n := by
  have γ_pos : (0 : ℝ) < γ := mod_cast one_pos.trans_le h.γ_mem.1
  have pos : 0 < 1.5 * γ * √m := by positivity
  obtain ⟨lower, upper⟩ := allowed.alpha m γ h.m_ge h.γ_mem.1
  exact h.numbers_of_window ⟨(div_le_iff₀ pos).2 lower, (le_div_iff₀ pos).2 upper⟩ hq _

variable {P : Par}

/-- A call on independent vectors and a positive width. -/
theorem Par.Ok.call (allowed : Picks.Allowed constC) (ok : P.Ok n) {x : List (QVec n) × ℚ} (hx : PairOk x) :
    (P.call x).Ok where
  toNums := ok.toNums
  ne := hx.1.ne
  indep := hx.1.indep
  rank := hx.1.indep.length_le.trans ok.le_k
  ϱ_pos := by
    have lower := (allowed.rho _ _ ok.small.1 ok.small.2 hx.2).1
    exact mod_cast (mul_pos two_pos (ok.eta_mul_pos hx.2)).trans_le lower
  prec := le_rfl

/-- CONSISTENCY: the calls of the algorithms of Theorems C and 18.1, Corollary 18.2 and Proposition 23.1. -/
theorem Par.Ok.asks (allowed : Picks.Allowed constC) (ok : P.Ok n) {B : RatMatrix n n}
    (hB : Common.HasIndependentColumns B) {s : ℚ} (hs : 0 < s) :
    (scalesOn B).Asks ⊤ (P.call · |>.Ok) ∧ (sides B (Picks.scale P.ε s)).Asks ⊤ (P.call · |>.Ok) ∧
      (oneCut B (Picks.scale P.ε s)).Asks ⊤ (P.call · |>.Ok) ∧ (allCuts (cols B)).Asks ⊤ (P.call · |>.Ok) := by
  have indep : Indep (cols B) := indep_cols.2 hB
  have scale_pos : 0 < Picks.scale P.ε s := by
    have lower : (s : ℝ) ≤ integerSmoothing P.ε * Picks.scale P.ε s := (allowed.scale _ _ ok.small.1 ok.small.2 hs).1
    exact mod_cast (mul_pos_iff_of_pos_left (etaZ_pos ok.ε_pos)).1 ((Rat.cast_pos.2 hs).trans_le lower)
  have scales : (scales (cols B)).Asks ⊤ PairOk := (scales_spec ok.two_le one_half_pos one_half_lt_one indep).asks
  have cut := (asks_cut ok.two_le indep scale_pos).mono fun _ => ok.call allowed
  exact ⟨(scales.mono fun _ => ok.call allowed).bind fun _ _ => .pure, cut.bind fun _ _ => .step,
    cut.bind fun _ _ => .pure, (asks_allCuts ok.two_le indep).mono fun _ => ok.call allowed⟩

end QL.P02
