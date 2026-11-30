/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Proportional

/-! # Functions that are constant up to a factor `1 ± ε` -/

public section

namespace QL

variable {α β : Type*} {ε : ℝ}

/-- `f` is constant up to a factor `1 ± ε`. -/
@[expose] def NearConst (ε : ℝ) (f : α → ℝ) : Prop := ∃ M, 0 < M ∧ ∀ x, f x ∈ Set.Icc ((1 - ε) * M) ((1 + ε) * M)

namespace NearConst

variable {f : α → ℝ}

theorem nonneg [Nonempty α] (h : NearConst ε f) : 0 ≤ ε := by
  obtain ⟨M, hM, mem⟩ := h
  have := le_of_mul_le_mul_right (Set.nonempty_Icc.1 ⟨_, mem (Classical.arbitrary α)⟩) hM
  linarith

theorem comp (h : NearConst ε f) (u : β → α) : NearConst ε fun y => f (u y) :=
  h.imp fun _ ⟨hM, mem⟩ => ⟨hM, fun y => mem (u y)⟩

/-- Two values are compared. -/
theorem cross (h : NearConst ε f) (nonneg : ∀ x, 0 ≤ f x) (x y : α) : (1 - ε) * f x ≤ (1 + ε) * f y := by
  have h0 := @h.nonneg _ _ _ ⟨x⟩
  obtain ⟨M, -, mem⟩ := h
  rcases le_total ε 1 with le | le
  · calc (1 - ε) * f x ≤ (1 - ε) * ((1 + ε) * M) := mul_le_mul_of_nonneg_left (mem x).2 (sub_nonneg.2 le)
      _ = (1 + ε) * ((1 - ε) * M) := mul_left_comm ..
      _ ≤ (1 + ε) * f y := mul_le_mul_of_nonneg_left (mem y).1 (by positivity)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 le) (nonneg x)).trans (mul_nonneg (by positivity) (nonneg y))

theorem pos (h : NearConst ε f) (lt : ε < 1) (x : α) : 0 < f x :=
  have ⟨_, hM, mem⟩ := h
  (mul_pos (sub_pos.2 lt) hM).trans_le (mem x).1

theorem div_le (h : NearConst ε f) (lt : ε < 1) (x y : α) : f x / f y ≤ (1 + ε) / (1 - ε) := by
  rw [div_le_div_iff₀ (h.pos lt y) (sub_pos.2 lt), mul_comm]
  exact h.cross (fun x => (h.pos lt x).le) x y

theorem proportional (h : NearConst ε f) : Proportional (nearRatio ε) (fun x => .ofReal (f x)) fun _ => 1 := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨1, one_ne_zero, ENNReal.one_ne_top, isEmptyElim⟩
  have h0 := h.nonneg
  obtain ⟨M, hM, mem⟩ := h
  simpa using Proportional.ofReal_of_mem (g := fun _ => 1) h0 hM (fun _ => zero_le_one) (by simpa using mem)

/-- Division by a number that is nearly constant. -/
theorem proportional_div (h : NearConst ε f) (lt : ε < 1) (g : α → ℝ) :
    Proportional (nearRatio ε) (fun x => .ofReal (g x / f x)) fun x => .ofReal (g x) := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨1, one_ne_zero, ENNReal.one_ne_top, isEmptyElim⟩
  exact ((h.proportional.inv (nearRatio_ne_zero h.nonneg lt)).mul_left fun x => .ofReal (g x)).congr
    (fun x => ENNReal.ofReal_div_of_pos (h.pos lt x)) (by simp)

/-- A law whose probabilities are proportional to a nearly constant function is nearly uniform. -/
theorem proportional_uniform [Fintype α] [Nonempty α] (h : NearConst ε f) {μ : PMF α} {C : ℝ} (hC : 0 < C)
    (hμ : ∀ x, μ.real x = C * f x) : Proportional (nearRatio ε) μ (PMF.uniformOfFintype α) :=
  ((Proportional.of_real_eq hC hμ).one_trans h.proportional).trans_one (Proportional.uniform α).symm

end NearConst

end QL
