/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Sivp.FromLwe
public import QLStatement.P03.Solvers
import QL.Quantum.Texts.Close.Bounds

/-! # Paper 3, Part 2: the statements with one constant `C`, as printed -/

public section

namespace QL.P03

open QL.Common Real

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G] {A : Both} {n₀ C e : ℕ}

section
variable [φ : Form] {α γ : Type} [Enc α] [Enc γ] {u : ℕ} {x : α} {V : QuantumCircuit G} {Q Q' : ℝ}

private theorem Both.Uses.calls {Φ : PMF (Option γ) → Prop} (h : A.Uses u x V Q Φ) (le : Q ≤ Q') :
    A.Uses u x V Q' Φ := by
  obtain ⟨μ, good, returns⟩ := h
  refine ⟨μ, good, ?_⟩
  cases φ
  exacts [⟨returns.1.calls_mono (Nat.floor_le_floor le), returns.2.mono (Nat.floor_le_floor le) le_rfl fun _ => id⟩,
    returns,
    returns.imp_right (.imp fun _ => .imp_left (·.calls_mono (Nat.floor_le_floor le)))]

private theorem Both.Solves.calls {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] {S : Search I O} {p : ℝ}
    (h : A.Solves u x V Q S p) (le : Q ≤ Q') : A.Solves u x V Q' S p := fun y hy => (h y hy).calls le

end

theorem LweArgs.Valid.pow_le {a : LweArgs} {n : ℕ} (h : a.Valid) (hn : 2 ≤ n) (he : e ≤ C) :
    (n * a.m / a.δ : ℝ) ^ e ≤ (n * a.m / a.δ) ^ C := pow_le_pow_right₀ (one_le_two.trans (h.two_le hn)) he

variable (two : 2 ≤ n₀) (hn : n₀ ≤ C) (he : e ≤ C)
include two hn he

/-- P03 Theorem 16.3 with one constant. -/
theorem TransferFromLWE.oneConstant (h : TransferFromLWE G n₀ C e A) : TransferFromLWE G C C C A :=
  have ⟨means, quick, forms⟩ := h
  ⟨means, quick, fun φ => (forms φ).imp fun _ transfers a l nb valid power rank lt V test broken =>
    have ⟨solves, halts⟩ := transfers a l nb valid power (hn.trans rank) lt V test broken
    have le := valid.pow_le (two.trans (hn.trans rank)) he
    ⟨solves.calls le, fun x pos le_nb basis level => (halts x pos le_nb basis level).imp_left (·.calls le)⟩⟩

/-- P03 Proposition 16.5 with one constant. -/
theorem MinimaFromLWE.oneConstant (h : MinimaFromLWE G n₀ C e A) : MinimaFromLWE G C C C A :=
  have ⟨means, C₁, quick, le, forms⟩ := h
  ⟨means, C₁, quick, le, fun φ => (forms φ).imp fun _ finds a l n V valid power rank noise dim broken =>
    (finds a l n V valid power (hn.trans rank) noise dim broken).imp_left
      (·.calls (valid.pow_le (two.trans (hn.trans rank)) he))⟩

/-- P03 Section 14, the form for search SVP, with one constant. -/
theorem SVPFromLWE.oneConstant (h : SVPFromLWE G n₀ C e A) : SVPFromLWE G C C C A :=
  have ⟨means, C₁, quick, le, forms⟩ := h
  ⟨means, C₁, quick, le, fun φ => (forms φ).imp fun _ finds a l n V valid power rank noise dim broken =>
    (finds a l n V valid power (hn.trans rank) noise dim broken).imp_left
      (·.calls (valid.pow_le (two.trans (hn.trans rank)) he))⟩

omit two hn he

/-- P03 Lemma 18.8 with one constant. -/
theorem CallsAndGates.oneConstant {ξ : ℝ} {C' : ℕ} {M M'} (h : CallsAndGates G ξ C' e A C M M') (he : e ≤ C) :
    CallsAndGates G ξ C' C A C M M' :=
  have ⟨means, methods, C₁, i, quick, le, level, forms⟩ := h
  ⟨means, methods, C₁, i, quick, le, level, fun φ => (forms φ).imp fun _ => .imp_left fun carried a n V range broken =>
    (carried a n V range broken).imp_left (·.calls (range.1.pow_le range.2.1 he))⟩

/-- The range of P03 Corollary 19.4 with one constant. -/
theorem AtRank.oneConstant {C₁ C₂ C₃ C : ℝ} {Φ} (h : AtRank C₁ C₂ C₃ C Φ) (h₁ : C₁ ≤ C₃) (h₂ : C₂ ≤ C₃) (pos : 0 < C)
    (le : C ≤ C₃) (large : 0 < C₁) : AtRank C₃ C₃ C₃ C₃ Φ := by
  intro k q p α hk hq α_pos α_lt lq lα N rank noise lα_le lq_le sq_le digits
  have N_pos : (0 : ℝ) < N := (large.trans_le h₁).trans_le rank
  exact h k q p α hk hq α_pos α_lt (h₁.trans rank) (le_trans (by gcongr) noise) lα_le lq_le sq_le
    (le_trans (logb_le_logb_of_le one_lt_two (by positivity) (by gcongr)) digits)

/-- PAPER. P03 Theorem B: its hypotheses in the printed form, with `C` before the square root, imply those under which
Lemma 18.8 and Corollary 18.10 (b) are stated. -/
theorem LweArgs.InRange.of_oneConstant {a : LweArgs} {ξ : ℝ} {C n : ℕ} (h : a.InRange ξ C n C) (hξ : 0 ≤ ξ)
    (le : cSlack ≤ C) : a.InRange ξ C n :=
  have ⟨valid, two_le, l, power, noise, rank⟩ := h
  ⟨valid, two_le, l, power, noise, rank.trans (by gcongr)⟩

end QL.P03
