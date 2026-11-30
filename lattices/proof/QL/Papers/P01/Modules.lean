/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import PaperDetails.Common.Letters
public import QLStatement.Base.Number.Saturated
public import PaperDetails.P01.PartTwo
import QL.P01.Claims.Programs.Queried
import QL.P01.Main.ThmB
import QL.Close.Words.Shapes
import QL.Papers.P01.Runs
import QL.P01.Witness.Modules
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Paper 1, Theorem B (b) to (d) and Corollary 13.2 in their minimal forms -/

public section

namespace QL.P01

open ModuleLattices Real

/-- The programs that draw samples by the algorithm of Theorem B (d). -/
private theorem exists_drawing :
    (∃ P C, ModuleLattices.SIVP P C) ∧ (∃ P C, ModuleLattices.CVP P C) ∧ (∃ P C, ModuleLattices.DGS P C) ∧
    (∃ P C, ModuleLattices.ShortVectors P C) ∧ ∃ P C, ModuleLattices.CloseVector P C := by
  obtain ⟨_, _, paper⟩ := exists_budgeted
  have stops := paper.certifies.stops
  obtain ⟨_, circuits⟩ := stops.exists_dgsJobs
  obtain ⟨_, drawing⟩ := circuits.drawing paper
  obtain ⟨_, _, sivp, -⟩ := exists_sivp (circuits.samples stops) drawing paper
  obtain ⟨_, _, _, ⟨cvp, -⟩, -⟩ := exists_cvp (circuits.samples stops) drawing paper
  obtain ⟨_, _, dgs, -⟩ := exists_dgs (circuits.samples stops) drawing
  obtain ⟨_, _, short, -⟩ := exists_shortVectors (circuits.samples stops) drawing
  obtain ⟨_, _, close, -⟩ := exists_closeVector (circuits.samples stops) drawing
  exact ⟨⟨_, _, sivp⟩, ⟨_, _, cvp⟩, ⟨_, _, dgs⟩, ⟨_, _, short⟩, _, _, close⟩

theorem theorem_Bb : Theorem_Bb :=
  have ⟨P, C, h⟩ := exists_drawing.1; ⟨P, C, fun Λ κ => .of_pos (h Λ κ)⟩

theorem theorem_Bc : Theorem_Bc :=
  have ⟨P, C, h⟩ := exists_drawing.2.1; ⟨P, C, fun Λ t κ => .of_pos (h Λ t κ)⟩

theorem theorem_Bd : Theorem_Bd := by
  obtain ⟨P, C, h⟩ := exists_drawing.2.2.1
  refine ⟨P, C, fun Λ c ε widthSq κ pos small positive wide input given => ?_⟩
  have square : √(widthSq : ℝ) ^ 2 = widthSq := sq_sqrt (mod_cast positive.le)
  obtain ⟨qubits, T, m, steps_le, -, halts, total, near⟩ :=
    h Λ c ε widthSq _ κ pos small square wide given.begins.pos input given
  exact ⟨m, qubits, T, steps_le, halts, total.symm ▸ by simp, square ▸ near⟩

private theorem cast_kappa (r : ℕ) : (kappa r : ℝ) = 1 + 1 / (30 * r) := by simp [kappa]

/-- The two ways of writing `a` in unary give the same string. -/
private theorem gives_unary {α β : Type} [Enc α] [Enc β] {x : α} {y : β} {a κ input}
    (h : Gives κ input (x, unary a, y)) : Gives κ input (x, List.replicate a false, y) :=
  have same : enc (unary a) = enc (List.replicate a false) := (QL.enc_unary a).trans (enc_replicate_false a).symm
  ⟨h.1, (congrArg (fun u : BinaryTree => (enc x ⫶ u ⫶ enc y).prefixCode) same).subst (motive := (· <+: _)) h.2⟩

theorem corollary_13_2a : Corollary_13_2a :=
  have ⟨P, C, h⟩ := exists_drawing.2.2.2.1
  ⟨P, C, fun Λ a power l κ ha root large hκ input given =>
    cast_kappa Λ.r ▸ h Λ a power l κ ha root large hκ input (gives_unary given)⟩

theorem corollary_13_2b : Corollary_13_2b :=
  have ⟨P, C, h⟩ := exists_drawing.2.2.2.2
  ⟨P, C, fun Λ a power l t κ ha root large hκ input given =>
    cast_kappa Λ.r ▸ h Λ a power l t κ ha root large hκ input (gives_unary given)⟩

/-! ## The hypotheses can be met -/

/-- There are inputs in every ring degree and rank. -/
theorem exists_moduleInput (a k : ℕ) (hk : 1 ≤ k) :
    ∃ (Λ : ModuleLattice) (κ : ℕ) (input : _), Λ.n = 2 ^ a ∧ Λ.k = k ∧ 1 ≤ κ ∧ Gives κ input Λ.data :=
  have ⟨Λ, degree, rank⟩ := (Consistency.exists_moduleLattice a).1 k hk
  have ⟨input, given⟩ := Common.exists_gives (κ := (bitsOf Λ.data).length + 1) (x := Λ.data) (by omega)
  ⟨Λ, _, input, degree, rank, by omega, given⟩

/-- Witness: every module lattice has a width as in Theorem B (d) and a number `λ` as in Corollary 13.2. -/
theorem exists_width (Λ : ModuleLattice) (ε : ℝ) :
    (∃ (widthSq : ℚ) (ς : ℝ), ς ^ 2 = widthSq ∧ widthFactor ε Λ.r * determinantSmoothing (spannedLattice Λ.b) ≤ ς) ∧
      ∃ (power : ℚ) (l : ℝ), l ^ (2 * 1) = power ∧ determinantSmoothing (spannedLattice Λ.b) ≤ l :=
  have ⟨N, le⟩ := exists_nat_ge (widthFactor ε Λ.r * determinantSmoothing (spannedLattice Λ.b))
  have ⟨N', le'⟩ := exists_nat_ge (determinantSmoothing (spannedLattice Λ.b))
  ⟨⟨N ^ 2, N, by simp, le⟩, N' ^ 2, N', by simp, le'⟩

end QL.P01
