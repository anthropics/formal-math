/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Quick
public import QLStatement.Base.Tie.Guest.Called
public import QLStatement.Base.Tie.Guest.Clocked
public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.Base.Lattice.Chains
public import QLStatement.Cited.Text.Lattice.Mic08
public import Mathlib.Probability.CDF
public import QLStatement.Base.Model.Complexity
public import Mathlib.Algebra.Module.ZLattice.Basic
public import QLStatement.Base.Routines.MV13.Voronoi
public import QLStatement.Base.Routines.Elimination
public import QLStatement.Base.Lattice.Haar
public import QLStatement.Base.Tie.Run.Letters
public import QLStatement.Base.Tie.Text.Expected
public import QLStatement.Cited.ALS21
public import Mathlib.Data.List.SplitLengths
public import QLStatement.Base.Lattice.Sublattices
public import QLStatement.Base.Lattice.Coordinates
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import QLStatement.Base.Routines.CoinMap
public import QLStatement.Base.Routines.Prime
public import PaperDetails.Common.NearGaussian
public import QLStatement.Base.Tie.Party.Course
public import QLStatement.Cited.LM09
import QL.Cited.LM09.Embed
import QL.Complexity.Class
import QL.Given.Programs.Clock
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import QL.LinAlg.Span.Lists
import QL.Algo.Lattice.Given.Filtration
import QL.Algo.Lattice.Rat.Sizes
import QL.Data.ZModule.Span
import QL.Lattice.Euclid.Flag.Complete
import QL.Comb.Sequence
import Mathlib.Data.Nat.Nth
import QL.Data.Real.Rounding
import QL.Given.Programs.Basic
import QL.Algo.Lattice.Basis.Poly
import QL.Lattice.Euclid.Section
import QL.Lattice.Euclid.Short.Relevant
import QL.Text.Alg.Course.Yields
import QL.Consistency.Runs.Itinerary

/-! # There are instances of the problems in [LM09] -/

public section

namespace QL

open Real Matrix

variable {n : ℕ}

namespace LM09

open Common Euclid

/-- The problems have instances on every lattice of positive rank, those of `uSVP` on an embedding. -/
theorem exists_instances {d : ℕ} {B : RatMatrix d n} (h : HasIndependentColumns B) (hn : 1 ≤ n) {α γ : ℝ} (hα : 0 < α)
    (hγ : 1 ≤ γ) : (BDDIn n α d).IsInstance (B, 0) ∧ ∃ μ, (uSVPIn (n + 1) γ (d + 1)).IsInstance (embed B 0 μ) := by
  have lam_pos : 0 < successiveMinimum (latticeOf B) 1 := h.lam_pos le_rfl hn
  have origin : toSpace (0 : RatVector d) ∈ latticeOf B := by simp
  obtain ⟨μ, μ_pos, μ_lt⟩ := exists_pos_rat_lt (show 0 < successiveMinimum (latticeOf B) 1 / γ by positivity)
  have small : γ * μ < successiveMinimum (latticeOf B) 1 := (lt_div_iff₀' (by positivity)).1 μ_lt
  exact ⟨⟨h, (distanceTo_le origin _).trans_lt (by simpa [hα])⟩,
    μ, (embed_unique hγ μ_pos origin (by simpa [sq, ← mul_assoc, μ_pos]) h hn).1⟩

/-- `GapSVP` has instances with either answer on every lattice of positive rank. -/
theorem exists_gap_instances {B : RatMatrix n n} (h : HasIndependentColumns B) (hn : 1 ≤ n) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∀ b, ∃ r, (GapSVP n γ).IsInstance (B, r) ∧ (GapSVP n γ).IsSolution (B, r) b := by
  have lam_pos : 0 < successiveMinimum (latticeOf B) 1 := h.lam_pos le_rfl hn
  obtain ⟨μ, μ_pos, μ_lt⟩ := exists_pos_rat_lt (show 0 < successiveMinimum (latticeOf B) 1 / γ by positivity)
  have small : γ * μ < successiveMinimum (latticeOf B) 1 := (lt_div_iff₀' (by positivity)).1 μ_lt
  have μ_pos' : (0 : ℝ) < μ := mod_cast μ_pos
  obtain ⟨r, r_gt⟩ := exists_rat_gt (successiveMinimum (latticeOf B) 1)
  have r_pos : (0 : ℝ) < r := lam_pos.trans r_gt
  rintro (_ | _)
  · exact ⟨μ, .inr ⟨h, μ_pos, small⟩, fun yes => absurd yes.2.2 (not_le.2 (by nlinarith)), fun _ => rfl⟩
  · exact ⟨r, .inl ⟨h, mod_cast r_pos, r_gt.le⟩, fun _ => rfl, fun no => absurd no.2.2 (not_lt.2 (by nlinarith))⟩

end LM09

end QL
