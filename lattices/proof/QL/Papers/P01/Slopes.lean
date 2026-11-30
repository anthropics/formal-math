/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartTwo
public import QLStatement.Base.Model.Complexity
public import PaperDetails.Common.ProgramCode
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Letters
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
public import QLStatement.P01.Slopes
import QL.P01.Main.HermitianSlopes
import QL.Lattice.Slope.Hull
public import QL.Lattice.Hermitian.Filtration.Canonical

/-! # Theorem 10.7 and Corollary 10.8 in the words of `PaperDetails.P01` -/

public section

namespace QL.P01

open Matrix

section
variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι] [DecidableEq ι]
  {M : HermitianLattice E ι 𝕜}

omit [DecidableEq ι] in
theorem maxSlope_eq (M : HermitianLattice E ι 𝕜) : maxSlope M = M.muMax :=
  (M.muMax_eq_iSup.trans (iSup_congr fun _ => iSup_congr_Prop (not_congr Subtype.ext_iff) fun _ => rfl)).symm

theorem minSlope_eq (M : HermitianLattice E ι 𝕜) : minSlope M = M.muMin := M.muMin_eq_iInf.symm

omit [DecidableEq ι] in
theorem isSemistable_iff : IsSemistable M ↔ M.Semistable := by
  rw [IsSemistable, maxSlope_eq, M.semistable_iff]

theorem isSlopeTerm_iff {t : ℝ} {W : M.Saturated} : IsSlopeTerm M t W ↔ M.IsGe t W := by
  rw [IsSlopeTerm, maxSlope_eq, minSlope_eq, HermitianLattice.IsGe]

theorem isCanonicalFiltration_iff {Y : ℕ → M.Saturated} {s : ℕ} : IsCanonicalFiltration M Y s ↔ M.IsSlopeChain Y s := by
  simp only [IsCanonicalFiltration, isSemistable_iff]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.toIsFlag, h.semistable, h.falls⟩⟩

theorem exists_isCanonicalFiltration_iff {W : M.Saturated} :
    (∃ Y s, IsCanonicalFiltration M Y s ∧ ∃ i ≤ s, W = Y i) ↔ M.IsTerm W := by
  simp only [isCanonicalFiltration_iff]
  refine ⟨fun ⟨Y, s, chain, i, hi, e⟩ => ?_, fun term => ?_⟩
  · exact e ▸ (M.eq_term_iff.2 ⟨chain.toIsFlag, chain.semistable, chain.falls⟩).2 i hi ▸ M.degree.isTerm_term i
  · obtain ⟨flag, semistable, falls⟩ := M.eq_term_iff.1 ⟨rfl, fun _ _ => rfl⟩
    exact ⟨_, _, ⟨flag, semistable, falls⟩, (M.isFlag_term.2 W).1 term⟩

omit [NumberField E] [AllPlaces E 𝕜] [DecidableEq ι] in
private theorem exists_isDualIn {r : ℕ} {N : HermitianLattice E (Fin r) 𝕜} (h : M.IsDualInCoords N) :
    ∃ A, IsDualIn M A N :=
  have ⟨M', ⟨A, onto⟩, dual⟩ := h
  ⟨A, M', dual.1, onto, dual.2⟩

end

theorem theorem_10_7 : Theorem_10_7 := fun E 𝕜 _ _ _ _ r M => by
  simp only [isSlopeTerm_iff, maxSlope_eq, minSlope_eq]
  obtain ⟨terms, chains⟩ := HermitianLattice.slopeFiltration E 𝕜 r M
  exact ⟨fun t => (terms t).imp fun _ h => ⟨h.unique, h.contains, h.contained, h.largest, fun _ => h.maps _,
    h.antitone, h.isometry⟩, chains⟩

theorem corollary_10_8 : Corollary_10_8 := fun E 𝕜 _ _ _ _ r M _ => by
  simp only [isSlopeTerm_iff, isCanonicalFiltration_iff, maxSlope_eq, minSlope_eq]
  obtain ⟨Y, s, μ, h⟩ := HermitianLattice.canonicalFiltration E 𝕜 r M
  obtain rfl := funext h.slopes
  obtain ⟨r', M', N, A, V, onto, dual, perp, members, quotients⟩ := h.dual
  refine ⟨Y, s, h.members, h.toIsSlopeChain, h.unique, fun i hi => ?_, h.steps,
    ⟨r', A, N, V, ⟨M', dual.1, onto, dual.2⟩, perp, members, fun i hi => ?_⟩,
    fun a b lt le V => by simpa using h.quotients a b lt.le le V, h.vertices, h.of_vertex⟩
  · obtain ⟨quot, sub, _, Q, isDual, slope⟩ := h.roles i hi
    obtain ⟨B, isDual⟩ := exists_isDualIn isDual
    exact ⟨quot, sub, _, B, Q, isDual, slope⟩
  · obtain ⟨_, Q, isDual, isometric⟩ := quotients i hi
    obtain ⟨B, isDual⟩ := exists_isDualIn isDual
    exact ⟨_, B, Q, isDual, isometric⟩

/-- There are nonzero lattices, over `ℚ` with its real place. -/
example : ∃ M : HermitianLattice ℚ (Fin 1) ℝ, M.carrierModule ≠ ⊥ :=
  ⟨.free .std, fun zero =>
    one_ne_zero (congrFun (zero.le (HermitianLattice.mem_free.2 fun _ => isIntegral_one) : (1 : Fin 1 → ℚ) = 0) 0)⟩

end QL.P01
