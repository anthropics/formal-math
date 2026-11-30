/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartOne
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
import QL.P01.Pair.Unimodular
import QL.Minimal.Units
import QL.P01.Part1.Written.Basic
import QL.Papers.P01.Circuits
import QL.Papers.P01.Hermite
import QL.LinAlg.Hermite.Algorithm
import QL.Algo.Lattice.Given.Sizes
import QL.Quantum.Built.Applied
public import PaperDetails.Common.Forms

/-! # Paper 1, Theorem 5.2, in the words of `PaperDetails` -/

public section

namespace QL.P01

open Crypto Matrix IntLat Minimal.IntegralLattice

variable {r β κ : ℕ} {R : ℚ} {G X : Square r} {l : List (Submodule ℤ (Fin r → ℤ))}

private def IsSummandsInput.data (h : IsSummandsInput G X β R) : UnitsData r β R :=
  ⟨G, X, (leafCount_le_length_bitsOf _).trans h.1, h.2.1.posDef, h.2.2.1,
    fun i => (h.2.1.posDef.bilin_ofDual ..).ge.trans (h.2.2.2 i)⟩

private theorem entry_padded (P : Submodule ℤ (Fin r → ℤ)) : P01.entry κ (padded P) = IntLat.entry κ P := by
  simp [P01.entry, IntLat.entry, rails, latBits, MLWE.rowsBits, MLWE.intBits, List.map_flatMap, Function.comp_def]

private theorem listString_map : listString κ (l.map padded) = bitsOf (entries κ l) := by
  have zero : padded (⊥ : Submodule ℤ (Fin r → ℤ)) = 0 :=
    Matrix.ext fun i => congrFun ((span_padded ⊥).le (Submodule.subset_span ⟨i, rfl⟩))
  simp only [listString, entries, ← zero, List.getD_map, entry_padded]

private theorem isSummandList (hG : G.PosDef) (h : IsUnitList G κ l) : IsSummandList G κ (l.map padded) := by
  have lattice (P : Submodule ℤ (Fin r → ℤ)) : rowSpan (padded P) = P := span_padded P
  refine ⟨by simpa using h.length_le, List.forall_mem_map.2 h.fits,
    List.forall_mem_map.2 fun P _ => ⟨_, finrank_le_dim P, ?_, fun _ => padded_of_le⟩,
    List.forall_mem_map.2 fun P mem => ?_, List.pairwise_map.2 (h.orthogonal.imp fun orthogonal => ?_),
    List.pairwise_map.2 (h.sorted.imp fun le => ?_)⟩
  · have rows : (padded P).submatrix (Fin.castLE (finrank_le_dim P)) id = hnfOf P :=
      Matrix.ext fun i => congrFun (padded_of_lt i.2)
    exact rows ▸ (hnfBasis_spec rfl).1
  · rw [lattice, Matrix.toBilin'_eq_bilin]
    exact (h.summand P mem).imp_right (isUnimodularSummand_iff hG).1
  · simpa only [lattice, Matrix.bilin_map, eq_intCast, Int.cast_eq_zero] using! orthogonal
  · simpa only [entry_padded] using! le

theorem theorem_5_2 : Theorem_5_2 := fun 𝒢 elementary => by
  obtain ⟨table, words⟩ := elementary.exists_worded
  obtain ⟨s, C, e, -, circuits⟩ := units_circuit words
  refine ⟨s.det, C, e, fun r β R hr rank hR bits ⟨_, _, witness⟩ => ?_⟩
  intro κ
  obtain ⟨uniform, laws⟩ := circuits r β R hr rank hR ((leafCount_le_length_bitsOf _).trans bits)
  obtain ⟨𝒞, listed, -, size, carries⟩ := uniform ⟨witness.data⟩
  refine ⟨𝒞, carries.1, listed, mod_cast size, fun G X input => ?_⟩
  obtain ⟨μ, law, always, mostly⟩ := laws input.data
  have read (S : Set (List (Square r))) (S' : Set (List (Submodule ℤ (Fin r → ℤ))))
      (sub : ∀ l ∈ μ.support, l ∈ S' → l.map padded ∈ S) :
      μ.prob S' ≤ circuitProbability 𝒞 (bitsOf (G, X)) (listString κ '' S) := by
    refine le_trans ?_ ((Consistency.pr_le_pr_law carries (law.map _) {v | bitsOf v ∈ listString κ '' S}).trans
      (PMF.pr_mono _ fun y ⟨v, mem, begins⟩ => ⟨_, mem, begins⟩))
    rw [PMF.pr_map]
    exact PMF.pr_le_of_support fun l mem member => ⟨_, sub l mem member, listString_map⟩
  refine ⟨carries.2.1 input.data, le_antisymm (PMF.pr_le_one ..) ?_, mostly.trans (read _ _ fun l mem full => ?_)⟩
  · simpa using read {l | IsSummandList G κ l} .univ fun l mem _ => isSummandList input.2.1.posDef (always l mem)
  · refine ⟨isSummandList input.2.1.posDef (always l mem), fun L => ?_⟩
    have lattices : (l.map padded).map rowSpan = l := by
      simpa [Function.comp_def] using! List.map_congr_left (l := l) (g := id) fun P _ => span_padded P
    rw [lattices, Matrix.toBilin'_eq_bilin]
    exact (full L).trans ((and_congr_left' (isUnimodularSummand_iff input.2.1.posDef)).trans and_assoc)

/-- There are inputs: `ℤ` with its basis. -/
example : ∃ β, IsSummandsInput (1 : Square 1) 1 β 2 :=
  ⟨_, le_rfl, by simpa [IsGramMatrix] using PosDef.one, by simp, by simp [form, dualVector, dotProduct]⟩

end QL.P01
