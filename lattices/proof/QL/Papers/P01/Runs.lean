/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01
public import PaperDetails.Common.ProgramCode
public import PaperDetails.Common.Letters
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Lattice.Hull
public import QLStatement.Base.Math.Ring
public import QLStatement.Base.Model.Complexity
public import QLStatement.Base.Number.Quotients
public import QLStatement.Base.Data.Members
public import QLStatement.Base.Number.Forms
public import QLStatement.Base.Number.Subspaces
public import QLStatement.Base.Number.NumberField
public import QLStatement.P01.PartOne
public import QLStatement.P01.Data.Pairs
import QL.Host.Device.Formats
import QL.Close.Long.Quantum
import QL.P01.Pair.Unimodular
import QL.P01.LongCircuits.Bridge
import QL.LinAlg.Hermite.Algorithm
import QL.Papers.P01.Hermite
import QL.Papers.P01.Pairs

/-! # Paper 1: from the notions of the end theorems to those of the minimal statements -/

public section

namespace QL.P01

open Crypto Matrix Real Program

/-! ## Runs -/

section
variable {α β : Type} [Enc α] [Enc β] {P : Prog Empty Empty} {κ : ℕ} {x : α} {N q : ℝ}

theorem LasVegas.of {N q : ℕ → ℝ} {good good' : β → Prop} (h : VegasGiven P x N q good)
    (imp : ∀ input, Gives κ input x → ∀ y, good y → good' y) : LasVegas P κ x (N (64 * κ)) (q (64 * κ)) good' :=
  fun input given => have ⟨_, m, vegas⟩ := h κ input given
    ⟨m, vegas.terminates, fun T r hr ne => (vegas.correct T r hr ne).imp fun y => .imp_left (imp input given y),
      vegas.steps, vegas.qubits⟩

/-- An input has at least one word. -/
theorem _root_.QL.SolvesWithin.of_pos {good : β → Prop} (h : 1 ≤ κ → SolvesWithin P κ x N good) :
    SolvesWithin P κ x N good := fun input given => h given.begins.pos input given

theorem SolvesWithZeroError.mono {good good' : β → Prop} (h : SolvesWithZeroError P κ x N good)
    (imp : ∀ y, good y → good' y) : SolvesWithZeroError P κ x N good' := fun input given =>
  have ⟨m, qubits, T, time, halts, sure, likely⟩ := h input given
  have better r : (∃ y, good y ∧ Says r y) → ∃ y, good' y ∧ Says (m := m) r y := .imp fun y => .imp_left (imp y)
  ⟨m, qubits, T, time, halts,
    (outputWeight_le_one _).antisymm (sure.ge.trans (outputWeight_mono fun r => .imp_right (better r))),
    likely.trans (outputWeight_mono better)⟩

/-- The branches that are not wrong have the whole weight. -/
theorem SolvesWithZeroError.of_pos {good : β → Prop} (h : 1 ≤ κ → SolvesWithin P κ x N good) :
    SolvesWithZeroError P κ x N good := fun input given => by
  obtain ⟨qubits, T, m, time, -, halts, finds⟩ := h given.begins.pos input given
  have total : outputWeight P [κ] T input (fun _ : BitVec m => True) = 1 := by
    rw [← ENNReal.ofReal_eq_one, ← emptyLaw_avg_ite]
    simpa using Tape.avg_const (haltsOn_iff_ceases.1 halts) 1
  refine ⟨m, qubits, T, time, halts, .trans (congrArg List.sum (List.map_congr_left fun r hr => ?_)) total,
    finds.succeeds⟩
  by_cases zero : r.weight = 0
  · simp [zero]
  · simp only [ite_eq_left (finds.never_wrong r hr zero), ite_true]

theorem Returns.of [Enc.Injective β] {Φ : PMF (Option β) → Prop} {Ψ : (Set β → ℝ) → Prop}
    (h : ∀ input, Gives κ input x → ReturnsWithin (written κ input β) P N q Φ)
    (imp : ∀ μ, Φ μ → Ψ fun S => μ.prob {o | ∃ y ∈ o, y ∈ S}) : Returns P κ x N q Ψ := fun input given => by
  obtain ⟨-, m, qubits, T, le, halts, μ, law, single⟩ := h input given
  refine ⟨m, qubits, T, le, halts, ?_⟩
  convert imp μ law using 2 with S
  exact (halts.pr_eq_outputProb (good := (· ∈ S)) single).symm

/-- The same string may be read as an object of another type. -/
theorem Returns.oneSided {γ : Type} [Enc γ] {f : β → γ} (same : ∀ y, enc (f y) = enc y) {ok good : β → Prop}
    {ok' good' : γ → Prop} {ε : ℚ} (h : Returns P κ x N q (OneSided ok good ε)) (imp : ∀ y, ok y → ok' (f y))
    (imp' : ∀ y, good y → good' (f y)) : Returns P κ x N q (OneSided ok' good' ε) := fun input given => by
  obtain ⟨m, qubits, T, le, halts, sure, likely⟩ := h input given
  have spells (r : BitVec m) y (h : Says r y) : Says r (f y) := by rwa [Says, bitsOf, same]
  exact ⟨m, qubits, T, le, halts, (outputWeight_le_one _).antisymm
    (sure.ge.trans (outputWeight_mono fun r ⟨y, hy, h⟩ => ⟨f y, imp y hy, spells r y h⟩)),
    likely.trans (outputWeight_mono fun r ⟨y, hy, h⟩ => ⟨f y, imp' y hy, spells r y h⟩)⟩

omit [Enc β] in
theorem oneSided_of {ok good : β → Prop} {ε : ℚ} (μ : PMF (Option β)) (h : Program.OneSided ok good ε μ) :
    OneSided ok good ε fun S => μ.prob {o | ∃ y ∈ o, y ∈ S} :=
  ⟨(PMF.pr_le_one ..).antisymm h.1, h.2⟩

theorem samples_of {e : ℕ} {D : Set β → ℝ} {ε : ℚ} (μ : PMF (Option β)) (h : Program.Samples x e id D ε μ) :
    Samples D ε fun S => μ.prob {o | ∃ y ∈ o, y ∈ S} :=
  ⟨(PMF.pr_le_one ..).antisymm (h.1.trans (PMF.pr_mono _ fun _ ⟨y, hy, _⟩ => ⟨y, hy, trivial⟩)), h.2⟩

end

/-! ## Lattices -/

variable {m : ℕ} {G X : Square m}

theorem isShortDualSet_iff (hG : IsGramMatrix G) : IsShortDualSet G X ↔ IsShortDual G X ((12 * m) ^ 2) :=
  ⟨fun h => ⟨h.1, fun i => (hG.posDef.bilin_ofDual ..).ge.trans (h.2 i)⟩,
    fun h => ⟨h.1, fun i => (hG.posDef.bilin_ofDual ..).trans_le (h.2 i)⟩⟩

theorem isDualFullRankSet_one : IsDualFullRankSet (1 : Square m) 1 1 := by
  have rows : (of fun i => dualVector (1 : Square m) ((1 : Square m) i)) = 1 := by
    ext i j
    simp [dualVector, one_apply]
  rw [IsDualFullRankSet, rows, toBilin'_eq_bilin]
  refine ⟨fun i => Pair.std_le_sharp (G := 1) fun j => ⟨(1 : Square m) i j, by simp [one_apply]⟩, by simp,
    fun i => ⟨0, zero_mem _, by simp [dotProduct, one_apply]⟩⟩

theorem isDualFullRankSet_iff (hG : IsGramMatrix G) {R : ℚ} :
    IsDualFullRankSet G X R ↔ Pair.IsFrame (ratM G) (Pair.dualLat G) (Pair.dualRows G X) R := by
  rw [IsDualFullRankSet, toBilin'_eq_bilin]
  exact isFullRankSet_iff hG

/-- The generators that are written for a sublattice. -/
noncomputable def generators (L : Submodule ℤ (Fin m → ℤ)) : List (Fin m → ℤ) := 0 :: List.ofFn (zgen L)

theorem span_generators (L : Submodule ℤ (Fin m → ℤ)) : Submodule.span ℤ {v | v ∈ generators L} = L := by
  have members : {v | v ∈ generators L} = insert 0 (Set.range (hnfBasis (Module.finrank ℤ L) L).row) := by
    ext
    exact List.mem_cons.trans (or_congr_right (List.mem_ofFn' ..))
  rw [members, Submodule.span_insert_zero]
  exact (hnfBasis_spec rfl).2

theorem enc_generators (l : List (Submodule ℤ (Fin m → ℤ))) : enc (l.map generators) = enc l := by
  simp only [enc_eq_list, List.map_map]
  rfl

theorem summands_of (hG : IsGramMatrix G) (l) (h : IntLat.IsSummandList G l) :
    AreUnimodularSummands G (l.map generators) := by
  refine ⟨List.forall_mem_map.2 fun L hL => ?_, List.pairwise_map.2 (h.2.imp fun orth u hu v hv => ?_)⟩
  · rw [span_generators, toBilin'_eq_bilin]
    exact (IntLat.isUnimodularSummand_iff hG.posDef).1 (h.1 L hL)
  · have := orth u ((span_generators _).le (Submodule.subset_span hu)) v
      ((span_generators _).le (Submodule.subset_span hv))
    rwa [Matrix.bilin_map, eq_intCast, Int.cast_eq_zero] at this

theorem allSummands_of (hG : IsGramMatrix G) (l) (h : IntLat.IsFullList G l) :
    AreAllUnimodularSummands G (l.map generators) := fun L => by
  simp only [List.mem_map, exists_exists_and_eq_and, span_generators, exists_eq_right, toBilin'_eq_bilin]
  exact (h L).trans ((and_congr_left' (IntLat.isUnimodularSummand_iff hG.posDef)).trans and_assoc)

end QL.P01
