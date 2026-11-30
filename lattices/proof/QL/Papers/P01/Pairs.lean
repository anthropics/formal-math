/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.Base.Registers.Qubits
public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
public import QLStatement.P01.Data.Groups
import QL.P01.Pair.Basic

/-! # Paper 1: the plain notions on pairs of lattices are those of the statements on programs -/

public section

namespace QL.P01

open Matrix Pair

variable {r : ℕ} {G : Square r ℚ} {L N : Sublattice r} {Ω : EndomorphismStructure r}

theorem isPair_iff : IsPair G N L ↔ Pair.IsPair G N L :=
  ⟨fun ⟨form, latN, latL, le, pos⟩ => ⟨form, latN, latL, le, Fin.pos_iff_nonempty.1 pos⟩,
    fun h => ⟨h.posDef, h.latN, h.latL, h.le, Fin.pos_iff_nonempty.2 h.pos⟩⟩

theorem operatorRing_eq : operatorRing L N Ω = rr L N Ω :=
  Submodule.ext fun _ => and_congr_right' (forall₂_congr fun _ _ => eq_comm)

theorem respects_iff {g Ω'} : Respects g Ω Ω' ↔ Pair.Respects g Ω Ω' := .rfl

theorem isometryGroup_eq {𝔮} : isometryGroup G L Ω 𝔮 = OrthQ G L Ω 𝔮 :=
  Set.ext fun _ => and_assoc.symm.trans (and_congr_left'
    (and_congr ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.form, h.onto⟩⟩ (respects_iff.symm.trans List.forall₂_same).symm))

theorem isAdmissibleChain_iff {𝔯 𝔮 j₀} : IsAdmissibleChain (r := r) 𝔯 𝔮 j₀ ↔ IsChain 𝔯 𝔮 j₀ :=
  ⟨fun ⟨le, anti, last, ideal, sq⟩ => ⟨le, anti, last, ideal, sq⟩, fun h => ⟨h.le, h.anti, h.last, h.ideal, h.sq⟩⟩

theorem dimensionModTwo_eq {A B} : dimensionModTwo (r := r) A B = dimTwo A B := rfl

/-- The Gram-Schmidt vector is the shortest among the `v_i - u` with `u` in the span of the earlier vectors. -/
theorem isFullRankSet_iff (form : G.PosDef) {v : Fin r → Fin r → ℚ} {bound : ℚ} :
    IsFullRankSet G L (of v) bound ↔ IsFrame G L v bound := by
  have indep : (of v).det ≠ 0 ↔ LinearIndependent ℚ v := by
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
    rfl
  refine ⟨fun ⟨mem, det, near⟩ => ⟨Fintype.card_fin r, mem, indep.1 det, fun i => ?_⟩,
    fun h => ⟨h.mem, indep.2 h.indep, fun i =>
      ⟨v i - G.bilin.gramSchmidt v i, LinearMap.BilinForm.sub_gramSchmidt_mem v i, ?_⟩⟩⟩
  · obtain ⟨u, hu, le⟩ := near i
    exact Rat.cast_le.2
      (((LinearMap.BilinForm.isGramSchmidt_gramSchmidt form.isInner.isAnisotropic v i).le form.isInner hu).trans le)
  · have short : quad G (G.bilin.gramSchmidt v i) ≤ bound := Rat.cast_le.1 (h.short i)
    exact (sub_sub_cancel (v i) _).symm ▸ short

end QL.P01
