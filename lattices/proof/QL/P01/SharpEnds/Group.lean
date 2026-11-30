/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.SharpEnds.Frames
import QL.P01.LongCircuits.Bridge
import QL.Machine.Runs.Halting
import QL.P01.SharpEnds.Words
public import QL.P01.Twostep.Correct

/-! # Theorems 31.4 and 31.7 (a) on the trusted machine; the group in Theorem 31.7 (a) -/

public section

namespace QL.Iso

open QL.Sharp QL.Long QL.Pair

/-- Theorem 31.7 (a): the group, in the form of `QLStatement/P01/PartFive`. -/
theorem oshIsNormal : OshIsNormal := by
  intro n G hn hG
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨le, -, finite, two⟩ := normal_Osh hG.map_intCast std_le_sharp
  refine ⟨fun h hh => ?_, ⟨_, rfl, finite, two⟩, fun G' φ hφ => ?_⟩
  · have integer := ratM_num fun _ => (le hh).mulVec_mem
    exact ⟨_, isIsometry_iff.2 (integer.symm ▸ le hh), integer⟩
  have iso := isIsometry_iff.1 hφ
  obtain ⟨ψ, left, right⟩ := iso.exists_inv hG.map_intCast
  rw [osh, osh, ← map_conj_Osh hG.map_intCast iso left right, Subgroup.coe_map, Set.image_image]
  refine Set.image_congr fun h _ => ?_
  change _ = ratM φ * h.1 * ψ * ratM φ
  rw [Matrix.mul_assoc, left, Matrix.mul_one]

open scoped Function

variable [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good)
include h

/-- Theorem 31.4 on the machine. -/
theorem exists_generators : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, Generators s.prog C := by
  let ι := {i : GroupData × ℕ // i.1.query.Valid ∧ IsNil i.1.query.ring i.1.query.q i.2}
  have hx := GroupData.of_input (Poly.given (x := fun i : ι => i.1.1.input))
  have frames := GroupData.poly_toFrameData hx
  have hr := PairData.polyU_r (FrameData.poly_toPairData frames)
  have hq := GroupQuery.poly_of (Γ := .given _) (x := fun i : ι => i.1.1.query) (FrameData.poly_query frames)
    (GroupData.poly_Ω hx)
    (poly_span_matrices hr (GroupData.poly_gens hx))
  have both : Poly (.given fun i : ι => i.1.1.input) fun i => (i.1.1.query, i.1.1.query.prepared) :=
    hq.share fun query => query.mk (GroupQuery.poly_prepared query (·.1.2.1))
  have held := both.held
  obtain ⟨-, c, size⟩ := Pair.solves_groups h.gen
  let S (i : ι) := groupsSteps c i.1.1.r (Module.finrank ℤ i.1.1.query.ring) i.1.2 i.1.1.query.R 1
  have le (i : ι) : (i.1.1.query.toGen.sz : ℝ) ≤ ((leafCount i.1.1.query + 2) ^ c : ℕ) * S i :=
    (size _ _ _ i.2.1 i.2.2 (Nat.le_add_left ..) (Nat.le_add_right _ 2)).trans_eq (by
      simp only [S, groupsSteps, Nat.cast_one, one_pow, mul_one, Nat.cast_pow]
      exact mul_comm ..)
  have radius (i : ι) : 1 ≤ i.1.1.query.R := Real.one_le_sqrt.2 (mod_cast le_max_left ..)
  have one (i : ι) : 1 ≤ S i := by
    have : 1 ≤ Module.finrank ℤ i.1.1.query.ring := i.2.1.toGen.params.one_le_D
    simp only [S, groupsSteps, Nat.cast_one, one_pow, mul_one]
    exact Real.one_le_rpow (Nat.one_le_cast.2 (by split <;> omega)) (add_nonneg (Real.logb_nonneg one_lt_two
      (one_le_mul_of_one_le_of_one_le (radius i) (mod_cast i.2.2.one_le))) (Nat.cast_nonneg _))
  let := preparedGroups
  obtain ⟨P, C₀, books, H⟩ := h.solvesReady (·.1.1.query.toGen.sz) Circuits.via_groups (solves_prepared h.gen)
    (.holding both) (q := fun i : ι => i.1.1.query) held (·.2.1)
    ((Gauge.of_le (GroupQuery.poly_sz held.fst (·.2.1) held.snd) ((hq.leafCount.add (.const 2)).pow c) (fun i =>
      one_le_mul_of_one_le_of_one_le (mod_cast Nat.one_le_pow _ _ (by omega)) (one i)) le _ fun _ _ => id).mono
      (by simp) fun _ => le_rfl) (.one _) one
  refine ⟨P, C₀ + c, fun C hC => ⟨books, fun x R₁ R₂ f v sets nil => ?_⟩⟩
  obtain ⟨frames, hR⟩ := v.query
  let i : ι := ⟨(x, f), ⟨frames, valid_endStr sets, f, nil⟩, nil⟩
  have steps := groupsSteps_mono (C := c) (C' := C) (β := 1) (by omega) v.pair.1 le_rfl
    (le_refl (Module.finrank ℤ x.query.ring)) nil.one_le (radius i) hR le_rfl le_rfl
  refine (H C (by omega) i).mono (fun β _ => ?_) fun _ _ => (one_mul _).le
  simp only [S, groupsSteps, Nat.cast_one, one_pow, mul_one] at steps ⊢
  exact mul_le_mul_of_nonneg_right steps (by positivity)

/-- Theorem 31.7 (a): the algorithm, on the machine. -/
theorem exists_oshGenerators : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, OshGenerators s.prog C := by
  let ι := {q // oshTask.Valid q}
  have input := Poly.given (x := fun q : ι => (q.1.G, q.1.ε))
  have hn := input.fst.enum_of_matrix.un
  have hq : Poly (.given _) fun q : ι => q.1 := FormQuery.poly_of hn input.fst input.snd
  obtain ⟨steps, space, le⟩ := gauges_front hn hn (fun q => ⟨q.2.1.pos, q.2.1.pos⟩) (same := Eq on (·.1.m))
    fun _ _ e => congrArg₂ _ e e
  obtain ⟨P, C₀, books, H⟩ := h.solvesTask _ Circuits.via_osh h.solves_osh hq (·.2) steps space le
  exact ⟨P, C₀, fun C hC => ⟨books, fun q hn hG hε =>
    H C hC ⟨q, ⟨one_le_two.trans hn, hG, hε⟩, hn⟩⟩⟩

end QL.Iso
