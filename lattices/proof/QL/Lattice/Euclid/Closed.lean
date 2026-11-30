/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Orthogonal
public import QL.Tactic.Small

/-! # Closed subgroups of a Euclidean space -/

public section

namespace QL.Euclid

open Filter Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {H : AddSubgroup V}

/-- The union of the lines through `0` that lie in `H`. -/
@[expose] def lineality (H : AddSubgroup V) : Submodule ℝ V where
  carrier := {x | ∀ t : ℝ, t • x ∈ H}
  add_mem' ha hb t := by simpa using add_mem (ha t) (hb t)
  zero_mem' t := by simp
  smul_mem' c x hx t := smul_smul t c x ▸ hx _

theorem mem_of_mem_lineality {x : V} (hx : x ∈ lineality H) : x ∈ H := one_smul ℝ x ▸ hx 1

/-- A limit of the directions of short vectors of a closed subgroup spans a line in it. -/
private theorem mem_lineality_of_tendsto (hH : IsClosed (H : Set V)) {x : ℕ → V} (mem : ∀ k, x k ∈ H)
    (ne : ∀ k, x k ≠ 0) (short : Tendsto (fun k => ‖x k‖) atTop (𝓝 0)) {e : V}
    (direction : Tendsto (fun k => ‖x k‖⁻¹ • x k) atTop (𝓝 e)) : e ∈ lineality H := fun t => by
  have pos (k) : 0 < ‖x k‖ := norm_pos_iff.2 (ne k)
  have multiples : Tendsto (fun k => (⌊t / ‖x k‖⌋ : ℝ) * ‖x k‖) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k => t - ‖x k‖) (by simpa using short.const_sub t)
      tendsto_const_nhds (fun k => ?_) fun k => (le_div_iff₀ (pos k)).1 (Int.floor_le _)
    calc t - ‖x k‖ = (t / ‖x k‖ - 1) * ‖x k‖ := by field_simp [(pos k).ne']
      _ ≤ ⌊t / ‖x k‖⌋ * ‖x k‖ := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor _).le (pos k).le
  refine hH.mem_of_tendsto (multiples.smul direction) (.of_forall fun k => ?_)
  simp only [smul_smul, mul_inv_cancel_right₀ (pos k).ne', Int.cast_smul_eq_zsmul]
  exact zsmul_mem (mem k) _

variable [FiniteDimensional ℝ V]

/-- In the orthogonal complement of its lines, `0` is an isolated point of a closed subgroup. -/
private theorem exists_isolated_orthogonal_lineality (hH : IsClosed (H : Set V)) :
    ∃ δ > 0, ∀ x ∈ H, x ∈ (lineality H)ᗮ → ‖x‖ < δ → x = 0 := by
  by_contra! not_isolated
  choose x mem orthogonal norm_lt ne using fun k : ℕ => not_isolated (1 / (k + 1)) (by positivity)
  have short : Tendsto (fun k => ‖x k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨e, unit, σ, hσ, direction⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq (x := fun k => ‖x k‖⁻¹ • x k)
    fun k => by simp [norm_smul, ne k]
  have e_orthogonal : e ∈ (lineality H)ᗮ := (lineality H).isClosed_orthogonal.mem_of_tendsto direction
    (.of_forall fun k => Submodule.smul_mem _ _ (orthogonal _))
  have e_mem : e ∈ lineality H :=
    mem_lineality_of_tendsto hH (fun k => mem (σ k)) (fun k => ne (σ k)) (short.comp hσ.tendsto_atTop) direction
  have e_zero : e = 0 := inner_self_eq_zero.1 (e_orthogonal e e_mem)
  simp [e_zero] at unit

/-- The part of a closed subgroup that is orthogonal to its lines is discrete. -/
theorem discrete_inf_orthogonal_lineality (hH : IsClosed (H : Set V)) :
    DiscreteTopology ↥(H.toIntSubmodule ⊓ (lineality H)ᗮ.restrictScalars ℤ) := by
  obtain ⟨δ, hδ, isolated⟩ := exists_isolated_orthogonal_lineality hH
  refine discreteTopology_of_isOpen_singleton_zero (Metric.isOpen_singleton_iff.2 ⟨δ, hδ, fun x near => ?_⟩)
  exact Subtype.ext (isolated x x.2.1 x.2.2 (by simpa using near))

end QL.Euclid
