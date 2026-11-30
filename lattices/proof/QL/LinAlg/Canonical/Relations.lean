/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Canonical.Basic
import QL.LinAlg.Echelon.Basic

/-! # Integer relations among vectors; intersections and preimages of subgroups -/

public section

namespace QL

open Module Submodule Matrix

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {n ν : ℕ} {X : Submodule ℤ M}

/-- The matrix `[A | 1]`. -/
@[expose] def withOne (A : Fin n → Fin ν → ℤ) : Matrix (Fin n) (Fin (ν + n)) ℤ :=
  of fun l => Fin.append (A l) (Pi.single l 1)

theorem abs_withOne_le {g : Fin n → Fin ν → ℤ} {l} {B : ℤ} (hB : 1 ≤ B) (h : ∀ c, |g l c| ≤ B) (c) :
    |(withOne g).row l c| ≤ B := by
  induction c using Fin.addCases with
  | left c => simpa [withOne] using h c
  | right c =>
    simp only [withOne, Matrix.row, of_apply, Fin.append_right, Pi.single_apply]
    split <;> simp [hB, zero_le_one.trans hB]

theorem vecMul_withOne (A : Fin n → Fin ν → ℤ) (z : Fin n → ℤ) : z ᵥ* withOne A = Fin.append (latticePoint A z) z := by
  ext c
  induction c using Fin.addCases <;> simp [withOne, vecMul, dotProduct, latticePoint_apply, Pi.single_apply]

theorem linearIndependent_withOne (A : Fin n → Fin ν → ℤ) : LinearIndependent ℤ (withOne A).row :=
  vecMul_injective_iff.1 fun z z' e => funext fun j => by simpa [vecMul_withOne] using congrFun e (.natAdd ν j)

/-- The second part of a vector whose first part is zero. -/
@[expose] def relationPart (v : Fin (ν + n) → ℤ) (c : Fin n) : ℤ :=
  if ∀ j, v (.castAdd n j) = 0 then v (.natAdd ν c) else 0

/-- The rows of a Hermite normal form that vanish in the first columns span the vectors that do. -/
private theorem IsHNF.apply_castAdd_eq_zero {k : ℕ} {T : Matrix (Fin k) (Fin (ν + n)) ℤ} (h : IsHNF T) {z : Fin k → ℤ}
    (hz : ∀ j, (z ᵥ* T) (.castAdd n j) = 0) (l) (hl : z l ≠ 0) (j) : T l (.castAdd n j) = 0 := by
  obtain ⟨p, h⟩ := h.exists_with
  have row := (h.isLeadingEntry l).row_ne_zero
  obtain ⟨m, c, lead, hm, first, e⟩ := h.isRowEchelon.exists_first ⟨l, hl, row⟩
  obtain rfl := (h.isLeadingEntry m).unique lead
  have hp : ν ≤ p m := not_lt.1 fun hp => mul_ne_zero hm (h.pos m).ne' (e _ le_rfl ▸ hz ⟨p m, hp⟩)
  exact h.zero l _ ((j.2.trans_le hp).trans_le (h.mono.monotone (first l hl row)))

/-- The relations between the rows of `A`, from the HNF basis of `[A | 1]`. -/
theorem relations_int (A : Fin n → Fin ν → ℤ) :
    relations A = span ℤ (Set.range fun l => relationPart (zgen (rowSpan (withOne A)) l)) := by
  obtain ⟨hT, e⟩ := hnfBasis_spec (P := rowSpan (withOne A)) rfl
  rw [zgen_int]
  generalize hnfBasis _ _ = T at hT e
  refine le_antisymm (fun z hz => ?_) (span_le.2 (Set.range_subset_iff.2 fun l => ?_))
  · obtain ⟨w, hw⟩ := mem_span_row.1 (e.ge (mem_span_row.2 ⟨z, rfl⟩))
    rw [vecMul_withOne, LinearMap.mem_ker.1 hz] at hw
    refine mem_span_iff_latticePoint.2 ⟨w, funext fun c => ?_⟩
    rw [← Fin.append_right 0 z c, ← hw, latticePoint_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : w l = 0
    · simp [hl]
    · simp [relationPart, hT.apply_castAdd_eq_zero (fun j => by simp [hw]) l hl]
  · obtain ⟨z, hz : _ = T l⟩ := mem_span_row.1 (e.le (mem_spannedLattice_self T.row l))
    rw [← hz, vecMul_withOne]
    unfold relationPart
    by_cases hl : latticePoint A z = 0
    · simp [hl]
    · simp only [Fin.append_left, show ¬∀ j, latticePoint A z j = 0 from mt funext hl, ite_false]
      exact zero_mem _

/-- The combinations of the `u_j` that are mapped into the span of the `v_k`, from the relations. -/
theorem span_inf_comap_eq (u : Fin n → M) (v : Fin ν → M') (f : M →ₗ[ℤ] M') :
    spannedLattice u ⊓ (spannedLattice v).comap f =
      (relations (Fin.append (fun j => f (u j)) v)).map (latticePoint u ∘ₗ LinearMap.funLeft ℤ ℤ (Fin.castAdd _)) := by
  refine le_antisymm ?_ ?_
  · rintro x ⟨hx, hy⟩
    obtain ⟨a, rfl⟩ := mem_span_iff_latticePoint.1 hx
    obtain ⟨c, hc⟩ := mem_span_iff_latticePoint.1 (neg_mem (mem_comap.1 hy))
    exact ⟨Fin.append a c, by simp [latticePoint_append, ← map_latticePoint, hc],
      by simp [LinearMap.funLeft, Function.comp_def]⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, latticePoint_append, ← map_latticePoint, add_eq_zero_iff_eq_neg] at hz
    exact ⟨mem_span_iff_latticePoint.2 ⟨_, rfl⟩,
      mem_comap.2 (Set.mem_of_eq_of_mem hz (neg_mem (mem_span_iff_latticePoint.2 ⟨_, rfl⟩)))⟩

/-- A preimage is the first part of the relations between the images of the unit vectors and the basis. -/
theorem map_relations_append [ZGen M] [LawfulZGen M] (f : (Fin n → ℤ) →ₗ[ℤ] M) {Y : Submodule ℤ M}
    (h : Y.FG) :
    (relations (Fin.append (fun j => f (Pi.single j 1)) (zgen Y))).map (LinearMap.funLeft ℤ ℤ (Fin.castAdd _)) =
      Y.comap f := by
  have units := latticePoint_units (.id : _ →ₗ[ℤ] Fin n → ℤ)
  have meet := span_inf_comap_eq (fun j => LinearMap.id (R := ℤ) (Pi.single j 1)) (zgen Y) f
  rw [units, (isBasis_zgen h).spannedLattice_eq, inf_eq_right.2 fun z _ => mem_span_iff_latticePoint.2
    ⟨z, LinearMap.congr_fun units z⟩] at meet
  exact meet.symm

theorem inf_comap_eq [ZGen M] [LawfulZGen M] [ZGen M'] [LawfulZGen M'] {Y : Submodule ℤ M'} (hX : X.FG)
    (hY : Y.FG) (f : M →ₗ[ℤ] M') :
    X ⊓ Y.comap f = (relations (Fin.append (fun j => f (zgen X j)) (zgen Y))).map
      (latticePoint (zgen X) ∘ₗ LinearMap.funLeft ℤ ℤ (Fin.castAdd _)) := by
  rw [← span_inf_comap_eq, (isBasis_zgen hX).spannedLattice_eq, (isBasis_zgen hY).spannedLattice_eq]

end QL
