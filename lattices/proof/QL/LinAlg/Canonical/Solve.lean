/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Canonical.Basic
import QL.LinAlg.Echelon.Basic
import QL.LinAlg.Span.Basic

/-! # Integer solutions of linear systems; coordinates, preimages and complements -/

public section

namespace QL

open Module Submodule Matrix

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {n : ℕ}

/-- The relation `(1, z)` is a combination of the HNF basis of `K`, in which one row only, with the entry `± 1`, does
not begin with zero. -/
theorem latticePoint_intSolve {g : Fin n → M} {b : M} (h : b ∈ span ℤ (Set.range g)) :
    latticePoint g (intSolve g b) = b := by
  obtain ⟨z, hz⟩ := mem_span_iff_latticePoint.1 h
  unfold intSolve
  set K := relations (Fin.cons (-b) g : Fin (n + 1) → M)
  have mem_K (w) : w ∈ K ↔ latticePoint g (Fin.tail w) = w 0 • b := by
    simp [K, latticePoint_apply, Fin.sum_univ_succ, Fin.tail, neg_add_eq_zero, @eq_comm _ (w 0 • b)]
  obtain ⟨form, e⟩ := hnfBasis_spec (P := K) rfl
  obtain ⟨p, hT⟩ := form.exists_with
  obtain ⟨c, hc⟩ := mem_span_row.1 (e.ge ((mem_K (Fin.cons 1 z)).2 (by simp [hz])))
  have sum_one : ∑ l, c l * zgen K l 0 = 1 := congrFun hc 0
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum_one ▸ one_ne_zero)
  have leads {l} (hl : zgen K l 0 ≠ 0) : (hnfBasis _ K).IsLeadingEntry l 0 := ⟨by simp, hl⟩
  have others_zero (l) (hl : l ≠ m) : zgen K l 0 = 0 :=
    by_contra fun a => hl (hT.isRowEchelon.row_unique (leads a) (leads (right_ne_zero_of_mul hm)))
  rw [Finset.sum_eq_single m (fun l _ hl => by simp [others_zero l hl]) (by simp)] at sum_one
  rw [(mem_K _).1 ((isBasis_zgen (X := K) .of_finite).latticePoint_mem _), latticePoint_apply, Finset.sum_apply,
    Finset.sum_eq_single m (fun l _ hl => by simp [others_zero l hl]) (by simp), Pi.smul_apply, smul_eq_mul,
    Int.isUnit_mul_self (.of_mul_eq_one_right _ sum_one), one_smul]

theorem intSolve_map {f : M →ₗ[ℤ] M'} (hf : Function.Injective f) (g : Fin n → M) (b : M) :
    intSolve (fun j => f (g j)) (f b) = intSolve g b := by
  have ker : relations (Fin.cons (-f b) fun j => f (g j) : Fin (n + 1) → M') =
      relations (Fin.cons (-b) g : Fin (n + 1) → M) :=
    Submodule.ext fun z => by
      simp [← map_eq_zero_iff f hf, latticePoint_apply, Fin.sum_univ_succ]
  rw [intSolve, ker, intSolve]

/-- An integer solution for two families of vectors solves for the first one up to the span of the second. -/
theorem sub_latticePoint_intSolve_mem {α β : Type} [Fintype α] [Fintype β] (e : Fin n ≃ α ⊕ β) {g : α → M} {g' : β → M}
    {b : M} (h : b ∈ span ℤ (Set.range g) ⊔ span ℤ (Set.range g')) :
    b - latticePoint g (fun a => intSolve (Sum.elim g g' ∘ e) b (e.symm (.inl a))) ∈ span ℤ (Set.range g') := by
  have solved := latticePoint_intSolve (g := Sum.elim g g' ∘ e) (b := b)
    (by rwa [e.surjective.range_comp, Set.Sum.elim_range, span_union])
  rw [latticePoint_apply, ← e.symm.sum_comp, Fintype.sum_sum_type] at solved
  exact mem_span_iff_latticePoint.2 ⟨_, eq_sub_of_add_eq' (by simpa [latticePoint_apply] using solved)⟩

namespace IsBasis

variable {K : Type} [Ring K] [Module K M] {b : Fin n → M} {X : Submodule ℤ M} (hb : IsBasis b X K) {x : M}
include hb

theorem latticePoint_intSolve (hx : x ∈ X) : latticePoint b (intSolve b x) = x :=
  QL.latticePoint_intSolve (hb.spannedLattice_eq.ge hx)

variable [CharZero K]

theorem intSolve_latticePoint (z : Fin n → ℤ) : intSolve b (latticePoint b z) = z :=
  hb.latticePoint_injective (hb.latticePoint_intSolve (hb.latticePoint_mem z))

end IsBasis

/-- The coordinates of an element in the canonical basis. -/
noncomputable abbrev zCoord [ZGen M] (X : Submodule ℤ M) (x : M) : Fin (finrank ℤ X) → ℤ := intSolve (zgen X) x

variable [ZGen M] [LawfulZGen M] {X : Submodule ℤ M}

theorem zSolve_mem (hX : X.FG) (f : M →ₗ[ℤ] M') (b : M') : zSolve X f b ∈ X := (isBasis_zgen hX).latticePoint_mem _

theorem map_zSolve (hX : X.FG) {f : M →ₗ[ℤ] M'} {b : M'} (h : b ∈ X.map f) : f (zSolve X f b) = b := by
  rw [zSolve, map_latticePoint, latticePoint_intSolve (map_eq_span_zgen hX f ▸ h)]

/-! ## Complements of a kernel -/

variable [ZGen M'] (hX : X.FG) (f : M →ₗ[ℤ] M')
include hX

theorem zLift_mem (j) : zLift X f j ∈ X := zSolve_mem hX _ _

variable [LawfulZGen M']

theorem map_zLift (j) : f (zLift X f j) = zgen (X.map f) j := map_zSolve hX ((isBasis_zgen (hX.map f)).mem j)

private theorem comp_zLift : f ∘ zLift X f = zgen (X.map f) := funext (map_zLift hX f)

theorem linearIndependent_zLift : LinearIndependent ℤ (zLift X f) :=
  .of_comp f (comp_zLift hX f ▸ (isBasis_zgen (hX.map f)).indep)

theorem disjoint_zLift : Disjoint (LinearMap.ker f) (span ℤ (Set.range (zLift X f))) :=
  (range_ker_disjoint (comp_zLift hX f ▸ (isBasis_zgen (hX.map f)).indep)).symm

theorem sup_zLift : X ⊓ LinearMap.ker f ⊔ span ℤ (Set.range (zLift X f)) = X :=
  inf_ker_sup_eq (spannedLattice_le.2 (zLift_mem hX f)) <| by
    rw [map_span_range, funext (map_zLift hX f)]
    exact (isBasis_zgen (hX.map f)).spannedLattice_eq.ge

end QL
