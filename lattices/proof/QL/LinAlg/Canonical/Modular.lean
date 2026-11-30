/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Canonical.Solve
public import PaperDetails.Common.RatLattice
import QL.LinAlg.Integer.Columns

/-! # Linear systems modulo integers, by an integer solution for representatives and the moduli -/

public section

namespace QL

open Matrix Submodule

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι] {o : ι → ℕ} {n : ℕ}

/-- The vectors that vanish modulo `o i` in the coordinate `i`. -/
theorem _root_.Submodule.mem_span_single_iff {y : ι → ℤ} :
    y ∈ span ℤ (Set.range fun i => Pi.single i (o i : ℤ)) ↔ ∀ i, (y i : ZMod (o i)) = 0 := by
  simp [mem_span_iff_latticePoint, ZMod.intCast_zmod_eq_zero_iff_dvd, funext_iff, latticePoint_apply, Pi.single_apply,
    Dvd.dvd, Classical.skolem, eq_comm, mul_comm]

theorem latticePoint_intSolve_mod (e : Fin n ≃ α ⊕ ι) {g : α → ∀ i, ZMod (o i)} {x} (h : x ∈ span ℤ (Set.range g)) :
    latticePoint g (fun a => intSolve (Sum.elim (fun a i => ((g a i).cast : ℤ)) (fun i => Pi.single i (o i : ℤ)) ∘ e)
      (fun i => (x i).cast) (e.symm (.inl a))) = x := by
  obtain ⟨z, rfl⟩ := mem_span_iff_latticePoint.1 h
  have solved := sub_latticePoint_intSolve_mem e (g := fun a i => (g a i).cast)
    (b := fun i => (latticePoint g z i).cast)
    (mem_sup.2 ⟨_, mem_span_iff_latticePoint.2 ⟨z, rfl⟩, _, (mem_span_single_iff (o := o)).2 fun i => by
      simp [latticePoint_apply], add_sub_cancel ..⟩)
  refine funext fun i => Eq.symm ?_
  simpa [latticePoint_apply, sub_eq_zero] using mem_span_single_iff.1 solved i

theorem mulVec_solveMod [Enumeration α] [Enumeration ι] {q : ℕ} {A : Matrix ι α (ZMod q)} {b : ι → ZMod q}
    (h : ∃ x, A *ᵥ x = b) : A *ᵥ solveMod A b = b := by
  obtain ⟨x, rfl⟩ := h
  have gens : modGens A = fun k => ratV ((Sum.elim (fun a i => ((A.col a i).cast : ℤ))
      (fun i => Pi.single i (q : ℤ)) ∘ Enumeration.equiv (α ⊕ ι)) k) := by
    ext k j
    rw [modGens, Function.comp_apply]
    cases Enumeration.equiv (α ⊕ ι) k <;> simp [Pi.single_apply]
  have solved := latticePoint_intSolve_mod (o := fun _ => q) (g := A.col) (x := A *ᵥ x) (Enumeration.equiv _)
    (mem_span_iff_latticePoint.2 ⟨fun a => (x a).cast, (latticePoint_col ..).trans
      (congrArg _ (funext fun a => ZMod.intCast_zmod_cast (x a)))⟩)
  rwa [latticePoint_col, ← intSolve_map ratV_injective, ← gens] at solved

end QL
