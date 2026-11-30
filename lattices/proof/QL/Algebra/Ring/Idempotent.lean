/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Module.Torsion.Field

/-! # Idempotents of a commutative ring: primitive ones, orthogonal families -/

public section

namespace QL

variable {K : Type} [CommRing K]

/-! ## Primitive idempotents -/

/-- `ε` is a primitive idempotent of the commutative ring `K`. -/
structure IsPrimIdem (ε : K) : Prop where
  idem : IsIdempotentElem ε
  ne_zero : ε ≠ 0
  prim : ∀ f, IsIdempotentElem f → f * ε = 0 ∨ f * ε = ε

section
variable {ε ε' : K} {l : List K}

theorem IsPrimIdem.eq_of_mul_ne_zero (h : IsPrimIdem ε) (h' : IsPrimIdem ε') (ne : ε * ε' ≠ 0) : ε = ε' := by
  rw [← (h'.prim _ h.idem).resolve_left ne, mul_comm, (h.prim _ h'.idem).resolve_left (mul_comm ε ε' ▸ ne)]

theorem IsPrimIdem.mul_eq_zero (h : IsPrimIdem ε) (h' : IsPrimIdem ε') (ne : ε ≠ ε') : ε * ε' = 0 :=
  by_contra fun meet => ne (h.eq_of_mul_ne_zero h' meet)

theorem IsPrimIdem.mul_sum_eq_zero (h : IsPrimIdem ε) (prim : ∀ ε ∈ l, IsPrimIdem ε) (hn : ε ∉ l) : ε * l.sum = 0 := by
  rw [← List.map_id l, ← List.sum_map_mul_left]
  exact List.sum_eq_zero (List.forall_mem_map.2 fun ε' h' => h.mul_eq_zero (prim _ h') fun e => hn (e ▸ h'))

open Classical in
theorem IsPrimIdem.mul_sum (h : IsPrimIdem ε) (nodup : l.Nodup) (prim : ∀ ε ∈ l, IsPrimIdem ε) :
    ε * l.sum = if ε ∈ l then ε else 0 := by
  split_ifs with mem
  · rw [← List.sum_erase mem, mul_add, h.idem.eq,
      h.mul_sum_eq_zero (fun _ h' => prim _ (List.mem_of_mem_erase h')) nodup.not_mem_erase, add_zero]
  · exact h.mul_sum_eq_zero prim mem

/-- Primitive idempotents with the sum `1` are all there are. -/
theorem mem_iff_isPrimIdem (prim : ∀ ε ∈ l, IsPrimIdem ε) (sum : l.sum = 1) (ε : K) : ε ∈ l ↔ IsPrimIdem ε :=
  ⟨prim ε, fun hε => by_contra fun hn => hε.ne_zero (by rw [← hε.mul_sum_eq_zero prim hn, sum, mul_one])⟩

/-! ## Orthogonal families -/

end

theorem _root_.OrthogonalIdempotents.linearIndependent {F : Type} [Field F] [Algebra F K] {ι : Type} [Fintype ι]
    {ε : ι → K} (h : OrthogonalIdempotents ε) (ne : ∀ i, ε i ≠ 0) : LinearIndependent F ε := by
  refine Fintype.linearIndependent_iff.2 fun c sum j => ?_
  have component := congrArg (· * ε j) sum
  simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at component
  rw [Finset.sum_eq_single j (fun i _ differ => by rw [h.ortho differ, smul_zero]) (by simp), (h.idem j).eq]
    at component
  exact (smul_eq_zero_iff_left (ne j)).1 component

end QL
