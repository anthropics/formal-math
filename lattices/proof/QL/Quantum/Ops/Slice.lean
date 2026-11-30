/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Ops.Calls.Act
import Batteries.Data.BitVec.Lemmas
import QL.Comb.List.Basic
public import QL.Quantum.Ops.Calls.Basic

/-! # An operator on `k` qubits that keeps some of them is a family of operators on the others -/

public section

namespace QL.Hole

open Crypto Matrix Ket Gate

/-- A unitary operator that keeps the content `x` of a first register is unitary on the second one. -/
theorem _root_.QL.Ket.IsUnitary.block {X A B : Type} [Fintype X] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {U : Matrix B B ℂ} (hU : IsUnitary U) (e : X × A ≃ B) {x : X}
    (keeps : ∀ x' ≠ x, ∀ p q, U (e (x', p)) (e (x, q)) = 0) :
    IsUnitary (U.submatrix (fun p => e (x, p)) fun p => e (x, p)) := by
  ext p q
  have whole := congrFun₂ hU (e (x, p)) (e (x, q))
  rw [mul_apply, ← e.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single x (fun x' _ hx => by simp [keeps x' hx]) (by simp)] at whole
  exact whole.trans (by simp [one_apply])

variable {k n : ℕ} (c : Fin k → Bool)

/-- The qubits that are controls. -/
@[expose] def controls : List (Fin k) := (List.finRange k).filter c

/-- The qubits that are not controls. -/
@[expose] def others : List (Fin k) := (List.finRange k).filter (!c ·)

theorem nodup_controls : (controls c).Nodup := (List.nodup_finRange k).filter _

theorem nodup_others : (others c).Nodup := (List.nodup_finRange k).filter _

@[simp] theorem mem_controls {j} : j ∈ controls c ↔ c j = true := by simp [controls]

@[simp] theorem mem_others {j} : j ∈ others c ↔ c j = false := by simp [others]

theorem disjoint_controls : (controls c).Disjoint (others c) := fun j => by simp +contextual

/-- The contents of the controls and of the other qubits. -/
@[expose] def split : BitVec k ≃ (Fin (controls c).length → Bool) × (Fin (others c).length → Bool) where
  toFun v := (read _ (controls c) (v[·]), read _ (others c) (v[·]))
  invFun p := .ofFnLE (put (controls c) p.1 (put (others c) p.2 fun _ => false))
  left_inv v := BitVec.eq_of_getElem_eq fun j hj => by
    rw [BitVec.getElem_ofFnLE]
    cases e : c ⟨j, hj⟩ <;> simp [put, Gate.read, e, List.idxOf_lt_length_of_mem]
  right_inv p := by
    simp only [Fin.getElem_fin, BitVec.getElem_ofFnLE, Fin.eta]
    rw [read_put rfl (nodup_controls c), read_put_of_disjoint (disjoint_controls c).symm,
      read_put rfl (nodup_others c)]

/-- What `U` does to the other qubits when the controls hold `x`. -/
@[expose] def slice (U : Matrix (BitVec k) (BitVec k) ℂ) (x : Fin (controls c).length → Bool) :
    Matrix (Fin (others c).length → Bool) (Fin (others c).length → Bool) ℂ :=
  U.submatrix (fun u => (split c).symm (x, u)) fun u => (split c).symm (x, u)

variable {c} {U : Matrix (BitVec k) (BitVec k) ℂ} (keeps : ∀ j x y, c j → U x y ≠ 0 → x[j] = y[j])
include keeps

private theorem eq_zero_of_ne {x y : BitVec k} (h : (split c x).1 ≠ (split c y).1) : U x y = 0 :=
  by_contra fun ne => h (funext fun i => congrArg (List.getD · i false)
    (List.map_congr_left fun j hj => keeps j x y ((mem_controls c).1 hj) ne))

theorem isUnitary_slice (hU : IsUnitary U) (x) : IsUnitary (slice c U x) :=
  hU.block (split c).symm fun _ ne _ _ => eq_zero_of_ne keeps (by simpa using ne)

/-- The operator on the qubits `q` applies its slice to the qubits that are not controls. -/
theorem onQubits_mulVec_slice {q : Fin k → Fin n} (hq : q.Injective) (F : (Fin n → Bool) → ℂ) (y : BitVec n) :
    (onQubits U q *ᵥ fun z : BitVec n => F (z[·])) y =
      (slice c U (read _ ((controls c).map q) (y[·])) *ᵥ fun u => F (put ((others c).map q) u (y[·])))
        (read _ ((others c).map q) (y[·])) := by
  have picked : split c (pick q y) = (read _ ((controls c).map q) (y[·]), read _ ((others c).map q) (y[·])) := by
    ext <;> simp [split, Gate.read, Function.comp_def, getElem_pick]
  have set (u) : (fun i : Fin n => (setBits q ((split c).symm ((split c (pick q y)).1, u)) y)[i]) =
      put ((others c).map q) u (y[·]) := funext fun i => by
    by_cases e : ∃ j, q j = i
    · obtain ⟨j, rfl⟩ := e
      rw [Fin.getElem_fin, getElem_setBits_at hq _ y j rfl]
      cases e : c j <;>
        simp [split, BitVec.getElem_ofFnLE, put, Gate.read, e, hq.eq_iff, List.idxOf_map hq,
          List.idxOf_lt_length_of_mem, getElem_pick]
    · rw [put, ite_eq_right fun h => e ((List.mem_map.1 h).imp fun _ => And.right)]
      exact getElem_setBits_off q _ y i.2 fun j e' => e ⟨j, Fin.ext e'⟩
  refine (onQubits_mulVec_apply hq ..).trans ?_
  rw [← (split c).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (split c (pick q y)).1]
  · simp only [set]
    rw [← (split c).symm_apply_apply (pick q y), picked, Equiv.apply_symm_apply]
    rfl
  · exact fun x' _ ne => Finset.sum_eq_zero fun w _ =>
      mul_eq_zero_of_left (eq_zero_of_ne keeps (by simpa using ne.symm)) _
  · simp

end QL.Hole
