/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Model.Lawful
public import QL.Quantum.Ops.Act
import Batteries.Data.BitVec.Lemmas
import QL.Quantum.Ops.Placed
public import PaperDetails.Common.Gates

/-! # Words of the trusted machine as functions on qubits, its gates as lists of our gates -/

public section

theorem BitVec.ofFnLE_getElem {w : ℕ} (x : BitVec w) : .ofFnLE (x[·]) = x :=
  BitVec.eq_of_getElem_eq fun _ _ => BitVec.getElem_ofFnLE ..

theorem BitVec.ofFnLE_getLsbD {w : ℕ} (x : BitVec w) : .ofFnLE (fun i => x.getLsbD i.1) = x := by ext; simp

/-- A word is determined by its extension by zeros. -/
theorem QL.setWidth_injective {n m : ℕ} (le : n ≤ m) : (BitVec.setWidth m : BitVec n → _).Injective := fun x y e => by
  simpa [le] using congrArg (·.setWidth n) e

open Crypto in
theorem QL.setWidth_eq_setBits {n w : ℕ} (le : n ≤ w) (u : BitVec n) :
    u.setWidth w = setBits (Fin.castLE le) u 0 := by
  refine (eq_setBits_iff (Fin.castLE_injective le) ..).2 ⟨fun j off => ?_, BitVec.eq_of_getElem_eq fun j hj => ?_⟩
  · simp [BitVec.getLsbD_of_ge u j (not_lt.1 fun lt => off ⟨j, lt⟩ rfl)]
  · simp [getElem_pick', BitVec.getLsbD_eq_getElem hj]

namespace QL.Elem

open Crypto Quantum Matrix

variable {w : ℕ}

theorem pick_one (i : Fin w) (x : BitVec w) : pick (fun _ : Fin 1 => i) x = bif bitsEquiv _ x i then 1#1 else 0#1 := by
  ext j hj
  obtain rfl : j = 0 := by omega
  rw [getElem_pick', bitsEquiv_apply]
  cases x[i.1] <;> simp

theorem agree_one (i : Fin w) (y x : BitVec w) :
    AgreeOff (fun _ : Fin 1 => i) y x ↔ ∀ j ≠ i, bitsEquiv _ y j = bitsEquiv _ x j :=
  forall_congr' fun _ => imp_congr_left ((forall_const _).trans ne_comm)

/-- A gate of the machine as a list of our gates. -/
@[expose] def gatesOf : Placed w → Circ (Fin w)
  | ⟨.x, q, _⟩ => [.ccx [] (q 0)]
  | ⟨.h, q, _⟩ => [.h (q 0)]
  | ⟨.s, q, _⟩ => [.t (q 0), .t (q 0)]
  | ⟨.t, q, _⟩ => [.t (q 0)]
  | ⟨.cnot, q, _⟩ => [.ccx [q 0] (q 1)]
  | ⟨.ccx, q, _⟩ => [.ccx [q 0, q 1] (q 2)]

theorem wf_gatesOf [Extra] (g : Placed w) : (gatesOf g).WF := by
  obtain ⟨g, q, hq⟩ := g
  cases g <;> simp [gatesOf, Circ.WF, Gate.WF, hq.eq_iff]

private theorem on_diagonal (c : ℂ) (i : Fin w) :
    onQubits (diagonal fun u : BitVec 1 => if u = 1#1 then c else 1) (fun _ => i) =
    (diagonal fun u : Fin w → Bool => bif u i then c else 1).submatrix (bitsEquiv _) (bitsEquiv _) := by
  ext y x
  simp only [onQubits, of_apply, agree_one, pick_one, submatrix_apply, diagonal_apply, funext_iff]
  by_cases e : ∀ j, bitsEquiv _ y j = bitsEquiv _ x j
  · simp only [e]; cases bitsEquiv _ x i <;> simp
  · rw [ite_eq_right e, ite_eq_right_iff]
    refine fun h => ite_eq_right fun h' => e fun j => if hj : j = i then hj ▸ ?_ else h j hj
    revert h'; cases bitsEquiv _ y i <;> cases bitsEquiv _ x i <;> decide

/-- The list of our gates applies the operator of the gate. -/
theorem onQubits_eq (g : Placed w) :
    g.operator = (gatesOp (gatesOf g)).submatrix (bitsEquiv _) (bitsEquiv _) := by
  obtain ⟨g, q, hq⟩ := g
  change onQubits g.mat q = _
  have gate (G : Crypto.Gate) (hG : G = .x ∨ G = .cnot ∨ G = .ccx) (q : Fin G.numQubits → Fin w) (hq : q.Injective)
      {cs t} (e : ∀ x, gateMap G q x = flipIf (cs.all (bitsEquiv _ x)) t x) :
      onQubits G.mat q = (gatesOp [.ccx cs t]).submatrix (bitsEquiv _) (bitsEquiv _) := by
    ext y x
    rw [gatesOp_cons, gatesOp_nil, Matrix.one_mul, onQubits_gateMap hG hq, Gate.op, submatrix_apply,
      funMatrix_apply]
    refine if_congr ((bitsEquiv w).injective.eq_iff.symm.trans (congrArg (_ = ·) (funext fun j => ?_)).to_iff)
      rfl rfl
    by_cases h : j = t <;> simp [bitsEquiv, e, getElem_flipIf, h, Fin.val_inj]
  have one (q : Fin 1 → Fin w) : ∃ i, q = fun _ => i := ⟨q 0, funext fun j => congrArg q (Subsingleton.elim ..)⟩
  cases g with
  | x => exact gate _ (by simp) q hq fun _ => rfl
  | cnot => exact gate _ (by simp) q hq fun _ => by simp [gateMap]
  | ccx => exact gate _ (by simp) q hq fun _ => by simp [gateMap]
  | h =>
    ext y x
    obtain ⟨i, rfl⟩ := one q
    simp only [gatesOf, gatesOp_cons, gatesOp_nil, Matrix.one_mul, onQubits, of_apply, agree_one, pick_one, Gate.op,
      submatrix_apply]
    cases bitsEquiv _ y i <;> cases bitsEquiv _ x i <;> simp [Crypto.Gate.mat]
  | t =>
    have phase : Crypto.Gate.t.mat = diagonal fun u => if u = 1#1 then Lang.ω₈ else 1 := by
      ext u v; simp [Crypto.Gate.mat, diagonal_apply, Lang.ω₈]
    obtain ⟨i, rfl⟩ := one q
    simpa only [phase, gatesOf, gatesOp_cons, gatesOp_nil, Matrix.one_mul, Gate.op] using on_diagonal _ i
  | s =>
    have phase : Crypto.Gate.s.mat = diagonal fun u => if u = 1#1 then Complex.I else 1 := by
      ext u v; simp [Crypto.Gate.mat, diagonal_apply]
    have square : Lang.ω₈ * Lang.ω₈ = Complex.I := (sq _).symm.trans Lang.ω₈_sq
    obtain ⟨i, rfl⟩ := one q
    simp only [phase, gatesOf, gatesOp_cons, gatesOp_nil, Matrix.one_mul, Gate.op, diagonal_mul_diagonal]
    refine (on_diagonal _ i).trans ?_
    congr 2
    funext u
    cases u i <;> simp [square]

theorem circuitOp_eq_gatesOp (l : List (Placed w)) :
    circuitOperator l = (gatesOp (l.flatMap gatesOf)).submatrix (bitsEquiv _) (bitsEquiv _) := by
  rw [circuitOp_eq, gatesOp, wordProd_flatMap, submatrix_wordProd]
  exact congrArg (wordProd · l) (funext onQubits_eq)

end QL.Elem
