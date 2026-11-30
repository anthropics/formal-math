/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Text.Append
public import Crypto.Asm.HostText
public import Crypto.Asm.Macro

/-! # The text of structured code -/

public section

namespace Crypto.Asm.Code

variable {Ω Ξ : Type}

/-- The instructions of the code, from position 0 on. -/
@[expose] def text (c : Code Ω Ξ) : Prog Ω Ξ := c.emit 0 .nil

theorem append_emit (c : Code Ω Ξ) (pc : ℕ) (P Q : Prog Ω Ξ) :
    (c.emit pc P).append Q = c.emit pc (P.append Q) := by
  have test (t : Test) (n : ℕ) (P : Prog Ω Ξ) : (t.emit n P).append Q = t.emit n (P.append Q) := by cases t <;> rfl
  induction c using stmt_induction generalizing pc P <;> simp only [emit, Prog.append, *]

private theorem later_emit (c : Code Ω Ξ) (pc n : ℕ) (P : Prog Ω Ξ) :
    (c.emit pc P).later n = c.emit (pc + n) (P.later n) := by
  have test (t : Test) (k : ℕ) (P : Prog Ω Ξ) : (t.emit k P).later n = t.emit (k + n) (P.later n) := by
    cases t <;> rfl
  induction c using stmt_induction generalizing pc P <;>
    simp only [emit, Prog.later, Instr.later, Nat.add_right_comm _ _ n, *]

theorem size_emit (c : Code Ω Ξ) (pc : ℕ) (P : Prog Ω Ξ) : (c.emit pc P).size = c.size + P.size := by
  have test (t : Test) (k : ℕ) (P : Prog Ω Ξ) : (t.emit k P).size = t.size + P.size := by
    cases t <;> simp [Test.emit, Prog.size, Nat.add_comm]
  induction c using stmt_induction generalizing pc P <;> simp only [emit, Prog.size, size, *] <;> omega

theorem emit_eq (c : Code Ω Ξ) (pc : ℕ) : c.emit pc .nil = c.text.later pc := by
  rw [text, later_emit, Nat.zero_add, Prog.later]

theorem text_mapNames {Ω' : Type} (f : Ω → Ω') (c : Code Ω Ξ) : (c.mapNames f id).text = c.text.mapNames f id :=
  emit_mapNames f id c 0 .nil

theorem text_seq (c d : Code Ω Ξ) : (c ;; d).text = c.text.andThen d.text := by
  rw [Prog.andThen, text, text, append_emit, size_emit]
  simp only [emit, emit_eq d, Nat.zero_add]
  rfl

theorem assemble_eq (c : Code Ω Ξ) : c.assemble = (Prog.atoms c.pool.load).andThen c.text := by
  rw [assemble, assembleWith, emit_eq, ← Pool.length_load, Prog.andThen, Prog.size_atoms, Prog.atoms_append]

theorem size_assemble (c : Code Ω Ξ) : c.assemble.size = c.pool.length + c.size := by
  rw [assemble, assembleWith, ← Prog.atoms_append, Prog.size_append, Prog.size_atoms, size_emit, Pool.length_load]
  rfl

theorem append_assemble (c : Code Ω Ξ) (P : Prog Ω Ξ) : c.assemble.append P = c.assembleWith c.pool P := by
  rw [assemble, assembleWith, assembleWith, show c.emit _ P = _ from (append_emit c _ .nil P).symm]
  induction c.pool.load <;> simp_all [Prog.append]

theorem emit_andThen (b : Block) (c : Code Ω Ξ) (pc : ℕ) (P : Prog Ω Ξ) :
    (b.andThen c).emit pc P = (b.code ;; c).emit pc P := by
  induction b generalizing pc with
  | nil => rfl
  | cons m b ih => exact (congrArg (m.code.emit pc) (ih _)).trans (by simp only [emit, Nat.add_assoc]; rfl)

theorem size_andThen (b : Block) (c : Code Ω Ξ) : (b.andThen c).size = (b.code ;; c).size := by
  simpa only [size_emit, Nat.add_right_cancel_iff] using congrArg Prog.size (emit_andThen b c 0 .nil)

theorem pool_andThen (b : Block) (c : Code Ω Ξ) : (b.andThen c).pool = (b.code ;; c).pool := by
  induction b with
  | nil => rfl
  | cons m b ih =>
    exact (congrArg (m.code.pool ∪ ·) ih).trans (Std.Associative.assoc (α := Pool) (op := (· ∪ ·)) ..).symm

theorem text_foldr {ι : Type} (c : ι → Code Ω Ξ) (is : List ι) :
    (is.foldr (c · ;; ·) skip).text = Prog.chain (is.map fun i => (c i).text) := by
  induction is with
  | nil => rfl
  | cons i is ih => exact (text_seq ..).trans (congrArg _ ih)

private theorem union_self (p : Pool) : p ∪ p = p := by
  have set (s : NatSet) : s.union s = s := by
    induction s with
    | empty => rfl
    | node a l r ihl ihr => exact (congrArg₂ (NatSet.node _) ihl ihr).trans (congrArg (NatSet.node · l r) a.or_self)
  exact Pool.ext (set _) (set _)

/-- The literals of a sequence depend only on the codes that occur. -/
theorem pool_foldr {ι : Type} {c : ι → Code Ω Ξ} {is all : List ι} (h : ∀ i, i ∈ all ↔ i ∈ is) :
    (is.foldr (c · ;; ·) skip).pool = (all.foldr (c · ;; ·) skip).pool := by
  classical
  have : Std.IdempotentOp (α := Pool) (· ∪ ·) := ⟨union_self⟩
  have fold (l : List ι) : (l.foldr (c · ;; ·) skip).pool =
      l.toFinset.fold (· ∪ · : Pool → Pool → Pool) ∅ fun i => (c i).pool := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.toFinset_cons, Finset.fold_insert_idem, ← ih]; rfl
  rw [fold, fold, List.toFinset.ext_iff.2 h]

end Crypto.Asm.Code
