/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Guard
public import Crypto.Asm.Alloc
public import Crypto.Asm.Overhead
public import Crypto.Asm.Lift
import Crypto.Util.ByRecursor

/-! # One code measured against another -/

public section

namespace Crypto.Asm

variable {Ω Ξ : Type} {p q : Pool} {k l : ℕ} {c c' d d' e u : Code Ω Ξ}

by_recursor
/-- The code hosts no program, has no quantum instruction and loads no address from the memory. -/
@[expose] def Code.hostFree : {r : Role} → Code Ω Ξ r → Bool
  | _, .seq a b | _, .ite _ a b => a.hostFree && b.hostFree
  | _, .loop _ a _ => a.hostFree
  | _, .atom u => match u with
    | .ald .. => false
    | _ => true
  | _, .skip | _, .call .. => true
  | _, _ => false

theorem Code.hostFree_seq : (c.seq d).hostFree ↔ c.hostFree ∧ d.hostFree := Bool.and_eq_true_iff

theorem Code.avoids_of_hostFree {q names} (h : c.hostFree) : c.Avoids q names := by
  induction c using Code.stmt_induction with
  | host | qcall | gate | measure => cases h
  | seq _ _ ih ih' | ite _ _ _ ih ih' => exact (Bool.and_eq_true_iff.1 h).imp ih ih'
  | loop _ _ _ ih => exact ih h
  | call => exact id
  | _ => trivial

private theorem mem_data_union {v : ℕ} : v ∈ (p ∪ q).data ↔ v ∈ p.data ∨ v ∈ q.data := NatSet.mem_union
private theorem mem_addr_union {v : ℕ} : v ∈ (p ∪ q).addr ↔ v ∈ p.addr ∨ v ∈ q.addr := NatSet.mem_union
attribute [local grind =] Pool.subset_iff mem_data_union mem_addr_union
attribute [local grind =] Code.length Code.pool Code.hostFree

/-- The length of `c` is at most `2 k` times that of `d`, plus that of `e` (the factor two pays the jump that a
conditional around `e` may need); its literals and what it hosts are among those of `d` and `e`. -/
@[local grind cases, local grind intro] structure Code.Within (k : ℕ) (e c d : Code Ω Ξ) : Prop where
  pos : 0 < k
  length : c.length ≤ 2 * k * d.length + e.length
  pool : c.pool ⊆ d.pool ∪ e.pool
  hostFree : d.hostFree → e.hostFree → c.hostFree

namespace Code.Within

private theorem notMem_data {v : ℕ} : v ∉ (∅ : Pool).data := NatSet.notMem_empty v

private theorem notMem_addr {v : ℕ} : v ∉ (∅ : Pool).addr := NatSet.notMem_empty v

attribute [local grind .] Pool.empty_subset notMem_data notMem_addr
attribute [local grind =] Nat.mul_add Nat.add_mul

theorem refl (hk : 0 < k) : Within k .skip c c :=
  ⟨hk, Nat.le_mul_of_pos_left _ (by omega), by grind, fun h _ => h⟩

/-- A code in the place of `skip`. -/
theorem hole : Within 1 c c .skip := ⟨Nat.one_pos, Nat.le_add_left .., Pool.subset_union_right, fun _ => id⟩

theorem left (h : Within k e c d) (h' : Within k .skip c' d') : Within k e (c.seq c') (d.seq d') := by grind

theorem right (h : Within k .skip c d) (h' : Within k e c' d') : Within k e (c.seq c') (d.seq d') := by grind

theorem add (h : Within k .skip c d) (h' : Within l .skip c' d) : Within (k + l) .skip (c.seq c') d := by grind

theorem first : Within 1 .skip c (c.seq d) := by grind

theorem last (h : Within 1 .skip c d) : Within 1 .skip c (c'.seq d) := by grind

theorem seq_skip (h : Within k .skip c d) : Within k .skip (c.seq .skip) d := by grind

theorem andThen (h : Within k e c d) (b : Block) : Within k e (b.andThen c) (b.andThen d) := by
  induction b with
  | nil => exact h
  | cons _ _ ih => exact (refl h.pos).right ih

theorem loop (h : Within k e c d) (t t' : Test) : Within k e (.loop t c t') (.loop t d t') := by
  have test (x : ℕ) : x ≤ 2 * k * x := Nat.le_mul_of_pos_left _ (by have := h.pos; omega)
  have := test t.size
  have := test t'.size
  grind

private theorem ite_taken (h : Within k e c d) (pre test) :
    Within k e (Guard.ite ⟨pre, test, true⟩ c u) (Guard.ite ⟨pre, test, true⟩ d u) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 h.pos
  refine andThen ?_ pre
  cases test <;> simp only [↓reduceIte] <;> (repeat' split) <;> grind [Test.size, Test.pool]

private theorem ite_passed (h : Within k e c d) (pre test) :
    Within k e (Guard.ite ⟨pre, test, false⟩ c u) (Guard.ite ⟨pre, test, false⟩ d u) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 h.pos
  refine andThen ?_ pre
  cases test <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (repeat' split) <;> grind [Test.size, Test.pool]

theorem ite_left (h : Within k e c d) (g : Guard) : Within k e (g.ite c u) (g.ite d u) := by
  obtain ⟨pre, test, _ | _⟩ := g
  exacts [h.ite_passed .., h.ite_taken ..]

theorem ite_right (h : Within k e c d) (g : Guard) : Within k e (g.ite u c) (g.ite u d) := by
  obtain ⟨pre, test, _ | _⟩ := g
  exacts [h.ite_left ⟨pre, test, true⟩, h.ite_left ⟨pre, test, false⟩]

theorem overhead (h : Within k e c d) : c.overhead ≤ 2 * k * d.overhead + e.overhead := by
  have pool := Pool.length_le_add h.pool
  have times : d.pool.length ≤ 2 * k * d.pool.length := Nat.le_mul_of_pos_left _ (by have := h.pos; omega)
  grind [Code.overhead]

end Code.Within

end Crypto.Asm
