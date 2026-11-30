/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Syntax
import Crypto.Util.ByRecursor
import Crypto.Words.WriteAt

/-! # Write sets: what a run may write -/

namespace Crypto.Asm

open Prog (Store)

/-- The three kinds of storage. -/
public inductive Storage : Type where
  | data | addr | mem

/-- A register or a memory cell. -/
public abbrev Cell : Type := Storage × ℕ

/-- Its content. -/
@[expose] public def Cell.get (C : Store) : Cell → ℕ
  | (.data, r) => (C.regs r).toNat
  | (.addr, r) => C.aregs r
  | (.mem, a) => (C.mem a).toNat

/-- The data registers, address registers and memory cells with these numbers. -/
@[expose] public def cells (regs aregs mem : Set ℕ) : Set Cell
  | (.data, r) => r ∈ regs
  | (.addr, r) => r ∈ aregs
  | (.mem, a) => a ∈ mem

/-- The registers from `td` and from `ta` on. -/
public abbrev temps (td ta : ℕ) : Set Cell := cells (.Ici td) (.Ici ta) ∅

section
variable {regs aregs mem : Set ℕ} {r td ta td' ta' : ℕ}

@[simp] public theorem data_mem_cells : (.data, r) ∈ cells regs aregs mem ↔ r ∈ regs := .rfl

@[simp] public theorem addr_mem_cells : (.addr, r) ∈ cells regs aregs mem ↔ r ∈ aregs := .rfl

@[simp] public theorem mem_mem_cells : (.mem, r) ∈ cells regs aregs mem ↔ r ∈ mem := .rfl

public theorem temps_mono (hd : td ≤ td') (ha : ta ≤ ta') : temps td' ta' ⊆ temps td ta :=
  fun | (.data, _), h => hd.trans h | (.addr, _), h => ha.trans h | (.mem, _), h => h

end

/-- `D` equals `C` outside the cells `S`. -/
public structure Agree (S : Set Cell) (C D : Store) : Prop where
  regs : ∀ d, (.data, d) ∉ S → D.regs d = C.regs d
  aregs : ∀ a, (.addr, a) ∉ S → D.aregs a = C.aregs a
  mem : ∀ v, (.mem, v) ∉ S → D.mem v = C.mem v

namespace Agree

variable {S S' : Set Cell} {C D E : Store}

public theorem refl (S : Set Cell) (C : Store) : Agree S C C := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

public theorem trans (h : Agree S C D) (h' : Agree S D E) : Agree S C E :=
  ⟨fun d hd => (h'.regs d hd).trans (h.regs d hd), fun a ha => (h'.aregs a ha).trans (h.aregs a ha),
    fun v hv => (h'.mem v hv).trans (h.mem v hv)⟩

public theorem mono (h : Agree S C D) (hS : S ⊆ S') : Agree S' C D :=
  ⟨fun d hd => h.regs d (mt (@hS _) hd), fun a ha => h.aregs a (mt (@hS _) ha), fun v hv => h.mem v (mt (@hS _) hv)⟩

public theorem cell (h : Agree S C D) : ∀ {x : Cell}, x ∉ S → x.get D = x.get C
  | (.data, r), hx => congrArg BitVec.toNat (h.regs r hx)
  | (.addr, r), hx => h.aregs r hx
  | (.mem, a), hx => congrArg BitVec.toNat (h.mem a hx)

public theorem eval {b : AOp} (h : Agree S C D) (hb : ∀ r, (.addr, r) ∈ S → b ≠ .reg r) :
    b.eval D.aregs = b.eval C.aregs := by
  cases b with
  | lit => rfl
  | reg r => exact h.aregs r fun hr => hb r hr rfl

public theorem setReg {d : ℕ} (h : (.data, d) ∈ S) (w : Word) : Agree S C (C.setReg d w) :=
  ⟨fun _ h' => Function.update_of_ne (by rintro rfl; exact h' h) .., fun _ _ => rfl, fun _ _ => rfl⟩

public theorem setAddr {a : ℕ} (h : (.addr, a) ∈ S) (v : ℕ) : Agree S C (C.setAddr a v) :=
  ⟨fun _ _ => rfl, fun _ h' => Function.update_of_ne (by rintro rfl; exact h' h) .., fun _ _ => rfl⟩

public theorem write {v : ℕ} {ws : List Word} (h : ∀ i < ws.length, (.mem, v + i) ∈ S) : Agree S C (C.write v ws) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun i hi => writeAt_outside _ _ _ <| by
    by_contra hc; exact hi (by simpa [show v + (i - v) = i by omega] using h (i - v) (by omega))⟩

end Agree

/-- The cells a run may write, and the space of the programs it hosts. -/
public structure WriteSet : Type where
  cells : Set Cell
  hosted : ℕ∞

namespace WriteSet

variable (M : WriteSet)

/-- The data registers that may be written. -/
public abbrev regs : Set ℕ := {r | (.data, r) ∈ M.cells}

/-- The address registers that may be written. -/
public abbrev aregs : Set ℕ := {r | (.addr, r) ∈ M.cells}

/-- The memory cells that may be written. -/
public abbrev mem : Set ℕ := {a | (.mem, a) ∈ M.cells}

/-- The `n` cells from `v` on may be written. -/
public abbrev Covers (v n : ℕ) : Prop := ∀ i < n, (.mem, v + i) ∈ M.cells

/-- `N` allows all that `M` allows. -/
public structure Le (M N : WriteSet) : Prop where
  cells : M.cells ⊆ N.cells
  hosted : M.hosted ≤ N.hosted

public instance : Preorder WriteSet where
  le := Le
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.cells.trans h'.cells, h.hosted.trans h'.hosted⟩

variable {M} {N : WriteSet}

public theorem Le.mem (h : M ≤ N) : M.mem ⊆ N.mem := fun _ => @h.cells _

public theorem Covers.mono {v n : ℕ} (h : M.Covers v n) (hM : M ≤ N) : N.Covers v n := fun i hi => hM.cells (h i hi)

/-- The temporaries from `td` and `ta` on. -/
public abbrev temps (td ta : ℕ) : WriteSet := ⟨Asm.temps td ta, 0⟩

/-- The data register `d` and the temporaries. -/
public abbrev data (d td ta : ℕ) : WriteSet := ⟨insert (.data, d) (Asm.temps td ta), 0⟩

/-- The address register `a` and the temporaries. -/
public abbrev addr (a td ta : ℕ) : WriteSet := ⟨insert (.addr, a) (Asm.temps td ta), 0⟩

public theorem addr_le {a td ta a' td' ta' : ℕ} (ha : a' = a ∨ ta ≤ a' := by simp) (hd : td ≤ td' := by simp)
    (ht : ta ≤ ta' := by simp) : addr a' td' ta' ≤ addr a td ta :=
  ⟨Set.insert_subset (ha.imp (congrArg _) id) ((temps_mono hd ht).trans (Set.subset_insert ..)), le_rfl⟩

end WriteSet

/-- Any register, the memory cells `A`, and space `h` for hosted programs. -/
public abbrev inMemory (A : Set ℕ) (h : ℕ∞) : WriteSet := ⟨cells .univ .univ A, h⟩

public theorem le_inMemory {M : WriteSet} {A : Set ℕ} {h : ℕ∞} (mem : M.mem ⊆ A) (hosted : M.hosted ≤ h) :
    M ≤ inMemory A h :=
  ⟨fun | (.data, _), _ | (.addr, _), _ => trivial | (.mem, _), h => mem h, hosted⟩

@[reducible] public instance : OrderTop WriteSet where
  top := inMemory .univ ⊤
  le_top _ := le_inMemory le_top le_top

/-- Inclusions between sets of cells, or write sets, made of intervals. -/
scoped macro "write_set" : tactic =>
  `(tactic| (try refine ⟨?_, le_rfl⟩) <;> rintro ⟨_ | _ | _, _⟩ <;> simp <;> omega)

by_recursor
/-- The instruction writes inside `M`; a loaded address is at most one already held, unless no space is claimed. -/
@[expose, simp] public def Atom.WritesInside (M : WriteSet) : Atom → Store → Prop
  | .mov d _, _ | .op _ d _ _, _ | .aget d _, _ | .ld d _, _ => d ∈ M.regs
  | .aset a _, _ | .aadd a _, _ | .asub a _, _ | .acopy a _, _ => a ∈ M.aregs
  | .st b _, C => b.eval C.aregs ∈ M.mem
  | .ald a p l, C => a ∈ M.aregs ∧
      ((∃ j, wordsNum (readWords C.mem (p.eval C.aregs) (l.eval C.aregs)) ≤ C.aregs j) ∨ M.hosted = ⊤)

public theorem Atom.WritesInside.mono {M N : WriteSet} {u : Atom} {C : Store} (h : u.WritesInside M C) (hM : M ≤ N) :
    u.WritesInside N C := by
  cases u
  case ald => exact ⟨hM.cells h.1, h.2.imp_right fun e => top_le_iff.1 (e.ge.trans hM.hosted)⟩
  all_goals exact hM.cells h

public theorem Atom.WritesInside.agree {M : WriteSet} {u : Atom} {C : Store} (h : u.WritesInside M C) :
    Agree M.cells C (u.act C) := by
  cases u <;> first
    | exact .setReg h _
    | exact .setAddr h _
    | exact .setAddr h.1 _
    | exact .write (by simpa using h)

end Crypto.Asm
