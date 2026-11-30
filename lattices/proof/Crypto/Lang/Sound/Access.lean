/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.ArithSound
public import Crypto.Lang.Compile.Erase
public import Crypto.Lang.Sound.Models

/-! # Accesses reach their cells -/

namespace Crypto.Lang

open Asm
open Prog (Store)

export Asm.Arith (Evaluates)

/-- The block takes `C` to `D`, writing to the cells `S`, within its cost at `T`, `N`. -/
public abbrev Exec (b : Block) (S : Set Cell) (T : ℕ) (C D : Store) (N : ℕ := T) : Prop := b.Exec ⟨S, 0⟩ T C D N

public theorem _root_.Crypto.Asm.Arith.Evaluates.base {C : Store} {td ta T N : ℕ} {b : AOp}
    (hs : (Loc.mem b).Stable (temps td ta)) (c : Cheap T (b.eval C.aregs)) :
    Evaluates (.ofAOp b) td ta T N false C (b.eval C.aregs) := by
  cases b with
  | reg r => exact .areg (Nat.not_le.1 (hs r rfl)) c
  | lit => exact .lit c

variable {S : Set Cell} {C D : Store} {n td ta td' ta' T N N' t v : ℕ} {e : Arith} {a : Access}

/-- Cell `j` of what an access reaches. -/
@[expose] public def Access.site (C : Store) (j : ℕ) : Access → Spot
  | ⟨.mem b, off⟩ => .inl (.mem, b.eval C.aregs + off.eval C + j)
  | ⟨l, _⟩ => l.site C j

/-- The access reaches `n` cells that end by `hi`; its base is not among the cells `S`. -/
public structure Access.Valid (a : Access) (S : Set Cell) (td ta T N : ℕ) (C : Store) (n hi : ℕ) : Prop where
  temps : temps td ta ⊆ S
  stable : a.loc.Stable S
  off : ∀ b, a.loc = .mem b → Evaluates a.off td ta T N true C (a.off.eval C) ∧ b.eval C.aregs + a.off.eval C + n ≤ hi
  le : hi ≤ T

namespace Access.Valid

variable {hi n' : ℕ} (h : a.Valid S td ta T N C n hi)
include h

public theorem mono (hN : N ≤ N') (hn : n' ≤ n := by rfl) : a.Valid S td ta T N' C n' hi :=
  ⟨h.temps, h.stable, fun b e => ⟨(h.off b e).1.mono (hN := hN), by have := (h.off b e).2; omega⟩, h.le⟩

public theorem toPeak : a.Valid S td ta T N C n T :=
  ⟨h.temps, h.stable, fun b e => ⟨(h.off b e).1, (h.off b e).2.trans h.le⟩, le_rfl⟩

public theorem raise (hd : td ≤ td') (ha : ta ≤ ta') : a.Valid S td' ta' T N C n hi :=
  ⟨(temps_mono hd ha).trans h.temps, h.stable, fun b e => ⟨(h.off b e).1.mono hd ha, (h.off b e).2⟩, h.le⟩

public theorem congr (hD : Agree (Asm.temps td ta) C D) :
    a.Valid S td ta T N D n hi ∧ ∀ j, a.site D j = a.site C j := by
  obtain ⟨l, off⟩ := a
  have hb := (h.stable.mono h.temps).base hD
  refine ⟨⟨h.temps, h.stable, fun b e => ?_, h.le⟩, fun j => ?_⟩
  · have := (h.off b e).1.congr hD
    subst e; exact ⟨this.cast this.eval.symm, by rw [this.eval]; exact hb ▸ (h.off b rfl).2⟩
  · cases l <;> try rfl
    exact congrArg (fun x => Sum.inl (Storage.mem, x + j)) (congrArg₂ _ hb ((h.off _ rfl).1.congr hD).eval)

public theorem addr {b : AOp} (hb : a.loc = .mem b) :
    Evaluates a.addr td ta T N false C (b.eval C.aregs + a.off.eval C) := by
  have := h.off b hb
  have := h.le
  rw [Access.addr, hb, Loc.base]
  exact ((Arith.Evaluates.base (hb ▸ h.stable.mono h.temps) (.inl (by omega))).add (h.off b hb).1
    (.inl (by omega))).mono (hN := (Nat.zero_add N).le)

public theorem shift (he : ∀ b, a.loc = .mem b → Evaluates e td ta T N' true C v) (hn : v + n' ≤ n) :
    (a.shift e).Valid S td ta T (N + N') C n' hi :=
  ⟨h.temps, h.stable, fun b hb => by
    have := h.off b hb
    have := h.le
    have c := (h.off b hb).1.add (he b hb) (.inl (by omega))
    exact ⟨c.cast c.eval.symm, by rw [Access.shift, c.eval]; omega⟩, h.le⟩

public theorem load {c : Bool} (out : ∀ x ∈ Asm.temps td ta, a.site C 0 ≠ .inl x)
    (cheap : Cheap T ((a.site C 0).get C)) (hN : c → (a.site C 0).get C ≤ N := by exact nofun) :
    Evaluates a.load td ta T N c C ((a.site C 0).get C) := by
  obtain ⟨l, off⟩ := a
  cases l with
  | lit => exact .lit cheap hN
  | reg r => exact .reg (Nat.not_le.1 fun hr => out (.data, r) hr rfl) hN
  | areg r => exact .areg (Nat.not_le.1 fun hr => out (.addr, r) hr rfl) cheap hN
  | mem b => exact (h.addr rfl).ld hN

end Access.Valid

public theorem Access.site_shift {b : AOp} (hb : a.loc = .mem b) (j : ℕ) :
    (a.shift e).site C j = a.site C (e.eval C + j) := by
  obtain ⟨l, off⟩ := a
  subst hb; simp [shift, site, Nat.add_assoc]

public theorem Access.site_zero (l : Loc) (j : ℕ) : (Access.mk l (.lit 0)).site C j = l.site C j := by cases l <;> rfl

public theorem Access.load_zero (l : Loc) : (Access.mk l (.lit 0)).load = l.load := by
  rcases l with _ | _ | _ | _ | _ <;> rfl

public theorem Access.bind_snd (a : Access) (t td ta : ℕ) : (a.bind t td ta).2 = (a.bind t 0 0).2 := by
  unfold bind; split <;> rfl

/-- The new location is the old one, a static address, or address register `t`. -/
public theorem Access.bind_cases (a : Access) (t td ta : ℕ) :
    ((a.bind t td ta).1 = [] ∧ (∀ C j, (a.bind t td ta).2.site C j = a.site C j) ∧
      ((a.bind t td ta).2 = a.loc ∨ ∃ b x, a.loc = .mem b ∧ (a.bind t td ta).2 = .mem (.lit x))) ∨
    ∃ b, a.loc = .mem b ∧ a.bind t td ta = (a.addr.toA t td ta, .mem (.reg t)) := by
  unfold bind; split
  · exact .inl ⟨rfl, fun _ _ => rfl, .inl rfl⟩
  · exact .inl ⟨rfl, fun _ _ => rfl, .inr ⟨_, _, rfl, rfl⟩⟩
  · exact .inr ⟨_, rfl, rfl⟩
  · rename_i l _ _ _ hl
    exact .inl ⟨rfl, fun _ _ => by cases l <;> first | rfl | exact (hl _ rfl).elim, .inl rfl⟩

/-- Storing a number in the cell `x` that the access reaches. -/
public theorem Access.Valid.store {hi : ℕ} {x : Cell} {fresh : Bool} (h : a.Valid S td ta T N C 1 hi)
    (hx : a.site C 0 = .inl x) (out : x ∉ Asm.temps td ta) (he : Evaluates e td ta T N false C v)
    (hf : fresh → ∀ t, x = (.addr, t) → e.Below td t) (hv : v < 2 ^ wordBits ∨ x.1 = .addr) :
    ∃ D, Exec (a.store fresh e td ta) (insert x (Asm.temps td ta)) T C D N ∧ x.get D = v := by
  obtain ⟨l, off⟩ := a
  cases l <;> cases hx
  · obtain ⟨D, hD, val⟩ := he.exec_toD (Nat.not_le.1 out)
    exact ⟨D, hD, (congrArg BitVec.toNat val).trans (Nat.mod_eq_of_lt (hv.resolve_right nofun))⟩
  · cases fresh
    · exact he.exec_assignA (Nat.not_le.1 out)
    · exact Arith.Evaluates.exec_toA le_rfl (Nat.not_le.1 out) ⟨he.toCheapAt, hf rfl _ rfl, he.eval⟩
  · rename_i b
    obtain ⟨D₁, x₁, val, le⟩ := he.exec_opnd
    obtain ⟨D₂, x₂, adr, -⟩ := (((h.addr rfl).congr x₁.agree).mono (Nat.le_succ _)).exec_addr
    refine ⟨_, ((x₁.enlarge (Set.subset_insert ..)).append
      (x₂.enlarge ((temps_mono (Nat.le_succ _) le_rfl).trans (Set.subset_insert ..)))).append
        (.atom (.inl (congrArg _ adr)) le_rfl), ?_⟩
    have : (e.opnd td ta).2.eval D₂.regs = .ofNat _ v := by
      rw [← val]
      cases hd : (e.opnd td ta).2 with
      | lit => rfl
      | reg d => exact x₂.agree.regs d (Nat.not_le.2 (Nat.lt_succ_of_le (le d hd)))
    simp only [Atom.act, Cell.get, adr, this]
    simp [writeAt, Nat.mod_eq_of_lt (hv.resolve_right nofun)]

end Crypto.Lang
