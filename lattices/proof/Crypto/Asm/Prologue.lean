/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Lower
import Crypto.Words.WriteAt

/-! # The prologue loads the literals -/

namespace Crypto.Asm

open Prog (Store)

variable {p : Pool}

/-- The store after a list of machine instructions, and their steps. -/
@[expose] public def execAtoms : List Prog.Atom → Store → Store × ℕ
  | [], D => (D, 0)
  | u :: l, D => let r := execAtoms l (u.act D); (r.1, u.cost D + r.2)

public theorem execAtoms_append (l l' : List Prog.Atom) (D : Store) : execAtoms (l ++ l') D =
    ((execAtoms l' (execAtoms l D).1).1, (execAtoms l D).2 + (execAtoms l' (execAtoms l D).1).2) := by
  induction l generalizing D <;> simp [execAtoms, Nat.add_assoc, *]

theorem execAtoms_consts (vs : List ℕ) (D : Store) :
    execAtoms (vs.map fun v => .const (2 * v + 1) (.ofNat _ v)) D =
      ({ D with regs := fun r => if r % 2 = 1 ∧ r / 2 ∈ vs then .ofNat _ (r / 2) else D.regs r }, vs.length) := by
  induction vs generalizing D with
  | nil => simp [execAtoms]
  | cons v vs ih =>
    simp only [List.map_cons, execAtoms, ih, Prog.Atom.act, Prog.Atom.cost, List.length_cons, Nat.add_comm 1,
      writeAt_single_ite, Prod.mk.injEq, Store.mk.injEq, and_true]
    funext r; grind

theorem execAtoms_aadds (a d k : ℕ) (D : Store) :
    execAtoms (List.replicate k (.aadd a d)) D = (D.setAddr a (D.aregs a + k * (D.regs d).toNat), k) := by
  induction k generalizing D with
  | zero => simp [execAtoms, Store.setAddr]
  | succ k ih =>
    simp [List.replicate_succ, execAtoms, ih, Prog.Atom.act, Prog.Atom.cost, writeAt_single_eq_update, Store.setAddr,
      Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem execAtoms_addrs (vs : List ℕ) (D : Store) (h : ∀ v ∈ vs, (D.regs (2 * (v % maxWord) + 1)).toNat = v % maxWord ∧
      v / maxWord * (D.regs (2 * maxWord + 1)).toNat = v / maxWord * maxWord) :
    execAtoms (vs.flatMap fun v => .aset (2 * v + 5) (2 * (v % maxWord) + 1) ::
      List.replicate (v / maxWord) (.aadd (2 * v + 5) (2 * maxWord + 1))) D =
      ({ D with aregs := fun a => if a % 2 = 1 ∧ 5 ≤ a ∧ (a - 5) / 2 ∈ vs then (a - 5) / 2 else D.aregs a },
        (vs.map fun v => 1 + v / maxWord).sum) := by
  induction vs generalizing D with
  | nil => simp [execAtoms]
  | cons v vs ih =>
    obtain ⟨⟨hr, hq⟩, h⟩ := List.forall_mem_cons.1 h
    simp only [List.flatMap_cons, List.cons_append, execAtoms, execAtoms_append, execAtoms_aadds, Prog.Atom.act,
      Prog.Atom.cost, writeAt_single_self, hr, hq, Nat.mod_add_div', List.map_cons, List.sum_cons]
    rw [ih (Store.setAddr { D with aregs := writeAt D.aregs (2 * v + 5) [v % maxWord] } (2 * v + 5) v) h]
    simp only [Store.setAddr, writeAt_single_eq_update, Prod.mk.injEq, Store.mk.injEq, and_true, true_and,
      Nat.add_assoc]
    funext a; grind

theorem Pool.mem_words {w : ℕ} (h : w ∈ p.data ∨ ∃ v ∈ p.addr, w = v % maxWord ∨ maxWord ≤ v ∧ w = maxWord) :
    w ∈ p.words := by
  simp only [mem_words_iff, NatSet.mem_toList]
  obtain h | ⟨v, hv, h⟩ := h
  · exact .inl (.inl h)
  · rcases Nat.lt_or_ge v maxWord with lt | le
    · exact .inl (.inr (h.elim (fun e => e ▸ (Nat.mod_eq_of_lt lt).symm ▸ hv) (by omega)))
    · exact .inr ⟨v, hv, le.not_gt, h.imp_right (·.2)⟩

/-- The prologue loads the pool and leaves the code's registers alone. -/
public theorem Pool.execAtoms_load (p : Pool) (D : Store) : decode (execAtoms p.load D).1 = decode D ∧
    p.Loaded (execAtoms p.load D).1 ∧ (execAtoms p.load D).2 ≤ p.length := by
  rw [load, execAtoms_append, execAtoms_consts]
  have half (v : ℕ) : (2 * v + 1) / 2 = v ∧ (2 * v + 1) % 2 = 1 := by omega
  have loaded := execAtoms_addrs p.addr.toList
    { D with regs := fun r => if r % 2 = 1 ∧ r / 2 ∈ p.words.toList then .ofNat _ (r / 2) else D.regs r } fun v hv => by
      have lt : v % maxWord < 2 ^ 64 := (Nat.mod_lt v (by decide)).trans (by decide)
      refine ⟨by simp [half, mem_words (.inr ⟨v, hv, .inl rfl⟩), Nat.mod_eq_of_lt lt], ?_⟩
      rcases Nat.lt_or_ge v maxWord with h | h
      · simp [Nat.div_eq_of_lt h]
      · simp only [half, NatSet.mem_toList, mem_words (.inr ⟨v, hv, .inr ⟨h, rfl⟩⟩), and_self, ite_true]; rfl
  rw [loaded]
  refine ⟨?_, ⟨fun v hv => ?_, fun v hv => ?_⟩, le_rfl⟩
  · simp only [decode, Store.mk.injEq, and_true]
    exact ⟨funext fun d => ite_eq_right (by omega), funext fun a => ite_eq_right (by unfold areg; grind)⟩
  · simp [half, mem_words (.inl hv)]
  · simp [hv, Nat.add_mod]

end Crypto.Asm
