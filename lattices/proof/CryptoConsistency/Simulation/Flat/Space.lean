/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Flat.Machine
import Crypto.Machine.Footprint
import Crypto.Machine.State
import Crypto.Words.Memory
import Crypto.Words.Weight

/-! # The machine's space on the flat machine

If the run takes space `S`, then each store, live or not, takes at most `S` words, the bank and the windows have at most
`S` qubits, and address registers and the numbers copied from them have at most `64 * S` bits (`State.WithinSpace`). A
step keeps this if the stores and the window that it leaves are small enough (`State.WithinSpace.run`). -/

namespace Crypto.Complexity.Flat

open Prog Function

variable {A B S n : ℕ} {s : State} {ι : Instruction} {m : Bool}

/-- A property of all values survives the change of one value to one that has it. -/
theorem forall_update {ι α : Type} [DecidableEq ι] {p : α → Prop} {f : ι → α} (h : ∀ i, p (f i)) (j : ι) {a : α}
    (ha : p a) (i : ι) : p (update f j a i) :=
  (forall_update_iff f fun _ => p).2 ⟨ha, fun i _ => h i⟩ i

/-! ## Registers in use -/

/-- A bound on the register that an instruction writes. -/
@[expose] public def Instruction.registerBound : Instruction → ℕ
  | atom _ (.const d _) | atom _ (.op _ d ..) | atom _ (.aget d _) | atom _ (.ld d _) | measure _ d _ => d + 1
  | atom _ (.aset a _) | atom _ (.aadd a _) | atom _ (.asub a _) | atom _ (.acopy a _) | atom _ (.ald a ..) => a + 1
  | enter .. => 2
  | _ => 0

/-- Registers from `B` on are zero. -/
public structure RegistersBelow (B : ℕ) (C : Store) : Prop where
  areg : ∀ j, B ≤ j → C.aregs j = 0
  dreg : ∀ d, B ≤ d → C.regs d = 0

/-- Registers from `B` on are unused, in stores and links. -/
public structure State.UsesBelow (B : ℕ) (s : State) : Prop where
  regs : ∀ u, RegistersBelow B (s.store u)
  saved : ∀ ν j, B ≤ j → (s.link ν).regs j = 0

/-- An instruction writes to the registers that it names. -/
theorem State.UsesBelow.act (h : s.UsesBelow B) (hι : ι.registerBound ≤ B) : (ι.act s m).UsesBelow B := by
  have store {u C} := forall_update h.regs u (a := C)
  have set {α : Type} {z : α} {f : ℕ → α} (hf : ∀ j, B ≤ j → f j = z) {a} (ha : a + 1 ≤ B) v :
      ∀ j, B ≤ j → writeAt f a [v] j = z := fun j hj => (writeAt_single_ne _ (by omega) _).trans (hf j hj)
  cases ι
  case atom u a =>
    refine { h with regs := store ?_ }
    cases a
    case const | op | aget | ld => exact { h.regs u with dreg := set (h.regs u).dreg hι _ }
    case st => exact { h.regs u with }
    all_goals exact { h.regs u with areg := set (h.regs u).areg hι _ }
  case measure u _ _ => exact { h with regs := store { h.regs u with dreg := set (h.regs u).dreg hι _ } }
  case call u _ _ _ _ _ | ret u _ => exact { h with regs := store { h.regs u with } }
  case qcall => simp only [Instruction.act]; split <;> exact { h with }
  case enter u ν _ _ _ =>
    exact ⟨store ⟨set (fun _ _ => rfl) hι _, fun _ _ => rfl⟩,
      forall_update (p := fun L : Link => ∀ j, B ≤ j → L.regs j = 0) h.saved ν (h.regs u).areg⟩
  all_goals exact h

/-! ## What links and frames record -/

/-- A window has at most `S` qubits, at positions below `S`. -/
public structure Window.Le (S : ℕ) (x : Window) : Prop where
  w : x.w ≤ S
  pos : ∀ i < x.w, x.pos i < S

/-- The numbers are sums of a few numbers up to `A`, and the window is within `S`. -/
public structure Link.Le (A S : ℕ) (L : Link) : Prop where
  buf : L.buf ≤ 3 * A
  regs : ∀ j, L.regs j ≤ A
  host : L.host.Le S

@[inherit_doc Link.Le]
public structure CallRecord.Le (A S : ℕ) (f : CallRecord) : Prop where
  dst : f.dst ≤ 2 * A
  bits : words f.bits ≤ A
  qubits : f.qubits ≤ S
  caller : f.caller.Le S

/-- So it is with all links and frames. -/
public structure State.RecordsLe (A S : ℕ) (s : State) : Prop where
  link : ∀ ν, (s.link ν).Le A S
  frame : ∀ d, (s.frame d).Le A S

/-- An instruction copies these numbers from address registers, and the windows from the running one. -/
theorem State.RecordsLe.act (h : s.RecordsLe A S) (areg : ∀ u j, (s.store u).aregs j ≤ A) (win : s.win.Le S)
    (next : (ι.act s m).win.Le S) : (ι.act s m).RecordsLe A S := by
  cases ι
  case call g _ ν d i o r =>
    have := areg g r; have := (words_le _).trans ((h.link ν).regs i)
    exact ⟨h.link,
      forall_update h.frame d ⟨by dsimp only; omega, (words_le _).trans ((h.link ν).regs o), S.zero_le, win⟩⟩
  case qcall d _ _ _ =>
    simp only [Instruction.act]
    split
    exacts [⟨h.link, forall_update h.frame d ⟨Nat.zero_le _, (words_le _).trans A.zero_le, S.zero_le, win⟩⟩, h]
  case enter u ν d fr r =>
    have := areg u r; have := areg u fr.ℓ; have := areg u fr.n
    exact ⟨forall_update h.link ν ⟨by dsimp only; omega, areg u, win⟩,
      forall_update h.frame d ⟨by dsimp only; omega, (words_mul _).trans_le this, next.w, win⟩⟩
  all_goals exact { h with }

/-! ## Cells in use -/

/-- Cells from address `A` on are zero, and the input ends before `n`. -/
public structure ZeroFrom (A n : ℕ) (C : Store) : Prop where
  mem : ∀ a, A ≤ a → C.mem a = 0
  input : ∀ a, n ≤ a → C.input a = 0

theorem ZeroFrom.write {d : ℕ} {C : Store} {ws : List Word} (h : ZeroFrom A n C) (hd : d + ws.length ≤ A) :
    ZeroFrom A n (C.write d ws) :=
  ⟨fun a ha => (writeAt_outside _ _ _ (.inr (hd.trans ha))).trans (h.mem a ha), h.input⟩

/-- On `n` words of input: stores take at most `S` words, there are at most `S` qubits, recorded numbers have about
`64 * S` bits, and so have the addresses of the cells in use. -/
public structure State.WithinSpace (n B S : ℕ) (s : State) : Prop
    extends s.UsesBelow B, s.RecordsLe (2 ^ (64 * S) - 1) S where
  fp : ∀ u, (s.store u).fp ≤ S
  zero : ∀ u, ZeroFrom (4 * 2 ^ (64 * S) + n) n (s.store u)
  width : s.width ≤ S
  win : s.win.Le S

namespace State.WithinSpace

/-- Address registers have at most `64 * S` bits: each weighs no more than its store. -/
public theorem aregs (h : s.WithinSpace n B S) (u j : ℕ) : (s.store u).aregs j ≤ 2 ^ (64 * S) - 1 := by
  refine (eq_or_ne ((s.store u).aregs j) 0).elim (·.trans_le (Nat.zero_le _)) fun pos => ?_
  have one := single_le_finsum (f := fun j => if (s.store u).aregs j ≠ 0 then wt ((s.store u).aregs j) else 0) j
    ((Set.finite_lt_nat B).subset fun i hi => lt_of_not_ge (a := i) fun le => hi (by simp [(h.regs u).areg i le]))
    fun _ => Nat.zero_le _
  rw [ite_eq_left pos] at one
  exact Nat.le_sub_one_of_lt (wt_le_iff.1 ((one.trans (Nat.le_add_left ..)).trans (h.fp u))).2

/-- The start: store 0 is the machine's start store, the others hold nothing. -/
public theorem start {ps : List ℕ} {x : List Word} {o} (len : x.length ≤ n) (few : ps.length < B)
    (h : (Store.start ps x).fp ≤ S) : (State.start ps x o).WithinSpace n B S := by
  have store {p : Store → Prop} (main : p (.start ps x)) (empty : p {}) u : p ((State.start ps x o).store u) := by
    simp only [State.start]; split <;> assumption
  have past a (ha : n ≤ a) : writeAt (fun _ => (0 : Word)) 0 x a = 0 := writeAt_outside _ _ _ (by omega)
  exact
    { regs := store ⟨fun j hj => writeAt_outside (fun _ => 0) 1 ps (by omega), fun _ _ => rfl⟩
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      saved _ _ _ := rfl
      link _ := ⟨Nat.zero_le _, fun _ => Nat.zero_le _, S.zero_le, nofun⟩
      frame _ := ⟨Nat.zero_le _, (words_le _).trans (Nat.zero_le _), S.zero_le, S.zero_le, nofun⟩
      fp := store (p := (·.fp ≤ S)) h ((fp_empty _).trans_le S.zero_le)
      zero := store ⟨fun a ha => past a (le_of_add_le_right ha), past⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      width := S.zero_le
      win := ⟨S.zero_le, nofun⟩ }

/-- An instruction writes below a sum of at most four such numbers. -/
theorem zero_act (h : s.WithinSpace n B S) : ∀ u, ZeroFrom (4 * 2 ^ (64 * S) + n) n ((ι.act s m).store u) := by
  have := Nat.two_pow_pos (64 * S)
  have store {u C} := forall_update h.zero u (a := C)
  cases ι
  case atom u a =>
    cases a
    case st a _ => exact store ((h.zero u).write (by have := h.aregs u a; simp; omega))
    all_goals exact store { h.zero u with }
  case measure u _ _ => exact store { h.zero u with }
  case qcall => simp only [Instruction.act]; split <;> exact h.zero
  case enter u _ _ fr _ =>
    exact store ⟨fun a ha => (Store.guest_mem ..).trans (ite_eq_right (by have := h.aregs u fr.ℓ; omega)),
      fun _ _ => rfl⟩
  case call u ν _ i _ _ =>
    have := (h.link ν).buf; have := (words_le _).trans ((h.link ν).regs i)
    exact store ((h.zero u).write (by rw [length_toWords]; omega))
  case ret g d =>
    have := (h.frame d).dst; have := (h.frame d).bits
    exact store ((h.zero g).write (by rw [length_toWords]; omega))
  all_goals exact h.zero

/-- A step to stores, a bank and a window that are small enough. -/
public theorem run (h : s.WithinSpace n B S) (hι : ι.registerBound ≤ B) (fp : ∀ u, ((ι.run s).store u).fp ≤ S)
    (width : (ι.run s).width ≤ S) (win : (ι.run s).win.Le S) : (ι.run s).WithinSpace n B S :=
  { h.toUsesBelow.act hι, h.toRecordsLe.act h.aregs h.win win with fp, zero := h.zero_act, width, win }

/-- The nonzero cells: few have changed, the others hold the input. -/
public theorem cells (h : s.WithinSpace n B S) (u : ℕ) : ∃ keys : Finset ℕ, keys.card ≤ S + n ∧
    ∀ a, (s.store u).mem a ≠ 0 → a ∈ keys ∧ a < 4 * 2 ^ (64 * S) + n := by
  let changed := {a | (s.store u).mem a ≠ (s.store u).input a}
  have fin : changed.Finite := (Set.finite_lt_nat _).subset fun a ha => lt_of_not_ge fun le =>
    ha (((h.zero u).mem a le).trans ((h.zero u).input a (le_of_add_le_right le)).symm)
  have few : fin.toFinset.card ≤ S := Set.ncard_eq_toFinset_card _ fin ▸
    le_trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) (h.fp u)
  refine ⟨fin.toFinset ∪ .range n, (Finset.card_union_le ..).trans (by simpa), fun a ha =>
    ⟨?_, lt_of_not_ge fun le => ha ((h.zero u).mem a le)⟩⟩
  by_cases hc : a ∈ changed
  · simp [hc]
  · simp [show a < n from lt_of_not_ge fun le => ha ((not_not.1 hc).trans ((h.zero u).input a le))]

end State.WithinSpace

end Crypto.Complexity.Flat
