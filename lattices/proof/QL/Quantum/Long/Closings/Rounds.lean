/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Guest
public import QL.Host.Rounds.Marked
public import QL.Quantum.Long.Device.Slots
import Crypto.Words.Memory

/-! # A first guest run, then a loop of guest runs

The state is passed on from one run to the next, and blocks are appended to the output. -/

public section

namespace QL.Long.Rounds

open Crypto Machine Crypto.Asm Asm.Code Asm.Code.Reaches Slots
open Prog (Store awt)

/-! ## The code -/

/-- What the registers from 10 on hold at the start: the levels of the two guests; the length of the input, of the
state and of the result of a round; the addresses of this result, its flag and its end; the number of rounds; the
address of the output. -/
@[expose] def layout (Λ₁ Λ₂ L u w n : ℕ) : List ℕ :=
  [Λ₁, Λ₂, L, u, u + w + 1, L + u, L + u + u, L + u + (u + w + 1), n, L + u + (u + w + 1) + 1]

/-- A round is counted and the new state is copied back. -/
@[expose] def restore : Asm.Code Empty Empty :=
  atom (.asub 18 (.lit 1)) ;; atom (.acopy 35 (.reg 15)) ;; atom (.acopy 36 (.reg 12)) ;; moveWords skip 0 35 36 16

/-- The block is copied to the output. -/
@[expose] def append : Asm.Code Empty Empty :=
  atom (.acopy 35 (.reg 16)) ;; atom (.aadd 35 (.lit 1)) ;; moveWords skip 0 35 19 17 ;; atom (.mov 1 (.lit 0))

/-- After a round: the state is copied back and the block, if the flag is set, to the output. -/
@[expose] def tidyUp : Asm.Code Empty Empty :=
  restore ;; atom (.ld 1 (.reg 16)) ;; atom (.op .and 1 (.reg 1) (.lit 1)) ;; whileNot (.zero 1) append

/-- The rounds. -/
@[expose] def roundsCode (A : Prog (Adjoin Empty) Empty) : Asm.Code (Adjoin Empty) Empty :=
  whileNot (.eq (.reg 18) (.lit 0)) (callMarked A (.reg 12) 13 14 11 17 ;; tidyUp.lift)

/-- After the numbers have been read: the run `A₁`, then the rounds `A₂`. -/
@[expose] def later (A₁ A₂ : Prog (Adjoin Empty) Empty) : Asm.Code (Adjoin Empty) Empty :=
  atom (.acopy 0 (.reg 19)) ;; callMarked A₁ (.lit 0) 12 13 10 15 ;; roundsCode A₂

theorem avoids_later {A₁ A₂ q names} (h₁ : q → A₁.Classical) (h₂ : q → A₂.Classical) : (later A₁ A₂).Avoids q names :=
  ⟨trivial, avoids_markedSite h₁, avoids_markedSite h₂, avoids_lift.2 (avoids_of_hostFree rfl)⟩

open Crypto.Lang in
theorem overhead_later (A₁ A₂ : Prog (Adjoin Empty) Empty) :
    (later A₁ A₂).overhead ≤ A₁.length + A₂.length + 5000 := by
  have guests : (later A₁ A₂).overhead = (later .nil .nil).overhead + A₁.length + A₂.length := by
    simp only [later, roundsCode, overhead, length, pool, Prog.length]
    generalize (tidyUp.lift : Asm.Code (Adjoin Empty) Empty).length = a
    generalize (tidyUp.lift : Asm.Code (Adjoin Empty) Empty).pool = b
    omega
  have host : (later .nil .nil).overhead ≤ 5000 := of_decide_eq_true (by kernel_rfl)
  generalize (later .nil .nil).overhead = a at guests host
  omega

/-! ## The registers -/

variable {C D : Store} {T L u w Λ O n : ℕ} {s out : List Word}

/-- The state of `u` words lies at `L`, the result of a round behind it, the output at `O`. -/
private structure Places (L u w Λ O : ℕ) (D : Store) : Prop where
  level : D.aregs 11 = Λ
  base : D.aregs 12 = L
  state : D.aregs 13 = u
  result : D.aregs 14 = u + w + 1
  next : D.aregs 15 = L + u
  flag : D.aregs 16 = L + u + u
  stop : D.aregs 17 = L + u + (u + w + 1)
  origin : D.aregs 0 = O

private theorem Places.keep (h : Places L u w Λ O C) (same : ∀ r < 18, D.aregs r = C.aregs r) : Places L u w Λ O D := by
  constructor <;> rw [same _ (by decide)]
  exacts [h.level, h.base, h.state, h.result, h.next, h.flag, h.stop, h.origin]

/-! ## After a round -/

/-- The output after a round with the result `y`. -/
@[expose] def more (u w : ℕ) (out : List Word) (y : ℕ → Word) : List Word :=
  if (y u).getLsbD 0 then out ++ readWords y (u + 1) w else out

private theorem length_more_le (y : ℕ → Word) : (more u w out y).length ≤ out.length + w := by
  unfold more
  split <;> simp [readWords]

/-- `n` rounds remain, the state is `s`, and `out` has been written. -/
private structure Inv (L u w Λ O n : ℕ) (s out : List Word) (D : Store) : Prop extends Places L u w Λ O D where
  left : D.aregs 18 = n
  cursor : D.aregs 19 = O + out.length
  holds : readWords D.mem L u = s
  written : ∀ v, D.mem (O + v) = out.getD v 0

private theorem reaches_restore {y : ℕ → Word} (h : Inv L u w Λ O (n + 1) s out C)
    (result : ∀ i < u + w + 1, C.mem (L + u + i) = y i) (hO : L + u + (u + w + 1) ≤ O) (hT : O ≤ T) :
    Reaches ⊤ restore C fun D m => (Inv L u w Λ O n (readWords y 0 u) out D ∧
      ∀ i < u + w + 1, D.mem (L + u + i) = y i) ∧ m ≤ (u + 1) * (6 * (1 + awt T)) + 3 * (1 + awt T) := by
  refine atom_seq trivial (atom_seq trivial (atom_seq trivial ?_))
  refine (reaches_copyWords (s := L + u) (d := L) (n := u) (by simp [h.next]) (by simp [h.base]) (by simp [h.flag])
    (by omega)).use le_top fun D m ⟨_, mem, steps⟩ off => ?_
  have same (r) (hr : r ≠ 18 ∧ r < 35) : D.aregs r = C.aregs r :=
    (off.aregs r (by simp; omega)).trans (by simp [hr.1, show r ≠ 35 ∧ r ≠ 36 by omega])
  have state : readWords C.mem (L + u) u = readWords y 0 u := List.map_congr_left fun i hi => by
    rw [result i (by have := List.mem_range.1 hi; omega), Nat.zero_add]
  replace mem : D.mem = writeAt C.mem L (readWords y 0 u) := state ▸ mem
  have above (v) (hv : L + u ≤ v) : D.mem v = C.mem v := mem ▸ writeAt_outside _ _ _ (.inr (by simpa))
  refine ⟨⟨⟨h.toPlaces.keep fun r hr => same r (by omega), ?_, (same 19 (by decide)).trans h.cursor,
    by simpa [mem] using readWords_writeAt C.mem L (readWords y 0 u),
    fun v => (above _ (by omega)).trans (h.written v)⟩, fun i hi => (above _ (by omega)).trans (result i hi)⟩, ?_⟩
  · exact (off.aregs 18 (by simp)).trans (by simp [h.left])
  · have small : awt (L + u) ≤ awt T ∧ awt L ≤ awt T := ⟨Prog.awt_mono (by omega), Prog.awt_mono (by omega)⟩
    simp [h.next, h.base, Nat.add_mul, Nat.mul_add]; omega

private theorem reaches_append {y : ℕ → Word} (h : Inv L u w Λ O n s out C)
    (result : ∀ i < u + w + 1, C.mem (L + u + i) = y i) (hO : L + u + (u + w + 1) ≤ O) (hT : O + out.length + w ≤ T) :
    Reaches ⊤ append C fun D m => (D.regs 1 = 0 ∧ Inv L u w Λ O n s (out ++ readWords y (u + 1) w) D) ∧
      m ≤ (w + 1) * (6 * (1 + awt T)) + 3 * (1 + awt T) := by
  refine atom_seq trivial (atom_seq trivial (seq ?_))
  refine (reaches_copyWords (s := L + u + u + 1) (d := O + out.length) (n := w) (by simp [h.flag])
    (by simp [h.cursor]) (by simp [h.stop]; omega) (by omega)).use le_top
    fun D m ⟨cursor, mem, steps⟩ off => .atom trivial ?_
  have same (r) (hr : r < 19) : D.aregs r = C.aregs r :=
    (off.aregs r (by simp; omega)).trans (by simp [show r ≠ 35 by omega])
  have block : readWords C.mem (L + u + u + 1) w = readWords y (u + 1) w := List.map_congr_left fun i hi => by
    rw [← result _ (by have := List.mem_range.1 hi; omega), Nat.add_assoc (L + u), Nat.add_assoc (L + u)]
  replace mem : D.mem = writeAt C.mem (O + out.length) (readWords y (u + 1) w) := block ▸ mem
  refine ⟨⟨by simp, h.toPlaces.keep fun r hr => same r (by omega), (same 18 (by decide)).trans h.left,
    by simp [cursor, Nat.add_assoc],
    .trans (List.map_congr_left fun i hi => ?_) h.holds, fun v => ?_⟩, ?_⟩
  · have lt : i < u := List.mem_range.1 hi
    exact mem ▸ writeAt_outside _ _ _ (.inl (by omega))
  · have before := h.written v
    refine (congrFun mem _).trans ?_
    grind [writeAt]
  · have small : awt (L + u + u) ≤ awt T := Prog.awt_mono (by omega)
    simp [h.flag, Nat.add_mul, Nat.mul_add]; omega

private theorem reaches_tidyUp {y : ℕ → Word} (h : Inv L u w Λ O (n + 1) s out C)
    (result : ∀ i < u + w + 1, C.mem (L + u + i) = y i) (hO : L + u + (u + w + 1) ≤ O) (hT : O + out.length + w ≤ T) :
    Reaches ⊤ tidyUp C fun D m => Inv L u w Λ O n (readWords y 0 u) (more u w out y) D ∧
      m ≤ (u + w + 4) * (6 * (1 + awt T)) := by
  refine seq ((reaches_restore (T := T) h result hO (by omega)).mono fun D m ⟨⟨inv, kept⟩, steps⟩ =>
    atom_seq trivial (atom_seq trivial ?_))
  obtain ⟨E, hE⟩ : ∃ E, E = (Atom.op .and 1 (.reg 1) (.lit 1)).act ((Atom.ld 1 (.reg 16)).act D) := ⟨_, rfl⟩
  have flag : E.regs 1 = y u &&& 1 := by simp [hE, Op.eval, inv.flag, kept u (by omega)]
  have tested : Inv L u w Λ O n (readWords y 0 u) out E :=
    hE ▸ ⟨inv.toPlaces.keep fun _ _ => rfl, inv.left, inv.cursor, inv.holds, inv.written⟩
  have set : E.regs 1 ≠ 0 ↔ (y u).getLsbD 0 := flag ▸ and_one_ne_zero_iff _
  rw [← hE, more]
  split
  · obtain ⟨F, k, run, ⟨zero, appended⟩, steps'⟩ := reaches_append (y := y) tested (hE ▸ kept) hO hT
    refine ⟨_, _, .round (set.2 ‹_›) run (.exit zero), appended, ?_⟩
    simp [Nat.add_mul] at steps steps' ⊢; omega
  · refine ⟨_, _, .exit (not_not.1 (mt set.1 ‹_›)), tested, ?_⟩
    simp [Nat.add_mul] at steps ⊢; omega

/-! ## The loop -/

/-- The words of a result; zero after them. -/
@[expose] def ext {R : ℕ} (x : Fin R → Word) (i : ℕ) : Word := if h : i < R then x ⟨i, h⟩ else 0

/-- The computation of `n` rounds. -/
@[expose] noncomputable def roundsM {R : ℕ} (u w : ℕ) (t : List Word → Comp Θ₁ (Fin R → Word)) :
    ℕ → List Word → List Word → Comp Θ₁ (List Word)
  | 0, _, out => .done out
  | n + 1, s, out => (t s).bind fun x => roundsM u w t n (readWords (ext x) 0 u) (more u w out (ext x))

theorem qubitsWithin_roundsM {R q : ℕ} {t : List Word → Comp Θ₁ (Fin R → Word)} (hs : ∀ s, (t s).Scoped 0)
    (fits : ∀ s, (t s).QubitsWithin q 0) (n s out) : (roundsM u w t n s out).QubitsWithin q 0 := by
  induction n generalizing s out with
  | zero => exact Nat.cast_le.2 q.zero_le
  | succ n ih => exact (hs s).qubitsWithin_bind (fits s) fun _ => ih ..

/-- The guest's result stands in the host's memory. -/
private theorem mem_write_result {G : Store} {v m R i : ℕ} (hi : i < m) (hR : m ≤ R) :
    (C.write v (readWords G.mem (G.aregs 0) m)).mem (v + i) = ext (G.words R) i := by
  simp [writeAt, readWords, hi, ext, hi.trans_le hR, Store.words]

private theorem mem_write_above {G : Store} {v m x : ℕ} (hx : v + m ≤ x) :
    (C.write v (readWords G.mem (G.aregs 0) m)).mem x = C.mem x :=
  writeAt_outside _ _ _ (.inr (by simpa [readWords]))

/-- A cell between the result and the output may change. -/
private theorem Inv.keep (h : Inv L u w Λ O n s out C) {q : ℕ} (same : Agree (cells ∅ ∅ {q}) C D)
    (hq : L + u ≤ q ∧ q < O) : Inv L u w Λ O n s out D :=
  ⟨h.toPlaces.keep fun r _ => same.aregs r id, (same.aregs _ id).trans h.left, (same.aregs _ id).trans h.cursor,
    .trans (List.map_congr_left fun i hi => same.mem _ (by have := List.mem_range.1 hi; simp; omega)) h.holds,
    fun v => (same.mem _ (by simp; omega)).trans (h.written v)⟩

private theorem runs_rounds {A : Prog (Adjoin Empty) Empty} {R N : ℕ} {t : List Word → Comp Θ₁ (Fin R → Word)}
    (hA : ∀ s, A.Runs Θ₁ 0 0 (.start [Λ] s) (t s) fun x D κ => x = D.words R ∧ κ.steps ≤ N) (hR : u + w + 1 ≤ R)
    (hO : L + u + (u + w + 1) < O) (h : Inv L u w Λ O n s out C) (hT : O + out.length + n * w ≤ T) :
    (roundsCode A).Runs Θ₁ 0 ⊤ 0 C (roundsM u w t n s out) fun x D m =>
      (∀ v, D.mem (D.aregs 0 + v) = x.getD v 0) ∧
        m ≤ n * (3 * N + 2 * Λ + (u + w + 4) * (10 * (1 + awt T))) + 1 := by
  induction n generalizing s out C with
  | zero => exact .loop_exit h.left ⟨h.origin ▸ h.written, by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hT
    have call := runs_marked (X := O) (b := .reg 12) h.base h.state h.result h.level h.stop (hA _) hO.le
    rw [h.holds] at call
    refine .whileNot_body (by simp [h.left]) (.seq_done (call.mono ?_))
    rintro x _ m ⟨⟨G, E, rfl, same, rfl⟩, callSteps⟩
    replace h := h.keep same (by omega)
    have returned : Inv L u w Λ O (n + 1) s out (E.write (L + u) (readWords G.mem (G.aregs 0) (u + w + 1))) := by
      refine ⟨h.toPlaces.keep fun _ _ => rfl, h.left, h.cursor, .trans (List.map_congr_left fun i hi => ?_)
        h.holds, fun v => (mem_write_above (by omega)).trans (h.written v)⟩
      exact writeAt_outside _ _ _ (.inl (Nat.add_lt_add_left (List.mem_range.1 hi) L))
    obtain ⟨D, k, tidy, inv, tidySteps⟩ :=
      reaches_tidyUp (T := T) (y := ext (G.words R)) returned (fun i hi => mem_write_result hi hR) hO.le (by omega)
    have room := length_more_le (u := u) (w := w) (out := out) (ext (G.words R))
    refine tidy.runs le_top ((ih inv (by omega)).mono fun _ _ _ ⟨written, rest⟩ => ⟨written, ?_⟩)
    have address : awt O ≤ awt T := Prog.awt_mono (by omega)
    rw [Nat.succ_mul n]
    generalize n * (3 * N + 2 * Λ + (u + w + 4) * (10 * (1 + awt T))) = earlier at *
    simp only [Test.size, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm _ 10, Nat.mul_left_comm _ 6] at *
    omega

/-- The input has at most `L` words; `T` bounds the levels, the addresses and the words that are moved. -/
theorem runs_later {input : List Word} {Λ₁ Λ₂ N₁ N₂ R₁ R₂ : ℕ} {A₁ A₂} {t₁ : Comp Θ₁ (Fin R₁ → Word)}
    {t₂ : List Word → Comp Θ₁ (Fin R₂ → Word)} (len : input.length ≤ L)
    (regs : ∀ f < 16, C.aregs (10 + f) = (layout Λ₁ Λ₂ L u w n).getD f 0) (mem : C.mem = Prog.memOf input)
    (hA₁ : A₁.Runs Θ₁ 0 0 (.start [Λ₁] ((List.range L).map (input.getD · 0))) t₁ fun x D κ =>
      x = D.words R₁ ∧ κ.steps ≤ N₁)
    (hA₂ : ∀ s, A₂.Runs Θ₁ 0 0 (.start [Λ₂] s) (t₂ s) fun x D κ => x = D.words R₂ ∧ κ.steps ≤ N₂)
    (hR₁ : u ≤ R₁) (hR₂ : u + w + 1 ≤ R₂) (hO : O = L + u + (u + w + 1) + 1) (hT : Λ₁ + (n + 1) * (Λ₂ + 2 * O) ≤ T) :
    (later A₁ A₂).Runs Θ₁ 0 ⊤ 0 C (t₁.bind fun x => roundsM u w t₂ n (readWords (ext x) 0 u) [])
      fun y D m => (∀ v, D.mem (D.aregs 0 + v) = y.getD v 0) ∧
        m ≤ 3 * (N₁ + n * N₂) + 100 * ((T + 1) * (1 + awt T)) := by
  have cursor : C.aregs 19 = O := hO ▸ regs 9 (by decide)
  have point : Exec ⊤ (atom (.acopy 0 (.reg 19))) C _ _ := .atom trivial
  generalize hE : (Atom.acopy 0 (.reg 19)).act C = E at point
  have same (f) (hf : f < 16 := by decide) : E.aregs (10 + f) = (layout Λ₁ Λ₂ L u w n).getD f 0 :=
    hE ▸ (Function.update_of_ne (by omega) ..).trans (regs f hf)
  have places : Places L u w Λ₂ O E := ⟨same 1, same 2, same 3, same 4, same 5, same 6, same 7, by simp [← hE, cursor]⟩
  have memE : E.mem = Prog.memOf input := hE ▸ mem
  have call := runs_marked (b := .lit 0) (v := 0) (N := N₁) (lv := Λ₁) rfl places.base places.state (same 0)
    (places.next.trans (by omega)) (R := fun x D => x = D.words R₁) (X := O)
    (by simpa only [readWords, memE, Prog.memOf, Nat.zero_add] using hA₁) (by omega)
  refine .seq_pure (point.runs le_top (Asm.Code.Runs.seq (call.mono ?_)))
  rintro _ _ m ⟨⟨G, F, rfl, off, rfl⟩, steps⟩
  have start : Inv L u w Λ₂ O n (readWords (ext (G.words R₁)) 0 u) []
      (F.write (0 + L) (readWords G.mem (G.aregs 0) u)) := by
    refine ⟨places.keep fun r _ => off.aregs r id, (off.aregs 18 id).trans (same 8),
      (off.aregs 19 id).trans ((same 9).trans hO.symm), List.map_congr_left fun i hi => ?_,
      fun v => (mem_write_above (by omega)).trans ((off.mem _ (by simp; omega)).trans ?_)⟩
    · simpa using mem_write_result (C := F) (v := 0 + L) (List.mem_range.1 hi) hR₁
    · exact (congrFun memE _).trans (List.getD_eq_default _ _ (by omega))
  have moved : n * (u + w + 4) ≤ n * (2 * O) := Nat.mul_le_mul_left _ (by omega)
  simp only [Nat.add_mul n, Nat.mul_add n] at hT moved
  have origin : awt O ≤ awt T := Prog.awt_mono (by omega)
  refine (runs_rounds (T := T) hA₂ hR₂ (by omega) start (by simp; omega)).mono fun _ _ _ ⟨written, steps'⟩ =>
    ⟨written, ?_⟩
  have copies : n * ((u + w + 4) * (10 * (1 + awt T))) ≤ T * (10 * (1 + awt T)) :=
    (mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (by simp only [Nat.mul_add n]; omega))
  rw [mul_add n, mul_add n, mul_left_comm n, mul_left_comm n 2] at steps'
  simp only [Atom.steps, Operand.eval_reg, cursor, mul_add 3, add_mul T, mul_left_comm T, mul_add T] at *
  omega

end QL.Long.Rounds
