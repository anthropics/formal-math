/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Play.Front
public import QL.Host.Rounds.Sweep
public import QLStatement.Base.Tie.Given.Unbounded
import QL.Num.Logs.Basic
import QL.Machine.Runs.Priced
import Crypto.Asm.LogSound
import QL.Host.Device.Formats
public import QL.Host.Told.Numbers

/-! # The front and the given program are run for `u = 1, 2, …` until there is a result

A round takes time linear in the number of records. The host writes `u` in unary behind `x`. A guest is told one
number only; so two more numbers are written in unary behind the records, and the guest reads them off the end. -/

public section

namespace QL.Play

open Crypto Crypto.Asm Asm.Code Asm.Code.Reaches Machine Par Long Crypto.Comp ITree Common Tape
open Prog (Store awt awt_le_awt)

variable {C : Store} {X κ s u B : ℕ} {l : List Word}

/-! ## Numbers in unary -/

/-- A zero and as many ones as register `r` says are written from the address in register 28 on. -/
@[expose] def tally (r : ℕ) : Asm.Code Empty Empty :=
  atom (.acopy 10 (.reg r)) ;; atom (.st (.reg 28) (.lit 0)) ;; atom (.aadd 28 (.lit 1)) ;; whileNot
    (.eq (.reg 10) (.lit 0)) (atom (.st (.reg 28) (.lit 1)) ;; atom (.aadd 28 (.lit 1)) ;; atom (.asub 10 (.lit 1)))

/-- The ones below the address in register 5 are erased and counted in register `r`; the address goes to the zero below
them. -/
@[expose] def untally (r : ℕ) : Asm.Code Empty Empty :=
  atom (.aset r (.lit 0)) ;; atom (.asub 5 (.lit 1)) ;; atom (.ld 0 (.reg 5)) ;; whileNot (.zero 0)
    (atom (.st (.reg 5) (.lit 0)) ;; atom (.aadd r (.lit 1)) ;; atom (.asub 5 (.lit 1)) ;; atom (.ld 0 (.reg 5)))

/-- Told the length of its input, the guest finds `κ` and `s` at the end. -/
@[expose] def untold : Asm.Code Empty Empty := atom (.acopy 5 (.reg 1)) ;; untally 1 ;; untally 2

private theorem reaches_tally {r v n : ℕ} (hv : C.aregs 28 = v) (hn : C.aregs r = n) (hX : n ≤ X) :
    Reaches ⟨cells .univ {10, 28} .univ, 0⟩ (tally r) C fun D m =>
      D.aregs 28 = v + (n + 1) ∧ D.mem = writeAt C.mem v (0 :: .replicate n 1) ∧ m ≤ 10 * (X + 1 + awt X) := by
  refine atom_seq (by simp) (atom_seq (by simp) (atom_seq (by simp) (whileNot (fun i D m => D.aregs 28 = v + (i + 1) ∧
    D.aregs 10 = n - i ∧ D.mem = writeAt C.mem v (0 :: .replicate i 1) ∧ m ≤ 8 * i) n
    ⟨by simp [hv], by simp [hn], by simp [hv], by simp⟩ ?_ ?_)))
  · rintro i hi D m ⟨pointer, left, mem, steps⟩
    refine ⟨by simp [left]; omega, atom_seq (by simp) (atom_seq (by simp) (.atom (by simp)
      ⟨by simp [pointer, Nat.add_assoc], by simp [left, Nat.sub_sub], ?_, by simp [Test.size]; omega⟩))⟩
    rw [List.replicate_succ', ← List.cons_append, ← writeAt_append]
    simp [pointer, mem]
  · rintro D m ⟨pointer, left, mem, steps⟩
    have address : awt n ≤ awt X := Prog.awt_mono hX
    exact ⟨by simp [left], pointer, mem, by simp [hn, Test.size]; omega⟩

private theorem notched_succ (l : List Word) (j : ℕ) : notched l (j + 1) = notched l j ++ [1] := by
  simp [List.replicate_succ']

theorem reaches_untally {r n : ℕ} (pointer : C.aregs 5 = l.length + n + 1)
    (mem : ∀ v, C.mem v = (notched l n).getD v 0) (reg : r ≠ 5 := by decide) :
    Reaches ⟨cells .univ {r, 5} .univ, 0⟩ (untally r) C fun D m =>
      D.aregs r = n ∧ D.aregs 5 = l.length ∧ (∀ v, D.mem v = l.getD v 0) ∧ m ≤ 6 * n + 4 := by
  have len j : (notched l j).length = l.length + j + 1 := by simp [Nat.add_assoc]
  refine atom_seq (by simp) (atom_seq (by simp) (atom_seq (by simp) (whileNot (fun i D m => D.aregs r = i ∧
    (∃ j, i + j = n ∧ D.aregs 5 = l.length + j ∧ ∀ v, D.mem v = (notched l j).getD v 0) ∧
      D.regs 0 = D.mem (D.aregs 5) ∧ m ≤ 6 * i) n
    ⟨by simp [reg], ⟨n, by simp, by simp [pointer, reg.symm], by simpa using mem⟩, by simp, by simp⟩ ?_ ?_)))
  · rintro i hi D m ⟨count, ⟨_ | j, sum, place, held⟩, read, steps⟩
    · omega
    rw [notched_succ] at held
    rw [← Nat.add_assoc, ← len] at place
    refine ⟨by simp [read, place, held], atom_seq (by simp) (atom_seq (by simp) (atom_seq (by simp) (.atom (by simp)
      ⟨by simp [count, reg], ⟨j, by omega, by simp [place, reg.symm], fun v => ?_⟩, by simp, by simp; omega⟩)))⟩
    generalize notched l j = l' at place held
    rcases lt_trichotomy v l'.length with early | rfl | late
    · simp [place, writeAt_single_ne _ early.ne, held, List.getElem?_append_left early]
    · simp [place]
    · simp [place, writeAt_single_ne _ late.ne', held, List.getElem?_eq_none late.le,
        List.getElem?_append_right late.le, Nat.sub_ne_zero_of_lt late]
  · rintro D m ⟨count, ⟨j, sum, place, held⟩, read, steps⟩
    obtain rfl : j = 0 := by omega
    refine ⟨by simp [read, place, held], count, place, fun v => (held v).trans ?_, by simp; omega⟩
    rcases lt_trichotomy v l.length with early | rfl | late
    · simp [List.getElem?_append_left early]
    · simp
    · simp [List.getElem?_eq_none late.le, List.getElem?_eq_none (l := notched l 0) (i := v) (by simpa using late)]

private theorem reaches_untold {L : ℕ} (len : l.length + (s + 1) + (κ + 1) = L) :
    Reaches free untold (.start [L] (notched (notched l s) κ)) fun D m => Opens κ s l D ∧ m ≤ 20 * (L + 1 + awt L) := by
  have told l' : (Store.start [L] l').aregs 1 = L := aregs_start [L] _ 0
  refine atom_seq (by simp) (seq ((reaches_untally (l := notched l s) (n := κ) (by simp [told]; omega)
    fun _ => rfl).use le_free fun D m ⟨words, spot, mem, steps⟩ _ =>
      (reaches_untally (by simp [spot]; omega) mem).use le_free fun E n ⟨records, _, mem', more⟩ same =>
        ⟨⟨(same.aregs 1 (by simp)).trans words, records, mem'⟩, by simp [told]; omega⟩))

/-! ## The host -/

/-- The expressions give the words of a record, in terms of the logarithm of `s + 1`, and the words of a result. The
words of the records go to register 8. -/
@[expose] def measure (room : List Par) : Asm.Code Empty Empty :=
  atom (.acopy 5 (.reg 2)) ;; atom (.aadd 5 (.lit 1)) ;; Macro.log2 4 (.reg 5) 0 6 ;; codes room 5 ;;
    atom (.acopy 7 (.reg 2)) ;; atom (.aadd 7 (.lit 1)) ;; atom (.aset 8 (.lit 0)) ;;
    Macro.mulAdd 8 (.reg 7) (.reg 5) 0 32

/-- The end of the input goes to the registers 9 and 28, the words of `x` and `u` to register 11. -/
@[expose] def aim : Asm.Code Empty Empty :=
  atom (.acopy 9 (.reg 1)) ;; plus 9 8 ;; atom (.acopy 11 (.reg 1)) ;; plus 11 3 ;; atom (.aadd 11 (.lit 1)) ;;
    atom (.aset 26 (.lit 0)) ;; atom (.acopy 28 (.reg 9))

/-- The input of the guest is written behind the input: `x`, `u`, the records and the two numbers. -/
@[expose] def lay : Asm.Code Empty Empty := carry 1 ;; tally 3 ;; carry 8 ;; tally 2 ;; tally 11

/-- Its length goes to register 12, and register 7 points behind the result. -/
@[expose] def gird : Asm.Code Empty Empty :=
  atom (.acopy 12 (.reg 28)) ;; (Macro.subA 12 (.reg 9) 0 32).body ;; atom (.acopy 7 (.reg 28)) ;; plus 7 6

/-- The first word of the result is copied in front of it. -/
@[expose] def flag : Asm.Code Empty Empty :=
  atom (.ld 0 (.reg 28)) ;; atom (.asub 28 (.lit 1)) ;; atom (.st (.reg 28) (.reg 0)) ;; atom (.acopy 0 (.reg 28))

/-- One round, which is counted first. -/
@[expose] def turn (room : List Par) (A : Prog (Adjoin Empty) Empty) : Asm.Code (Adjoin Empty) Empty :=
  (atom (.aadd 3 (.lit 1)) ;; measure room ;; aim ;; lay ;; gird).lift ;; callMarked A (.reg 9) 12 6 12 7 ;; flag.lift

/-- Told `κ` and `s`, run `A` for `u = 1, 2, …` until the first word of its result is not zero. -/
@[expose, irreducible] def sweeper (room : List Par) (A : Prog (Adjoin Empty) Empty) : Prog (Adjoin Empty) Empty :=
  (again 0 (turn room A)).assemble

instance {o room A} : Withheld o (sweeper room A) := by
  unfold sweeper
  exact .assemble ⟨⟨⟨by simp, avoids_markedSite nofun, by simp⟩, trivial⟩, trivial⟩

/-- The same after the code `pre`. -/
@[expose, irreducible] def sweeperAfter (pre : Asm.Code (Adjoin Empty) Empty) (room : List Par)
    (A : Prog (Adjoin Empty) Empty) : Prog (Adjoin Empty) Empty := (pre ;; again 0 (turn room A)).assemble

/-- What the host reads off a result. -/
@[expose] def resultOf {m : ℕ} (r : BitVec m) : Option (List Bool) :=
  if r.extractLsb' 0 64 = 0 then none else some (bitList r)

/-- The input of the guest in the round `u`, but for the two numbers: the first `κ` words of `l`, the number `u`, and
`n` further words. -/
abbrev parted (κ n u : ℕ) (l : List Word) : List Word := notched (copied κ l) u ++ copied n (l.drop κ)

/-- The registers hold `κ`, `s` and the number `u` of rounds that have been begun; the memory begins with `l`. -/
structure Ready (κ s B : ℕ) (l : List Word) (u : ℕ) (C : Store) : Prop where
  words : C.aregs 1 = κ
  records : C.aregs 2 = s
  count : C.aregs 3 = u
  mem : ∀ v < B, C.mem v = l.getD v 0

private theorem reaches_count (ready : Ready κ s B l u C) :
    Reaches free (atom (.aadd 3 (.lit 1))) C fun D m => Ready κ s B l (u + 1) D ∧ m ≤ 1 :=
  .atom trivial ⟨⟨by simp [ready.words], by simp [ready.records], by simp [ready.count],
    fun v hv => by simpa using ready.mem v hv⟩, by simp⟩

variable {room : List Par} {c V T : ℕ}

theorem reaches_measure (regs : C.aregs 1 = κ ∧ C.aregs 2 = s ∧ C.aregs 3 = u)
    (values : ∀ ρ : Fin 4 → ℕ, ρ 0 = κ → ρ 2 = u → ρ 3 = (s + 1).log2 → Values ρ T room [c, V]) (pos : 0 < c)
    (hX : (s + 1) * c ≤ X) :
    Reaches ⟨cells .univ (Set.Ici 4) ∅, 0⟩ (measure room) C fun D m => D.aregs 6 = V ∧ D.aregs 8 = (s + 1) * c ∧
      m ≤ (room.map Par.size).sum * (40 * (T + 1) ^ 3) + 70 * (X + 1 + awt X) := by
  have factors : s + 1 ≤ (s + 1) * c ∧ c ≤ (s + 1) * c :=
    ⟨Nat.le_mul_of_pos_right _ pos, Nat.le_mul_of_pos_left _ s.succ_pos⟩
  refine atom_seq (by simp) (atom_seq (by simp) (seq ((Macro.reaches_log2 (T := X) (N := X) (B := s + 1) (by decide)
    (by simp [regs.2.1]) (.inl (by omega)) (by omega)).use (by write_set) fun D m ⟨log, steps⟩ same => ?_)))
  have first : D.aregs 1 = κ := by simpa [regs.1] using same.aregs 1 (by simp)
  have second : D.aregs 2 = s := by simpa [regs.2.1] using same.aregs 2 (by simp)
  have third : D.aregs 3 = u := by simpa [regs.2.2] using same.aregs 3 (by simp)
  refine seq ((reaches_codes le_rfl (fun _ => rfl) (values _ first third log)).use (by write_set)
    fun E k ⟨held, sizes⟩ same' => ?_)
  have ⟨width, result⟩ : E.aregs 5 = c ∧ E.aregs 6 = V := ⟨held 0 (by simp), held 1 (by simp)⟩
  replace second := (same'.aregs 2 (by simp)).trans second
  refine atom_seq (by simp) (atom_seq (by simp) (atom_seq (by simp) ((Macro.reaches_mulAdd (T := X) (N := X) (A := 0)
    (B := s + 1) (K := c) (by decide) (by simp; omega) (by simp; omega) (by simp) (by simp [second])
    (by simp [width]) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (by omega)).use (by write_set)
      fun F n ⟨stop, more⟩ same'' => ⟨by simpa [result] using same''.aregs 6 (by simp), by simpa using stop, ?_⟩)))
  have := awt_le_awt s X
  have words : min X X / 2 ^ 64 ≤ X := by omega
  simp [regs.2.1, second]
  omega

private theorem reaches_aim {n : ℕ} (ready : Ready κ s B l u C) (words : C.aregs 8 = n) (hX : κ + n + u ≤ X) :
    Reaches ⟨cells .univ (Set.Ici 9) ∅, 0⟩ aim C fun D m =>
      (D.aregs 9 = κ + n ∧ D.aregs 11 = κ + u + 1 ∧ D.aregs 26 = 0 ∧
      D.aregs 28 = κ + n) ∧ m ≤ 30 * (X + 1 + awt X) := by
  refine atom_seq (by simp) (seq ((reaches_plus (v := κ) (y := n) (by simp [ready.words]) (by simp [words])).use
    (by write_set) fun D m ⟨stop, steps⟩ same => atom_seq (by simp) (seq ?_)))
  have first : D.aregs 1 = κ := by simpa [ready.words] using same.aregs 1 (by simp)
  refine (reaches_plus (v := κ) (y := u) (by simp [first]) (by simpa [ready.count] using same.aregs 3 (by simp))).use
    (by write_set) fun E k ⟨sum, more⟩ same' => ?_
  have stop' : E.aregs 9 = κ + n := by simpa [stop] using same'.aregs 9 (by simp)
  have short : awt κ ≤ awt X ∧ awt (κ + n) ≤ awt X := ⟨awt_le_awt .., awt_le_awt ..⟩
  refine atom_seq (by simp) (atom_seq (by simp) (.atom (by simp) ⟨by simp [stop', sum], ?_⟩))
  simp [ready.words, first, stop']
  omega

private theorem reaches_lay {n : ℕ} (ready : Ready κ s (κ + n) l u C)
    (regs : C.aregs 8 = n ∧ C.aregs 11 = κ + u + 1 ∧ C.aregs 26 = 0 ∧ C.aregs 28 = κ + n)
    (hX : 2 * (κ + n) + s + κ + 2 * u + 2 ≤ X) :
    Reaches ⟨cells .univ (Set.Ici 10) .univ, 0⟩ lay C fun D m =>
      D.aregs 28 = κ + n + (notched (notched (parted κ n u l) s) (κ + u + 1)).length ∧
      D.mem = writeAt C.mem (κ + n) (notched (notched (parted κ n u l) s) (κ + u + 1)) ∧ m ≤ 60 * (X + 1 + awt X) := by
  have moves : (⟨cells .univ (Set.Ici 26 \ {29}) .univ, 0⟩ : WriteSet) ≤ ⟨cells .univ (Set.Ici 10) .univ, 0⟩ := by
    write_set
  have counts : (⟨cells .univ {10, 28} .univ, 0⟩ : WriteSet) ≤ ⟨cells .univ (Set.Ici 10) .univ, 0⟩ := by
    write_set
  refine seq ((reaches_carry (X := X) regs.2.2.1 regs.2.2.2 ready.words (by omega) (by omega)).use moves
    fun D₁ m₁ ⟨from₁, to₁, mem₁, steps₁⟩ same₁ => seq ((reaches_tally (X := X) to₁
      ((same₁.aregs 3 (by simp)).trans ready.count) (by omega)).use counts fun D₂ m₂ ⟨to₂, mem₂, steps₂⟩ same₂ => ?_))
  have kept₂ r (hr : r < 26) (ne : r ≠ 10 := by decide) : D₂.aregs r = C.aregs r :=
    (same₂.aregs r (by simp; omega)).trans (same₁.aregs r (by simp; omega))
  refine seq ((reaches_carry (X := X) ((same₂.aregs 26 (by simp)).trans from₁) to₂ ((kept₂ 8 (by decide)).trans regs.1)
    (by omega) (by omega)).use moves fun D₃ m₃ ⟨_, to₃, mem₃, steps₃⟩ same₃ => ?_)
  have kept₃ r (hr : r < 26) (ne : r ≠ 10 := by decide) : D₃.aregs r = C.aregs r :=
    (same₃.aregs r (by simp; omega)).trans (kept₂ r hr ne)
  refine seq ((reaches_tally (X := X) to₃ ((kept₃ 2 (by decide)).trans ready.records) (by omega)).use counts
    fun D₄ m₄ ⟨to₄, mem₄, steps₄⟩ same₄ => (reaches_tally (X := X) to₄ ((same₄.aregs 11 (by simp)).trans
      ((kept₃ 11 (by decide)).trans regs.2.1)) (by omega)).use counts fun D₅ m₅ ⟨to₅, mem₅, steps₅⟩ _ =>
        ⟨by simp [to₅]; omega, ?_, by omega⟩)
  have head : readWords C.mem 0 κ = copied κ l :=
    List.map_congr_left fun v hv => by simpa using ready.mem v (by simp at hv; omega)
  have records : readWords D₂.mem (0 + κ) n = copied n (l.drop κ) := List.map_congr_left fun v hv => by
    have inside : κ + v < κ + n := by simpa using hv
    rw [mem₂, mem₁, writeAt_outside _ _ _ (.inl (by omega)), writeAt_outside _ _ _ (.inl (by omega))]
    simpa using ready.mem _ inside
  rw [mem₅, mem₄, mem₃, records, mem₂, mem₁, head]
  simp [← writeAt_append, Nat.add_assoc, -List.append_assoc]

private theorem reaches_gird {L : ℕ} (regs : C.aregs 6 = V ∧ C.aregs 9 = B ∧ C.aregs 28 = B + L) (hX : B + L + V ≤ X) :
    Reaches ⟨cells .univ ({7, 12} ∪ Set.Ici 32) ∅, 0⟩ gird C fun D m =>
      D.aregs 12 = L ∧ D.aregs 7 = B + L + V ∧ m ≤ 30 * (X + 1 + awt X) := by
  have address := awt_le_awt (B + L) X
  refine atom_seq (by simp) (seq ((Macro.reaches_subA (T := B) (N := B) (A := B + L) (B := B) (by decide)
    (by simp; omega) (by simp [regs]) (by simp [regs]) (.inl le_rfl) le_rfl).use (by write_set)
      fun D m ⟨difference, steps⟩ same => atom_seq (by simp) ?_))
  have last : D.aregs 28 = B + L := by simpa [regs] using same.aregs 28 (by simp)
  refine (reaches_plus (v := B + L) (y := V) (by simp [last]) (by simpa [regs] using same.aregs 6 (by simp))).use
    (by write_set) fun E k ⟨sum, more⟩ same' => ⟨by simpa [difference] using same'.aregs 12 (by simp), sum, ?_⟩
  simp only [Macro.cost, Macro.addSteps] at steps
  simp [regs, last]
  omega

open Crypto.Lang in
private theorem overhead_turn (room : List Par) (A : Prog (Adjoin Empty) Empty) :
    (turn room A).overhead ≤ (room.map Par.size).sum * 100 + 2000 + A.length := by
  have measured : ((measure room).lift : Asm.Code (Adjoin Empty) Empty).overhead ≤
      10 + (10 + (300 + ((room.map Par.size).sum * 100 + 300))) := by
    iterate 3 refine (overhead_seq_le ..).trans (Nat.add_le_add (of_decide_eq_true (by kernel_rfl)) ?_)
    exact (overhead_seq_le ..).trans (Nat.add_le_add (overhead_codes ..) (of_decide_eq_true (by kernel_rfl)))
  have laid : ((aim ;; lay ;; gird).lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 1000 :=
    of_decide_eq_true (by kernel_rfl)
  have before : ((atom (.aadd 3 (.lit 1)) ;; measure room ;; aim ;; lay ;; gird).lift :
      Asm.Code (Adjoin Empty) Empty).overhead ≤ 10 + _ :=
    (overhead_seq_le ..).trans (Nat.add_le_add (of_decide_eq_true (by kernel_rfl))
      ((overhead_seq_le ..).trans (Nat.add_le_add measured laid)))
  have empty : (callMarked .nil (.reg 9) 12 6 12 7).overhead ≤ 50 := of_decide_eq_true (by kernel_rfl)
  have call := (overhead_host A).trans_le (Nat.add_le_add_right empty _)
  have last : (flag.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 50 := of_decide_eq_true (by kernel_rfl)
  have rest := (overhead_seq_le ..).trans (Nat.add_le_add call last)
  exact (overhead_seq_le ..).trans ((Nat.add_le_add before rest).trans (by omega))

/-- After the call: the flag stands in front of the result. -/
private theorem reaches_flag {v : ℕ} {y : BitVec (64 * V)} (ready : Ready κ s B l u C) (pos : 0 < V) (above : B < v)
    (pointer : C.aregs 28 = v) (result : ∀ i < V, C.mem (v + i) = y.extractLsb' (64 * i) 64) (hX : v ≤ X) :
    Reaches free flag C fun D m =>
      After (Ready κ s B l) ((resultOf y).elim (.inl u) .inr) D ∧ m ≤ 5 + awt X := by
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  have address := awt_le_awt v X
  have first : C.mem (v + 1) = y.extractLsb' 0 64 := result 0 pos
  refine atom_seq trivial (atom_seq trivial (atom_seq trivial (.atom trivial ⟨?_, ?_⟩)))
  · unfold resultOf
    split
    · refine ⟨⟨by simp [ready.words], by simp [ready.records], by simp [ready.count], fun i hi => ?_⟩,
        by simpa [pointer, first] using ‹_ = _›⟩
      simpa [pointer, writeAt_single_ne _ (show i ≠ v by omega)] using ready.mem i hi
    · refine ⟨by simpa [pointer, first] using ‹¬_›, fun i hi => ?_⟩
      have lt : i < 64 * V := by simpa [bitList] using hi
      have later : v + 1 + i / 64 ≠ v := by omega
      simp [pointer, writeAt_single_ne _ later, result (i / 64) (by omega), bitList, lt, Nat.mod_lt, Nat.div_add_mod]
  · simp [pointer]
    omega

/-- A round makes the computation `g` of the guest, which takes `N` steps and writes `V` words. -/
private theorem runs_turn {A : Prog (Adjoin Empty) Empty} {g : Comp Θ₁ (BitVec (64 * V))} {N n j : ℕ}
    (product : (s + 1) * c = n) (next : j + 1 = u) (before : Ready κ s (κ + n) l j C)
    (values : ∀ ρ : Fin 4 → ℕ, ρ 0 = κ → ρ 2 = u → ρ 3 = (s + 1).log2 → Values ρ T room [c, V]) (pos : 0 < c ∧ 0 < V)
    (hX : 2 * (κ + n) + s + κ + 2 * u + 4 + V ≤ X) :
    let words := notched (notched (parted κ n u l) s) (κ + u + 1)
    (A.Runs Θ₁ 0 0 (.start [words.length] words) g fun y D k => y = D.result _ ∧ A.length + k.steps ≤ N) →
    (turn room A).Runs Θ₁ 0 ⊤ 0 C ((g.map resultOf).map fun o => o.elim (.inl u) .inr) fun r D k =>
      After (Ready κ s (κ + n) l) r D ∧ (turn room A).overhead + k + 20 * (X + 1) ≤
        3 * N + (room.map Par.size).sum * (140 * (T + 1) ^ 3) + 3000 * (X + 1 + awt X) := by
  intro words guest
  obtain ⟨D₀, m₀, counted, ready, steps₀⟩ := reaches_count before
  rw [next] at ready
  obtain ⟨D₁, m₁, measured, result, records, steps₁⟩ :=
    reaches_measure (X := X) ⟨ready.words, ready.records, ready.count⟩ values pos.1 (by omega)
  have len : words.length = κ + n + s + κ + 2 * u + 4 := by simp [words]; omega
  rw [product] at records
  have kept {D E : Store} {M} (h : Ready κ s (κ + n) l u D) (same : Agree (cells .univ M ∅) D E)
      (low : ∀ r < 4, r ∉ M := by intro r _; simp; omega) : Ready κ s (κ + n) l u E :=
    ⟨(same.aregs 1 (low 1 (by decide))).trans h.words, (same.aregs 2 (low 2 (by decide))).trans h.records,
      (same.aregs 3 (low 3 (by decide))).trans h.count, fun v hv => (same.mem v id).trans (h.mem v hv)⟩
  have ready₁ := kept ready measured.agree
  obtain ⟨D₂, m₂, aimed, ⟨base, long, source, target⟩, steps₂⟩ := reaches_aim (X := X) ready₁ records (by omega)
  have ready₂ := kept ready₁ aimed.agree
  obtain ⟨D₃, m₃, laid, stop, mem, steps₃⟩ := reaches_lay (X := X) ready₂
    ⟨(aimed.agree.aregs 8 (by simp)).trans records, long, source, target⟩ (by omega)
  have low r (hr : r < 10) : D₃.aregs r = D₂.aregs r := laid.agree.aregs r (by simpa using hr)
  have ready₃ : Ready κ s (κ + n) l u D₃ := ⟨(low 1 (by decide)).trans ready₂.words,
    (low 2 (by decide)).trans ready₂.records, (low 3 (by decide)).trans ready₂.count,
    fun v hv => by rw [mem, writeAt_outside _ _ _ (.inl hv), ready₂.mem v hv]⟩
  replace result : D₃.aregs 6 = V := (low 6 (by decide)).trans ((aimed.agree.aregs 6 (by simp)).trans result)
  replace base : D₃.aregs 9 = κ + n := (low 9 (by decide)).trans base
  obtain ⟨D₄, m₄, girt, length, cell, steps₄⟩ :=
    reaches_gird (X := X) (L := words.length) ⟨result, base, stop⟩ (by omega)
  have held r (hr : r < 32) (ne : r ≠ 7 ∧ r ≠ 12 := by decide) : D₄.aregs r = D₃.aregs r :=
    girt.agree.aregs r (by simp; omega)
  have input : readWords D₄.mem (κ + n) words.length = words := by
    rw [show D₄.mem = D₃.mem from funext fun v => girt.agree.mem v id, mem, readWords_writeAt]
  have run : A.Runs Θ₁ 0 0 (.start [words.length] (readWords D₄.mem (κ + n) words.length)) g fun y G k =>
      (y = G.result _ ∧ A.length ≤ N) ∧ k.steps ≤ N - A.length := by
    rw [input]
    exact guest.mono fun _ _ _ ⟨out, time⟩ => ⟨⟨out, by omega⟩, by omega⟩
  have call := runs_marked (b := .reg 9) (X := X) ((held 9 (by decide)).trans base) length
    ((held 6 (by decide)).trans result) length cell run (by omega)
  refine .seq_pure (.seq_pure (counted.runs le_top (.seq_pure (measured.runs le_top (.seq_pure (aimed.runs le_top
    (.seq_pure (laid.runs le_top (girt.runs le_top (.map (.map (.seq_done (call.mono ?_)))))))))))))
  rintro y _ k ⟨⟨G, E, ⟨rfl, text⟩, same, rfl⟩, cost⟩
  have ready₄ := kept ready₃ girt.agree
  obtain ⟨F, m, flagged, after, steps⟩ := reaches_flag (X := X) (v := κ + n + words.length) (y := G.result (64 * V))
    (C := E.write (κ + n + words.length) (readWords G.mem (G.aregs 0) V))
    ⟨(same.aregs 1 id).trans ready₄.words, (same.aregs 2 id).trans ready₄.records, (same.aregs 3 id).trans ready₄.count,
      fun v hv => (writeAt_outside _ _ _ (.inl (by omega))).trans
        ((same.mem v (by simp; omega)).trans (ready₄.mem v hv))⟩ pos.2 (by omega)
    ((same.aregs 28 id).trans ((held 28 (by decide)).trans stop))
    (fun i hi => by
      have size : (toWords (G.result (64 * V))).length = V := length_toWords_mul _
      rw [Store.write, ← Prog.toWords_readBits_words, ← getElem_toWords _ _ (size.symm ▸ hi)]
      change writeAt _ _ (toWords (G.result (64 * V))) _ = _
      simp [writeAt_apply, size, hi]) (by omega)
  refine flagged.runs le_top ⟨after, ?_⟩
  have whole := overhead_turn room A
  have cube : (room.map Par.size).sum * 100 ≤ (room.map Par.size).sum * (100 * (T + 1) ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
  simp only [mul_left_comm (List.sum _)] at *
  omega

/-- The round `j` makes the computation `g j` and leaves some of `time j` steps, if the first `B` words of the memory
are those of `l`. -/
structure Turning (room : List Par) (A : Prog (Adjoin Empty) Empty) (κ s B : ℕ) (l : List Word) (time : ℕ → ℕ)
    (g : ℕ → Comp Θ₁ (Option (List Bool))) : Prop where
  scope : ∀ j, (g j).Scoped 0
  runs : ∀ j D, Ready κ s B l j D → (turn room A).Runs Θ₁ 0 ⊤ 0 D (orNext g j) fun r E k =>
    After (Ready κ s B l) r E ∧ (turn room A).overhead + k + 4 * (κ + s + 1) + 16 ≤ time j

/-- The round `j` makes the computation `g j` of the guest, which finds `u = j + 1`. -/
theorem turning_turn {A : Prog (Adjoin Empty) Empty} {V T X N time : ℕ → ℕ} {g : ∀ u, Comp Θ₁ (BitVec (64 * V u))}
    (values : ∀ j (ρ : Fin 4 → ℕ), ρ 0 = κ → ρ 2 = j + 1 → ρ 3 = (s + 1).log2 → Values ρ (T j) room [c, V j])
    (pos : 0 < c ∧ ∀ j, 0 < V j) (hX : ∀ j, 2 * (κ + (s + 1) * c) + s + κ + 2 * (j + 1) + 4 + V j ≤ X j)
    (scope : ∀ j, (g j).Scoped 0)
    (guest : ∀ j, let words := notched (notched (parted κ ((s + 1) * c) (j + 1) l) s) (κ + (j + 1) + 1)
      A.Runs Θ₁ 0 0 (.start [words.length] words) (g j) fun y D k => y = D.result _ ∧ A.length + k.steps ≤ N j)
    (late : ∀ j, 3 * N j + (room.map Par.size).sum * (140 * (T j + 1) ^ 3) +
      3000 * (X j + 1 + awt (X j)) ≤ time j) :
    Turning room A κ s (κ + (s + 1) * c) l time fun j => (g j).map resultOf := by
  refine ⟨fun u => scopedFrom_map.2 (scope u), fun u D hD =>
    (runs_turn rfl rfl hD (values u) ⟨pos.1, pos.2 u⟩ (hX u) (guest u)).mono fun _ _ _ h => ⟨h.1, ?_⟩⟩
  have := h.2.trans (late u)
  have := hX u
  omega

namespace Turning

variable {A : Prog (Adjoin Empty) Empty} {time : ℕ → ℕ} {g : ℕ → Comp Θ₁ (Option (List Bool))}
  (h : Turning room A κ s B l time g)
include h

private theorem overhead_le {D : Store} (ready : Ready κ s B l 0 D) :
    (turn room A).overhead + 4 * (κ + s + 1) + 16 ≤ time 0 := by
  obtain ⟨_, _, _, -, spare⟩ := (h.runs _ _ ready).exists_post
  omega

/-- The program that is told `κ` and `s` and given `l` makes the rounds. -/
theorem sweeps : Sweeps (recording .empty) (sweeper room A) [κ, s] l time g := by
  have first : Ready κ s B l 0 (.start [κ, s] l) :=
    ⟨aregs_start [κ, s] l 0, aregs_start [κ, s] l 1, aregs_start [κ, s] l 2, fun _ _ => rfl⟩
  have text := (overhead_eq _).ge.trans (overhead_again 0 (turn room A))
  unfold sweeper
  refine ⟨h.scope, ?_, fun hV hB m =>
    priced_again hV (Y := ⟨orNext _, ⊤, time⟩) (I := Ready κ s _ l) (R := 11) (by simp) first
      (fun _ _ _ h => { h with }) (fun u D _ hD => (h.runs u D hD).mono fun _ _ _ h => ⟨h.1, ?_⟩) hB m⟩
  · have told := Informed.words_le (ps := [κ, s]) (T := κ + s) ⟨by simp, by simp⟩
    have := h.overhead_le first
    omega
  · have := h.2
    dsimp only
    omega

/-- So does the program whose first part `pre` finds `κ`, `s` and `l` in `N` steps. -/
theorem sweeps_after {pre : Asm.Code (Adjoin Empty) Empty} {ps : List ℕ} {input : List Word} {N : ℕ}
    (few : ps.length ≤ 4) (first : pre.Runs Θ₁ 0 ⊤ 0 (.start ps input) (.done ()) fun _ E k =>
      Ready κ s B l 0 E ∧ pre.overhead + (ps.map Prog.wt).sum + k ≤ N) :
    Sweeps (recording .empty) (sweeperAfter pre room A) ps input (fun j => time j + N) g := by
  obtain ⟨_, _, _, ready, short⟩ := first.exists_post
  have text := ((overhead_eq _).ge.trans (overhead_seq_le pre _)).trans
    (Nat.add_le_add_left (overhead_again 0 (turn room A)) _)
  unfold sweeperAfter
  refine ⟨h.scope, ?_, fun hV hB m =>
    priced_seq_again hV (Y := ⟨orNext _, ⊤, fun j => time j + N⟩) (I := Ready κ s _ l) (R := 11) (N := N) few
      (first.mono fun _ _ _ h => ⟨h.1, le_of_add_le_right h.2⟩) (fun _ _ _ h => { h with })
      (fun u D _ hD => (h.runs u D hD).mono fun _ _ _ h => ⟨h.1, ?_⟩) hB m⟩
  · have := h.overhead_le ready
    omega
  · have := h.2
    dsimp only
    omega

end Turning

/-! ## The front as the guest -/

namespace Herald

variable (F : Herald)

/-- The words of a record, and the number `(κ + u + 2) ^ e` of words of a result. -/
@[expose] def girth (e : ℕ) : List Par :=
  [(num F.ρ).mul ((par 3).add (num (F.e + 1))), (((par 0).add (par 2)).add (lit 2)).pow (num e)]

/-- The guest reads its numbers, prepares the level and the input of `A`, and runs it with its records. -/
@[expose] def guest (A : Prog Empty Empty) : Prog (Adjoin Empty) Empty := (untold.lift ;;
  fronted F.room (F.run.before Slots.horner.lift) (callMarked (louder A) (.reg 4) 14 15 10 29)).assemble

/-- The program that does this round after round. -/
@[expose] def sweeping (e : ℕ) (A : Prog Empty Empty) : Prog (Adjoin Empty) Empty := sweeper (F.girth e) (F.guest A)

variable {F} {e j Y : ℕ}

private theorem values_girth (small : F.ρ + F.e + 1 ≤ Y ∧ κ + u + j + 2 ≤ Y ∧ (κ + u + 2) ^ e ≤ Y) {ρ : Fin 4 → ℕ}
    (hκ : ρ 0 = κ) (hu : ρ 2 = u) (hj : ρ 3 = j) :
    Values ρ (2 * Y * Y) (F.girth e) [F.ρ * (j + (F.e + 1)), (κ + u + 2) ^ e] ∧
      ((F.girth e).map Par.size).sum ≤ 20 * Y := by
  have digits (x : ℕ) : x.size ≤ x := Nat.size_le.2 x.lt_two_pow_self
  have exponent : e < (κ + u + 2) ^ e := Nat.lt_pow_self (by omega)
  have square : 2 * Y ≤ 2 * Y * Y := Nat.le_mul_of_pos_right _ (by omega)
  have words : F.ρ * (j + (F.e + 1)) ≤ 2 * Y * Y := by nlinarith
  have sizes := And.intro (digits F.ρ) (And.intro (digits (F.e + 1)) (digits e))
  refine ⟨.cons ⟨by simp [Par.eval, hj], below_num (by omega) (by omega), ⟨by simp [Par.Below, hj]; omega,
    below_num (by omega) (by omega), by simp [Par.eval, hj]; omega⟩, by simpa [Par.eval, hj] using words⟩
      (.cons ⟨by simp [Par.eval, hκ, hu], ?_⟩ .nil), by simp [girth, Par.size, size_num]; omega⟩
  simp [Par.Below, Par.eval, hκ, hu, below_num (show e ≤ 2 * Y * Y by omega) (by omega)]
  omega

open Crypto.Lang in
/-- The guest of one round makes the computation of `A` at the level `Λ`. -/
private theorem runs_guest {ω₀ gap Λ n Z m : ℕ} {input : List Word} {l : List (List ℕ)} {A : Prog Empty Empty}
    (len : input.length = κ) (fit : Expand.Fit F.ρ ω₀ l) (few : l.length ≤ s + 1) (pos : 0 < F.ρ ∧ 0 < ω₀)
    (words : ω₀ ≤ (s + 1).log2 + (F.e + 1) ∧ (s + 1).log2 + (F.e + 1) ≤ 64 * ω₀)
    (first : Announces F.first F.a (join (κ + u + 1) (s + 1).log2) (notched input u ++ listing F.ρ ω₀ l) n
      ([Λ, ω₀, gap, κ + u + 1 + nextPow2 (s + 1) * F.ρ * ω₀,
        κ + u + 1 + 0 + nextPow2 (s + 1) * F.ρ * (ω₀ + gap), V, 0] ++ []))
    (small : F.unit (κ + u + 1) (s + 1).log2 ≤ Y ∧ V ≤ Y ∧ ω₀ + gap ≤ Y) (large : s + 1 ≤ Z ∧ Z ≤ 2 ^ Y ∧ Λ ≤ Z * Y)
    (halts : HaltsOn A [Λ] (notched input u ++ listing F.ρ (ω₀ + gap) l) (Z * Y))
    (short : (listing F.ρ ω₀ l).length ≤ m) :
    let laidOut := notched (notched (parted κ m u (input ++ listing F.ρ ω₀ l)) s) (κ + u + 1)
    laidOut.length ≤ 20 * (Z * Y * Y) → awt (20 * (Z * Y * Y)) ≤ 4 * Y →
    (F.guest A).Runs Θ₁ 0 0 (.start [laidOut.length] laidOut)
      ((louder A).output Θ₁ [Λ] 0 (Z * Y) (notched input u ++ listing F.ρ (ω₀ + gap) l) (64 * V)) fun y D k =>
        y = D.result _ ∧ (F.guest A).length + k.steps ≤ Z * (2 ^ 461 * Y ^ 22) := by
  intro laidOut long address
  have reading : 200 + 20 * (20 * (Z * Y * Y) + 1 + 4 * Y) ≤ Z * (2 ^ 460 * Y ^ 22) := by
    have ⟨large, many⟩ : 0 < Y ∧ 0 < Z := by omega
    have linear : Y ≤ Z * Y * Y := by logs
    exact le_trans (by omega : _ ≤ 700 * (Z * Y * Y)) (by logs)
  obtain ⟨_, _, sized, values, tells, text, -, some⟩ := exists_laid (by simp [len, Nat.add_assoc]) fit few pos words
    first ⟨small.1, small.2.1⟩ ⟨Nat.mul_le_mul large.1 small.2.2, large.2.2, Nat.zero_le _⟩ nofun
  obtain ⟨far, slowed⟩ := linear_le small.1 large.1 large.2.1
  have front := steps_le (s := s) ⟨some, pos.1⟩ far text
  obtain ⟨D, k, read, opens, steps⟩ := reaches_untold (l := parted κ m u (input ++ listing F.ρ ω₀ l)) (s := s)
    (κ := κ + u + 1) (L := laidOut.length) (by simp [laidOut]; omega)
  have same v : D.mem v = (notched input u ++ listing F.ρ ω₀ l).getD v 0 := by
    have head : copied κ (input ++ listing F.ρ ω₀ l) = input :=
      List.ext_getElem (by simp [len]) fun i _ hi => by simp [List.getElem?_append_left hi, hi]
    rw [opens.mem, parted, head, ← len, List.drop_left, getD_append_copied _ short]
  have run := runs_fronted (by simp [len, Nat.add_assoc]) sized values tells ⟨opens.words, opens.records, same⟩
    (by simpa using ends_louder halts)
  rw [List.replicate_zero, List.append_nil] at run
  unfold guest
  refine runs_assemble (Q := fun y D => y = D.result _) (decode_start (by simp) _)
    (.seq_pure (read.runs le_top (run.mono ?_)))
  rintro y E k ⟨out, time⟩
  have prefixed : (untold.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 200 := of_decide_eq_true (by kernel_rfl)
  have counted := (Prog.awt_mono long).trans address
  refine ⟨out, (Nat.add_le_add_right (overhead_seq_le ..) _).trans ?_⟩
  rw [pow_succ' 2 460, mul_assoc 2, mul_left_comm Z]
  generalize (untold.lift : Asm.Code (Adjoin Empty) Empty).overhead = first at prefixed ⊢
  omega

/-- The round `j` makes the computation of `A` at the level `Λ j`, in time linear in `Z j` and polynomial in `Y j`. -/
theorem turning_guest {ω₀ : ℕ} {gap Λ n Y Z : ℕ → ℕ} {input : List Word} {l : List (List ℕ)} {A : Prog Empty Empty}
    (len : input.length = κ) (fit : Expand.Fit F.ρ ω₀ l) (few : l.length ≤ s + 1) (pos : 0 < F.ρ ∧ 0 < ω₀)
    (words : ω₀ ≤ (s + 1).log2 + (F.e + 1) ∧ (s + 1).log2 + (F.e + 1) ≤ 64 * ω₀)
    (first : ∀ j, Announces F.first F.a (join (κ + (j + 1) + 1) (s + 1).log2)
      (notched input (j + 1) ++ listing F.ρ ω₀ l) (n j) ([Λ j, ω₀, gap j, κ + (j + 1) + 1 + nextPow2 (s + 1) * F.ρ * ω₀,
        κ + (j + 1) + 1 + 0 + nextPow2 (s + 1) * F.ρ * (ω₀ + gap j), (κ + (j + 1) + 2) ^ e, 0] ++ []))
    (small : ∀ j, F.unit (κ + (j + 1) + 1) (s + 1).log2 ≤ Y j ∧ (κ + (j + 1) + 2) ^ e ≤ Y j ∧ ω₀ + gap j ≤ Y j)
    (large : ∀ j, s + 1 ≤ Z j ∧ Z j ≤ 2 ^ Y j ∧ Λ j ≤ Z j * Y j)
    (halts : ∀ j, HaltsOn A [Λ j] (notched input (j + 1) ++ listing F.ρ (ω₀ + gap j) l) (Z j * Y j)) :
    Turning (F.girth e) (F.guest A) κ s (κ + (s + 1) * (F.ρ * ((s + 1).log2 + (F.e + 1))))
      (input ++ listing F.ρ ω₀ l) (fun j => Z j * (2 ^ 470 * Y j ^ 23)) fun j =>
      ((louder A).output Θ₁ [Λ j] 0 (Z j * Y j) (notched input (j + 1) ++ listing F.ρ (ω₀ + gap j) l)
        (64 * (κ + (j + 1) + 2) ^ e)).map resultOf := by
  have numbers j : F.ρ + F.e + 1 ≤ Y j ∧ κ + (j + 1) + (s + 1).log2 + 2 ≤ Y j ∧ (κ + (j + 1) + 2) ^ e ≤ Y j := by
    obtain ⟨size, -, level⟩ := le_unit (small j).1
    have parts : κ + (j + 1) + 1 + (s + 1).log2 ≤ join (κ + (j + 1) + 1) (s + 1).log2 :=
      le_add_right (Nat.le_self_pow two_ne_zero _)
    have : 0 < F.run.size := Nat.succ_pos _
    exact ⟨by omega, by omega, (small j).2.1⟩
  have far j : 2 * (κ + (s + 1) * (F.ρ * ((s + 1).log2 + (F.e + 1)))) + s + κ + 2 * (j + 1) + 4 +
      (κ + (j + 1) + 2) ^ e ≤ 20 * (Z j * Y j * Y j) := by
    obtain ⟨record, few, result⟩ := numbers j
    have many := (large j).1
    have records : (s + 1) * (F.ρ * ((s + 1).log2 + (F.e + 1))) ≤ 2 * (Z j * Y j * Y j) :=
      le_of_le_of_eq (by gcongr <;> omega : _ ≤ Z j * (Y j * (2 * Y j))) (by ring)
    have linear : Y j ≤ Z j * Y j * Y j ∧ Z j ≤ Z j * Y j * Y j := by constructor <;> logs
    omega
  have address j : awt (20 * (Z j * Y j * Y j)) ≤ 4 * Y j :=
    Prog.awt_le_of_lt (by logs [wordBits, (large j).2.1, Y j < 2 ^ Y j])
  refine turning_turn (N := fun j => Z j * (2 ^ 461 * Y j ^ 22))
    (fun j ρ hκ hu hj => (values_girth (numbers j) hκ hu hj).1) ⟨Nat.mul_pos pos.1 (by omega), fun _ => by positivity⟩
    far (fun _ => Prog.scoped_output ..) (fun j => ?_) fun j => ?_
  · refine runs_guest len fit few pos words (first j) (small j) (large j) (halts j) ?_
      (le_trans (by simp; omega) (far j)) (address j)
    rw [Expand.length_listing fit]
    gcongr
    exact words.1
  · have text := (values_girth (ρ := ![κ, 0, j + 1, (s + 1).log2]) (numbers j) rfl rfl rfl).2
    have some : 0 < Y j ∧ 0 < Z j := by
      have := numbers j
      have := (large j).1
      omega
    have inner : 3 * (Z j * (2 ^ 461 * Y j ^ 22)) ≤ Z j * (2 ^ 468 * Y j ^ 23) := by logs [some.1]
    have sizes : 20 * Y j * (140 * (2 * Y j * Y j + 1) ^ 3) ≤ Z j * (2 ^ 468 * Y j ^ 23) := by
      logs [some.1, some.2, 2 * Y j * Y j + 1 ≤ 3 * (Y j * Y j)]
    have moved : 3000 * (20 * (Z j * Y j * Y j) + 1 + awt (20 * (Z j * Y j * Y j))) ≤ Z j * (2 ^ 468 * Y j ^ 23) := by
      have := Prog.awt_le_self (20 * (Z j * Y j * Y j))
      have : 0 < Z j * Y j * Y j := by have := some.1; have := some.2; positivity
      exact le_trans (by omega : _ ≤ 123000 * (Z j * Y j * Y j)) (by logs [some.1])
    rw [pow_add 2 468 2, mul_right_comm (2 ^ 468), ← mul_assoc (Z j) (2 ^ 468 * _)]
    grw [moved, text, inner, sizes]
    omega

end Herald

/-! ## What the rounds find, and what they show -/

section
open scoped ENNReal

variable {β : Type} [Enc β] {m : ℕ} {r : BitVec m} {y : β}

private theorem resultOf_zero : resultOf (0 : BitVec m) = none := ite_eq_left (by simp)

private theorem resultOf_of_says (h : Says r y) : resultOf r = some (bitList r) := by
  refine ite_eq_right fun zero => ?_
  have first : true = r.getLsbD 0 := (h.getElem (Nat.zero_lt_succ _)).trans (List.getElem_ofFn _)
  simpa [← first] using congrArg (·.getLsbD 0) zero

private theorem says_of_agrees {M : ℕ} {r' : BitVec M} (h : Says r y) (agrees : Agrees (bitList r) r')
    (fits : bitSize y < M) : Says r' y := by
  refine List.prefix_iff_getElem.2 ⟨le_of_le_of_eq fits List.length_ofFn.symm, fun i hi => ?_⟩
  have inside := hi.trans_le h.length_le
  rw [List.getElem_ofFn, agrees i (hi.trans_le fits) inside, List.getD_eq_getElem _ _ inside]
  exact h.getElem hi

/-- The probabilities of events that exclude each other add up. -/
theorem outputWeight_or {P : Prog Empty Empty} {ps : List ℕ} {E E' : BitVec m → Prop} (apart : ∀ r, E r → ¬E' r) :
    (outputWeight P ps T l fun r => E r ∨ E' r) = outputWeight P ps T l E + outputWeight P ps T l E' := by
  simp only [outputWeight, Prog.haltedPayoff, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun r _ => ?_)
  have := apart r.out
  by_cases E r.out <;> by_cases E' r.out <;> simp_all

open Classical in
private theorem worth_output_ite {A : Prog Empty Empty} {ps : List ℕ} {input : List Word} {N : ℕ}
    (halts : HaltsOn A ps input N) (E : BitVec m → Prop) : worth emptyLaw (A.output noOracle ps 0 N input m)
      (fun r _ => if E r then 1 else 0) [] (Quantum.Ket.zero 0) = .ofReal (outputWeight A ps N input E) := by
  rw [halts.outputWeight_eq_worth E,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (worth_le fun _ _ _ _ => by split <;> simp))]

variable {Q : Prog (Adjoin Empty) Empty} {A : Prog Empty Empty} {ps : List ℕ} {c Λ N m : ℕ → ℕ}
  {input : ℕ → List Word} (h : Sweeps (recording .empty) Q ps l c fun j =>
    ((louder A).output Θ₁ [Λ j] 0 (N j) (input j) (m j)).map resultOf)
include h

open Classical in
/-- Let `s j ∈ [0, 1]` be at most the probability that the round `j` returns a good output, plus `s (j + 1)` times the
probability that it returns nothing, and let `s (J + 1) ≤ 0`. Then the program has returned a good output with
probability at least `s 0`, when the time for the rounds up to `J` is over. -/
theorem le_outputProb_of_rounds {good : β → Prop} {s : ℕ → ℝ} {J M T : ℕ}
    (halts : ∀ j, HaltsOn A [Λ j] (input j) (N j)) (nonneg : ∀ j, 0 ≤ s j) (one : ∀ j, s j ≤ 1)
    (round : ∀ j ≤ J, s j ≤ (outputWeight A [Λ j] (N j) (input j) fun r : BitVec (m j) => ∃ y, good y ∧ Says r y) +
      outputWeight A [Λ j] (N j) (input j) (· = (0 : BitVec (m j))) * s (j + 1))
    (last : s (J + 1) ≤ 0) (wide : ∀ j ≤ J, m j ≤ M) (time : 12 * ∑ j ∈ Finset.range (J + 1), c j ≤ T) :
    s 0 ≤ outputWeight (silence Q) ps T l fun r : BitVec M => ∃ y, good y ∧ Says r y := by
  let bad (o : List Bool) : ℝ≥0∞ :=
    if ∃ j ≤ J, ∃ r : BitVec (m j), o = bitList r ∧ ∃ y, good y ∧ Says r y then 0 else 1
  have found := h.silence.one_le (good := fun r : BitVec M => ∃ y, good y ∧ Says r y) (bad := bad)
    (r := fun j => .ofReal (1 - s j)) (fun o r fine agrees => ?_) (fun j hj => ?_)
    (ENNReal.one_le_ofReal.2 (by linarith)) time
  · rw [← ENNReal.ofReal_add (outputWeight_nonneg _) (sub_nonneg.2 (one 0)), ENNReal.one_le_ofReal] at found
    linarith
  · obtain ⟨j, hj, r', rfl, y, isGood, spelt⟩ := not_not.1 fun h => (ite_eq_right h).not_lt fine
    exact ⟨y, isGood, says_of_agrees spelt agrees (lt_of_lt_of_le (by simpa using spelt.length_le) (wide j hj))⟩
  let fine (r : BitVec (m j)) := ∃ y, good y ∧ Says r y
  let weight := outputWeight (m := m j) A [Λ j] (N j) (input j)
  have mean (E : BitVec (m j) → Prop) : _ = ENNReal.ofReal (weight E) := worth_output_ite (halts j) E
  have rest := outputWeight_add_not_le (P := A) (ps := [Λ j]) (T := N j) (input := input j) fun r => fine r ∨ r = 0
  rw [outputWeight_or fun _ ⟨_, _, spelt⟩ => spelt.ne_zero] at rest
  rw [mute_map, ← output_silence, silence_louder, worth_map]
  refine le_trans (b := .ofReal (1 - s (j + 1)) * .ofReal (weight (· = 0)) +
    .ofReal (weight fun r => ¬(fine r ∨ r = 0))) ?_ ?_
  · rw [← mean, ← mean, ← worth_mul, ← worth_add]
    refine worth_mono fun _ r _ _ => ?_
    by_cases zero : r = 0
    · rw [zero, resultOf_zero]
      simp
    by_cases isFine : fine r
    · rw [resultOf_of_says isFine.choose_spec.2]
      exact (ite_eq_left ⟨j, hj, r, rfl, isFine⟩).trans_le zero_le
    refine le_add_left (le_of_le_of_eq ?_ (ite_eq_left (not_or.2 ⟨isFine, zero⟩)).symm)
    cases resultOf r
    exacts [ENNReal.ofReal_le_one.2 (sub_le_self _ (nonneg _)), by dsimp only [Option.elim, bad]; split <;> simp]
  · rw [← ENNReal.ofReal_mul (sub_nonneg.2 (one _)),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (one _)) (outputWeight_nonneg _)) (outputWeight_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [round j hj])

open Classical in
/-- For every `n`, let `s j ∈ [0, 1]` be at least the probability that one of the rounds `j, …, n - 1` returns
something, in the sense of the recursion below, and let `s 0 ≤ p`. Then at no time has the program halted with a
probability above `p`. -/
theorem outputWeight_le_of_rounds {p : ℝ} (halts : ∀ j, HaltsOn A [Λ j] (input j) (N j))
    (rounds : ∀ n, ∃ s : ℕ → ℝ, s 0 ≤ p ∧ (∀ j, 0 ≤ s j ∧ s j ≤ 1) ∧
      ∀ j < n, 1 - outputWeight A [Λ j] (N j) (input j) (· = (0 : BitVec (m j))) * (1 - s (j + 1)) ≤ s j)
    {M : ℕ} (T : ℕ) (good : BitVec M → Prop) : outputWeight (silence Q) ps T l good ≤ p := by
  have pos : 0 ≤ p := have ⟨_, first, unit, _⟩ := rounds 0; (unit 0).1.trans first
  refine (ENNReal.ofReal_le_ofReal_iff pos).1 (h.silence.halts_le (fun n => ?_) T good)
  obtain ⟨s, first, unit, round⟩ := rounds n
  refine ⟨fun j => .ofReal (s j), ENNReal.ofReal_le_ofReal first, fun j hj => ?_⟩
  let weight := outputWeight (m := m j) A [Λ j] (N j) (input j)
  have mean (E : BitVec (m j) → Prop) : _ = ENNReal.ofReal (weight E) := worth_output_ite (halts j) E
  have rest := outputWeight_add_not_le (P := A) (ps := [Λ j]) (T := N j) (input := input j) (· = (0 : BitVec (m j)))
  rw [mute_map, ← output_silence, silence_louder, worth_map]
  refine le_trans (b := .ofReal (s (j + 1)) * .ofReal (weight (· = 0)) + .ofReal (weight (¬· = 0))) ?_ ?_
  · rw [← mean, ← mean, ← worth_mul, ← worth_add]
    refine worth_mono fun _ r _ _ => ?_
    by_cases zero : r = 0
    · rw [zero, resultOf_zero]
      simp
    refine le_add_left (le_of_le_of_eq ?_ (ite_eq_left zero).symm)
    cases resultOf r
    exacts [ENNReal.ofReal_le_one.2 (unit _).2, le_rfl]
  · rw [← ENNReal.ofReal_mul (unit _).1,
      ← ENNReal.ofReal_add (mul_nonneg (unit _).1 (outputWeight_nonneg _)) (outputWeight_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [round j hj])

/-- The program shows in turn what `A` executes in the rounds, if this is a matter of the events only. -/
theorem executes_of_sweeps [Withheld none Q] {B : ℕ → Behavior (Sight .empty) (Option β)}
    (executes : ∀ j, Executes .empty ⊤ [Λ j] (input j) A (B j) (m := m j) (orFailure Says))
    (blind : ∀ j l l' o, l.map (·.1) = l'.map (·.1) → B j l o → B j l' o) (w : ℕ) :
    Executes .empty ⊤ ps l (silence Q) (.inTurn fun j => (B j).framed) (m := w) fun r y => bitSize y < w →
      Says r y := by
  refine h.executes (fun j first l o idle ⟨o', shown, same⟩ => ?_) fun j => ?_
  · exact (Behavior.absorbs_framed _ first l o' idle shown).imp_right (⟨o', ·, same⟩)
  refine (Exhibits.map ((exhibits_of_executes (executes j) (blind j)).mono ?_)).anti fun _ _ => path_map.1
  rintro l r ⟨_ | y, shown, spelt⟩
  · rw [show r = 0 from spelt, resultOf_zero, Option.elim_none]
    exact shown.mono fun _ run => ⟨_, Behavior.to_framed run, rfl⟩
  · rw [resultOf_of_says spelt, Option.elim_some]
    exact ⟨y, shown.mono fun _ run => ⟨_, Behavior.to_framed run, rfl⟩, fun _ => says_of_agrees spelt⟩

end

end QL.Play
