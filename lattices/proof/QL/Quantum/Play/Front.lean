/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Self
public import QL.Host.Rounds.Marked
public import QL.Quantum.Expand.Records
public import QL.Quantum.Expand.Passed
import QL.Num.Logs.Basic
import QL.Machine.Runs.Halting
import QL.Machine.Runs.Priced
import Crypto.Machine.Paths
import Crypto.Asm.LogSound
import QL.Machine.Recorded.Alike

/-! # A program computes the level of another one and spreads its records out

It is told the number `κ` of words of `x` and a bound `s` for the number of records that follow. A first run computes
numbers from `x` and the logarithm of `s`; then `x` and each number in the records get more words, and the given program
is run on the result. It has no oracle, or it is classical and asks one. The time of the front is a sum. -/

public section

theorem QL.Expand.Fit.wider {ρ ω₀ ω : ℕ} {l : List (List ℕ)} (fit : Fit ρ ω₀ l) (le : ω₀ ≤ ω) :
    Fit ρ ω l := fun v hv =>
  ⟨(fit v hv).1, fun y hy => ((fit v hv).2 y hy).trans_le (Nat.pow_le_pow_right two_pos (by omega))⟩

namespace QL.Play

open Crypto Crypto.Asm Asm.Code Asm.Code.Reaches Machine Par Long Crypto.Comp ITree Common Tape
open Prog (Store awt awt_le_awt)

section
/-! ## The text that saves the input and spreads its records out -/

/-- `a := a + r` -/
@[expose] def plus (a r : ℕ) : Asm.Code Empty Empty := (Macro.addA a (.reg r) 0 32).body

/-- The logarithm of `s + 1` goes to register 3, the next power of two to register 2. -/
@[expose] def gauge : Asm.Code Empty Empty :=
  atom (.acopy 5 (.reg 2)) ;; atom (.aadd 5 (.lit 1)) ;; Macro.log2 3 (.reg 5) 0 6 ;; Macro.nextPow2 2 (.reg 5) 0 6

/-- The input is copied beyond the words that the first run writes: to the address in register 2, up to that in 4. -/
@[expose] def save (room : List Par) : Asm.Code Empty Empty :=
  codes room 5 ;; atom (.acopy 4 (.reg 1)) ;; Macro.mulAdd 4 (.reg 2) (.reg 5) 0 32 ;; atom (.acopy 2 (.reg 4)) ;;
    plus 2 6 ;; atom (.aset 7 (.lit 0)) ;; atom (.acopy 8 (.reg 2)) ;; moveWords skip 0 7 8 4 ;;
    atom (.acopy 4 (.reg 8))

/-- As many words as register `r` says go from the address in register 26 to that in 28. -/
@[expose] def carry (r : ℕ) : Asm.Code Empty Empty :=
  atom (.acopy 27 (.reg 26)) ;; plus 27 r ;; moveWords skip 0 26 28 27 ;; atom (.acopy 26 (.reg 27))

/-- The words of `x`, zeros, and the numbers, each followed by a gap. -/
@[expose] def spread : Asm.Code Empty Empty :=
  atom (.acopy 26 (.reg 2)) ;; atom (.acopy 28 (.reg 4)) ;; carry 1 ;; plus 28 16 ;;
    atom (.acopy 29 (.reg 2)) ;; plus 29 13 ;; whileNot (.eq (.reg 26) (.reg 29)) (carry 11 ;; plus 28 12) ;;
    atom (.acopy 29 (.reg 28)) ;; plus 29 15

/-! ## The parts -/

/-- Any register and cell. -/
abbrev free : WriteSet := inMemory .univ 0

theorem le_free {S : Set Cell} : (⟨S, 0⟩ : WriteSet) ≤ free := le_inMemory le_top le_rfl

/-- The unit of time, if addresses are at most `X` and `t` numbers are moved. -/
@[expose] def toil (X t : ℕ) : ℕ := X + 1 + (t + 1) * awt X

variable {C : Store} {X : ℕ}

private theorem le_toil (X t : ℕ) : X + 1 + awt X + t * awt X = toil X t := by
  unfold toil
  ring

private theorem copied_word {μ μ' : ℕ → Word} {d s n r : ℕ} (hr : r < n) :
    writeAt μ d (readWords μ' s n) (d + r) = μ' (s + r) := by simp [writeAt, readWords, hr]

theorem reaches_plus {a r v y : ℕ} (hv : C.aregs a = v) (hy : C.aregs r = y)
    (regs : a < 32 ∧ r < 32 ∧ r ≠ a := by decide) :
    Reaches (.addr a 0 32) (plus a r) C fun D n => D.aregs a = v + y ∧ n ≤ 4 + 6 * y := by
  have apart : ∀ s ∈ insert a (Set.Ici 32), (Operand.reg r : AOp) ≠ .reg s := by
    rintro s hs ⟨⟩
    simp at hs
    omega
  refine (Macro.reaches_addA (T := y) (N := y) regs.1 apart hv hy (.inl le_rfl) le_rfl).mono
    fun D n ⟨sum, steps⟩ => ⟨sum, steps.trans ?_⟩
  simp only [Macro.cost, Macro.addSteps]
  omega

private theorem reaches_gauge {s : ℕ} (hs : C.aregs 2 = s) (hX : nextPow2 (s + 1) ≤ X) :
    Reaches ⟨cells .univ (insert 2 (insert 3 (Set.Ici 5))) ∅, 0⟩ gauge C fun D n =>
      D.aregs 3 = (s + 1).log2 ∧ D.aregs 2 = nextPow2 (s + 1) ∧ n ≤ 70 * (X + 1 + awt X) := by
  have lt : s + 1 < nextPow2 (s + 1) := Nat.lt_log2_self
  have copy := awt_le_awt s X
  refine atom_seq (by simp) (atom_seq (by simp) (seq ?_))
  refine (Macro.reaches_log2 (T := X) (B := s + 1) (by decide) (by simp [hs]) (.inl (by omega))
    lt.le).use (by write_set) fun D n ⟨log, steps⟩ same => ?_
  refine (Macro.reaches_nextPow2 (T := X) (B := s + 1) (by decide)
    (by simpa [hs] using same.aregs 5 (by simp)) (.inl hX) le_rfl).use (by write_set)
      fun E m ⟨power, more⟩ same' => ⟨(same'.aregs 3 (by simp)).trans log, power, ?_⟩
  simp only [Atom.steps, Operand.eval_reg, hs]
  omega

private theorem reaches_save {room : List Par} {ρ : Fin 4 → ℕ} {T κ M c top : ℕ}
    (held : ∀ i : Fin 4, C.aregs (i + 1) = ρ i) (values : Values ρ T room [c, top]) (hκ : ρ 0 = κ) (hM : ρ 1 = M)
    (pos : 0 < M ∧ 0 < c) (hX : 2 * (κ + M * c) + top ≤ X) :
    Reaches ⟨cells .univ (insert 2 (Set.Ici 4)) .univ, 0⟩ (save room) C fun D n =>
      D.aregs 2 = κ + M * c + top ∧ D.aregs 4 = κ + M * c + top + (κ + M * c) ∧
      D.mem = writeAt C.mem (κ + M * c + top) (readWords C.mem 0 (κ + M * c)) ∧
      n ≤ (room.map Par.size).sum * (40 * (T + 1) ^ 3) + 60 * (X + 1 + awt X) := by
  refine seq ((reaches_codes le_rfl held values).use (by write_set) fun D n ⟨regs, steps⟩ same => ?_)
  have kept := keep le_rfl same held
  have ⟨first, second⟩ : D.aregs 1 = κ ∧ D.aregs 2 = M := ⟨(kept 0).trans hκ, (kept 1).trans hM⟩
  have ⟨width, above⟩ : D.aregs 5 = c ∧ D.aregs 6 = top := ⟨regs 0 (by simp), regs 1 (by simp)⟩
  have mem : D.mem = C.mem := funext fun v => same.mem v id
  have factors : M ≤ M * c ∧ c ≤ M * c := ⟨Nat.le_mul_of_pos_right _ pos.2, Nat.le_mul_of_pos_left _ pos.1⟩
  refine atom_seq (by simp) (seq ((Macro.reaches_mulAdd (T := X) (N := X) (A := κ) (B := M) (K := c) (by decide)
    (by simp; omega) (by simp; omega) (by simp [first]) (by simp [second]) (by simp [width]) (.inl (by omega))
    (.inl (by omega)) (.inl (by omega)) (by omega)).use (by write_set) fun D₁ n₁ ⟨stop, steps₁⟩ same₁ => ?_))
  have base : κ ≤ κ + M * c := Nat.le_add_right ..
  generalize κ + M * c = B at *
  refine atom_seq (by simp) (seq ((reaches_plus (v := B) (y := top) (by simp [stop])
    (by simpa [above] using same₁.aregs 6 (by simp))).use (by write_set) fun D₂ n₂ ⟨far, steps₂⟩ same₂ => ?_))
  have stop₂ : D₂.aregs 4 = B := by simpa [stop] using same₂.aregs 4 (by simp)
  have mem₂ : D₂.mem = C.mem :=
    funext fun v => (same₂.mem v (by simp)).trans ((same₁.mem v (by simp)).trans (congrFun mem v))
  refine atom_seq (by simp) (atom_seq (by simp) (seq ((reaches_copyWords (s := 0) (d := B + top) (n := B) (by simp)
    (by simp [far]) (by simp [stop₂]) (by omega)).use (by write_set)
      fun D₃ n₃ ⟨last, moved, steps₃⟩ same₃ => .atom (by simp) ⟨?_, by simp [last], by simp [moved, mem₂], ?_⟩)))
  · simpa [far] using same₃.aregs 2 (by simp)
  · have input := awt_le_awt κ X
    have stop' := awt_le_awt B X
    have target := awt_le_awt (B + top) X
    have beyond := awt_le_awt (B + top + B) X
    have words : min X X / 2 ^ 64 ≤ X := by omega
    simp [first, stop, far, last]
    omega

/-- The words go to cells above those that are read. -/
theorem reaches_carry {r s d n : ℕ} (hs : C.aregs 26 = s) (hd : C.aregs 28 = d) (hn : C.aregs r = n)
    (apart : s + n ≤ d) (hX : d ≤ X) (reg : r < 26 := by decide) :
    Reaches ⟨cells .univ (Set.Ici 26 \ {29}) .univ, 0⟩ (carry r) C fun D m => D.aregs 26 = s + n ∧ D.aregs 28 = d + n ∧
      D.mem = writeAt C.mem d (readWords C.mem s n) ∧ m ≤ 12 * n + 2 * awt X + 7 := by
  refine atom_seq (by simp) (seq ((reaches_plus (v := s) (y := n) (by simp [hs]) (by simp [hn, show r ≠ 27 by omega])
    (by omega)).use (by write_set) fun D m ⟨stop, steps⟩ same => ?_))
  have mem : D.mem = C.mem := funext fun v => same.mem v (by simp)
  refine seq ((reaches_copyWords (s := s) (d := d) (n := n) (by simpa [hs] using same.aregs 26 (by simp))
    (by simpa [hd] using same.aregs 28 (by simp)) stop (.inr apart)).use
      (by write_set) fun E k ⟨last, moved, more⟩ same' => ?_)
  have stop' : E.aregs 27 = s + n := (same'.aregs 27 (by simp)).trans stop
  refine .atom (by simp) ⟨by simp [stop'], by simp [last], by simp [moved, mem], ?_⟩
  have := awt_le_awt s X
  have := awt_le_awt (s + n) X
  simp [hs, stop']
  omega

/-- The words `wide` hold the `t` numbers of `narrow`, each of `ω₀` words followed by `gap` zeros. -/
@[expose] def Spreads (t ω₀ gap : ℕ) (narrow wide : ℕ → Word) : Prop :=
  ∀ i < t, ∀ r < ω₀ + gap, wide (i * (ω₀ + gap) + r) = if r < ω₀ then narrow (i * ω₀ + r) else 0

section
variable {t ω₀ gap S D₀ : ℕ} {μ wide : ℕ → Word}

/-- After `i` numbers. -/
private structure Spread (C : Store) (μ wide : ℕ → Word) (ω₀ gap S D₀ i : ℕ) (D : Store) : Prop where
  source : D.aregs 26 = S + i * ω₀
  target : D.aregs 28 = D₀ + i * (ω₀ + gap)
  kept : ∀ r, r < 26 ∨ r = 29 → D.aregs r = C.aregs r
  mem : ∀ v, D.mem v = if D₀ ≤ v ∧ v < D₀ + i * (ω₀ + gap) then wide (v - D₀) else μ v

private theorem Spread.next {i : ℕ} {D : Store} (h : Spread C μ wide ω₀ gap S D₀ i D) (hi : i < t)
    (spreads : Spreads t ω₀ gap (fun v => μ (S + v)) wide) (words : C.aregs 11 = ω₀) (zeros : C.aregs 12 = gap)
    (apart : S + t * ω₀ ≤ D₀) (blank : ∀ v, D₀ ≤ v → μ v = 0) (hX : D₀ + t * (ω₀ + gap) ≤ X) :
    Reaches free (carry 11 ;; plus 28 12) D fun E m => Spread C μ wide ω₀ gap S D₀ (i + 1) E ∧
      m ≤ 12 * (ω₀ + gap) + 2 * awt X + 11 := by
  have read : (i + 1) * ω₀ ≤ t * ω₀ := Nat.mul_le_mul_right _ hi
  have written : (i + 1) * (ω₀ + gap) ≤ t * (ω₀ + gap) := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at read written
  refine seq ((reaches_carry (X := X) h.source h.target ((h.kept 11 (by simp)).trans words) (by omega) (by omega)).use
    (by write_set) fun E m ⟨source, goal, mem, steps⟩ same => ?_)
  refine (reaches_plus goal ((same.aregs 12 (by simp)).trans ((h.kept 12 (by simp)).trans zeros))).use (by write_set)
    fun E' m' ⟨goal', more⟩ same' => ⟨⟨?_, ?_, fun r hr => ?_, fun v => ?_⟩, by omega⟩
  · rw [same'.aregs 26 (by simp), source, Nat.succ_mul, Nat.add_assoc]
  · rw [goal', Nat.succ_mul]
    omega
  · rw [same'.aregs r (by simp; omega), same.aregs r (by simp; omega), h.kept r hr]
  rw [same'.mem v (by simp), mem, Nat.succ_mul]
  by_cases here : D₀ + i * (ω₀ + gap) ≤ v ∧ v < D₀ + i * (ω₀ + gap) + (ω₀ + gap)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le here.1
    rw [ite_eq_left (by omega), show D₀ + i * (ω₀ + gap) + r - D₀ = i * (ω₀ + gap) + r by omega,
      spreads i hi r (by omega)]
    split
    · next low => rw [copied_word low, h.mem, ite_eq_right (by omega), Nat.add_assoc]
    · rw [writeAt_outside _ _ _ (by simp [readWords]; omega), h.mem, ite_eq_right (by omega), blank _ (by omega)]
  · rw [writeAt_outside _ _ _ (by simp [readWords]; omega), h.mem]
    exact if_congr (by omega) rfl rfl

end

private theorem reaches_spread {κ pad t ω₀ gap V S D₀ : ℕ} {wide : ℕ → Word}
    (regs : C.aregs 1 = κ ∧ C.aregs 2 = S ∧ C.aregs 4 = D₀)
    (told : C.aregs 11 = ω₀ ∧ C.aregs 12 = gap ∧ C.aregs 13 = κ + t * ω₀ ∧ C.aregs 15 = V ∧ C.aregs 16 = pad)
    (pos : 0 < ω₀)
    (spreads : Spreads t ω₀ gap (fun v => C.mem (S + κ + v)) wide) (apart : S + κ + t * ω₀ ≤ D₀)
    (blank : ∀ v, D₀ ≤ v → C.mem v = 0) (hX : D₀ + κ + pad + t * (ω₀ + gap) + V ≤ X) :
    Reaches free spread C fun D n => (∀ r < 26, D.aregs r = C.aregs r) ∧
      D.aregs 28 = D₀ + (κ + pad + t * (ω₀ + gap)) ∧
      D.aregs 29 = D₀ + (κ + pad + t * (ω₀ + gap)) + V ∧ n ≤ 80 * toil X t ∧
      readWords D.mem D₀ (κ + pad + t * (ω₀ + gap)) =
        readWords C.mem S κ ++ .replicate pad 0 ++ (List.range (t * (ω₀ + gap))).map wide := by
  refine atom_seq (by simp) (atom_seq (by simp) (seq ((reaches_carry (X := X) (s := S) (d := D₀) (n := κ)
    (by simp [regs]) (by simp [regs]) (by simp [regs]) (by omega) (by omega)).use (by write_set)
      fun D' n' ⟨source', goal', mem', steps'⟩ same' => seq ?_)))
  have kept' r (hr : r < 26) : D'.aregs r = C.aregs r := by
    simpa [show r ≠ 26 by omega, show r ≠ 28 by omega] using same'.aregs r (by simp; omega)
  refine (reaches_plus goal' ((kept' 16 (by decide)).trans told.2.2.2.2)).use (by write_set)
    fun D₁ n₁ ⟨goal, steps₁⟩ same₁ => atom_seq (by simp) (seq ?_)
  have kept r (hr : r < 26) : D₁.aregs r = C.aregs r := (same₁.aregs r (by simp; omega)).trans (kept' r hr)
  have source : D₁.aregs 26 = S + κ := (same₁.aregs 26 (by simp)).trans source'
  have mem : D₁.mem = writeAt C.mem D₀ (readWords C.mem S κ) := (funext fun v => same₁.mem v (by simp)).trans mem'
  refine (reaches_plus (v := S) (y := κ + t * ω₀) (by simp [kept, regs]) (by simp [kept, told])).use (by write_set)
    fun D₂ n₂ ⟨stop, steps₂⟩ same₂ => seq ?_
  have kept₂ r (hr : r < 29) : D₂.aregs r = D₁.aregs r := by
    simpa [show r ≠ 29 by omega] using same₂.aregs r (by simp; omega)
  have mem₂ : D₂.mem = writeAt C.mem D₀ (readWords C.mem S κ) := (funext fun v => same₂.mem v (by simp)).trans mem
  have outside v (hv : v < D₀ ∨ D₀ + κ ≤ v) : D₂.mem v = C.mem v :=
    mem₂ ▸ writeAt_outside _ _ _ (by simpa [readWords] using hv)
  have held r (hr : r < 26) : D₂.aregs r = C.aregs r := (kept₂ r (by omega)).trans (kept r hr)
  have read i (hi : i < t) : i * ω₀ + ω₀ ≤ t * ω₀ := Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hi
  refine whileNot (fun i D n => Spread D₂ D₂.mem wide ω₀ gap (S + κ) (D₀ + κ + pad) i D ∧
    n ≤ i * (12 * (ω₀ + gap) + 2 * awt X + 13)) t ⟨⟨?_, ?_, fun _ _ => rfl, fun v => ?_⟩, by simp⟩ ?_ ?_
  · simpa using (kept₂ 26 (by decide)).trans source
  · simpa using (kept₂ 28 (by decide)).trans goal
  · rw [ite_eq_right (by omega)]
  · rintro i hi D n ⟨h, steps⟩
    have := read i hi
    refine ⟨by simp [h.source, h.kept 29 (.inr rfl), stop]; omega, (h.next (X := X) hi (fun j hj r hr => ?_)
      ((held 11 (by decide)).trans told.1) ((held 12 (by decide)).trans told.2.1) (by omega)
      (fun v hv => (outside v (by omega)).trans (blank v (by omega))) (by omega)).mono fun E m ⟨h', more⟩ => ⟨h', ?_⟩⟩
    · rw [spreads j hj r hr]
      have := read j hj
      exact ite_congr rfl (fun _ => (outside _ (by omega)).symm) fun _ => rfl
    · simp only [Test.size, Nat.succ_mul i]
      omega
  rintro D n ⟨h, steps⟩
  refine ⟨by simp [h.source, h.kept 29 (.inr rfl), stop, Nat.add_assoc], atom_seq (by simp) ?_⟩
  refine (reaches_plus (v := D₀ + κ + pad + t * (ω₀ + gap)) (y := V) (by simp [h.target])
    (by simp [h.kept, held, told])).use (by write_set)
      fun E m ⟨cell, more⟩ same => ⟨fun r hr => ?_, ?_, by omega, ?_, ?_⟩
  · simpa [show r ≠ 29 by omega, h.kept r (.inl hr), held r hr] using same.aregs r (by simp; omega)
  · simpa [h.target, Nat.add_assoc] using same.aregs 28 (by simp)
  · have := awt_le_awt S X
    have := awt_le_awt D₀ X
    have := awt_le_awt (D₀ + κ + pad + t * (ω₀ + gap)) X
    have count : t ≤ t * (ω₀ + gap) := Nat.le_mul_of_pos_right _ (by omega)
    have narrow : t * ω₀ ≤ t * (ω₀ + gap) := Nat.mul_le_mul_left _ (by omega)
    have rounds : t * (12 * (ω₀ + gap) + 2 * awt X + 13) = 12 * (t * (ω₀ + gap)) + 2 * (t * awt X) + 13 * t := by ring
    simp [regs, kept, h.target, ← le_toil]
    linarith [Nat.zero_le (t * gap), Nat.zero_le (t * ω₀), Nat.zero_le (t * awt X)]
  · have mem' v : E.mem v = D.mem v := same.mem v (by simp)
    refine List.ext_getElem (by simp [readWords]; omega) fun v hv _ => ?_
    simp only [readWords, List.length_map, List.length_range] at hv
    simp only [readWords, List.getElem_map, List.getElem_range, mem', h.mem, List.getElem_append, List.length_append,
      List.length_map, List.length_range, List.length_replicate, List.getElem_replicate]
    split_ifs with here first low low <;> try omega
    · exact congrArg wide (by omega)
    · rw [mem₂, copied_word ‹v < κ›]
    · exact (outside _ (by omega)).trans (blank _ (by omega))

end

/-! ## The front of a program without oracle -/

section

/-- The text that lays the input out. The expressions `room` give the words of a record and the end of what `first`
writes. -/
@[expose] def laying (room : List Par) (first : Asm.Code (Adjoin Empty) Empty) : Asm.Code (Adjoin Empty) Empty :=
  (gauge ;; save room).lift ;; first ;; spread.lift

/-- The text in front of `A`, the call of `A`, and the pointer to its result. -/
@[expose] def fronted (room : List Par) (first A : Asm.Code (Adjoin Empty) Empty) : Asm.Code (Adjoin Empty) Empty :=
  laying room first ;; A ;; atom (.acopy 0 (.reg 28))

variable {X : ℕ}

private theorem avoids_laying {q names room} {first : Asm.Code (Adjoin Empty) Empty} (h : first.Avoids q names) :
    (laying room first).Avoids q names :=
  ⟨avoids_lift.2 ⟨avoids_of_hostFree rfl, avoids_codes .., avoids_of_hostFree rfl⟩, h,
    avoids_lift.2 (avoids_of_hostFree rfl)⟩

open Crypto.Lang in
private theorem overhead_laying (room : List Par) (first : Asm.Code (Adjoin Empty) Empty) :
    (laying room first).overhead ≤ (room.map Par.size).sum * 100 + 1500 + first.overhead := by
  have gauged : (gauge.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 500 := of_decide_eq_true (by kernel_rfl)
  have saved : ((save room).lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ (room.map Par.size).sum * 100 + 500 :=
    (overhead_seq_le ..).trans (Nat.add_le_add (overhead_codes ..) (of_decide_eq_true (by kernel_rfl)))
  have head : ((gauge ;; save room).lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ _ :=
    (overhead_seq_le ..).trans (Nat.add_le_add gauged saved)
  have moved : (spread.lift : Asm.Code (Adjoin Empty) Empty).overhead ≤ 500 := of_decide_eq_true (by kernel_rfl)
  have tail := overhead_seq_le first spread.lift
  refine (overhead_seq_le ..).trans ?_
  generalize (spread.lift : Asm.Code (Adjoin Empty) Empty).overhead = last at moved tail
  omega

open Crypto.Lang in
private theorem overhead_fronted (room : List Par) (first : Asm.Code (Adjoin Empty) Empty)
    (A : Prog (Adjoin Empty) Empty) : (fronted room first (callMarked A (.reg 4) 14 15 10 29)).overhead ≤
      (room.map Par.size).sum * 100 + 1600 + first.overhead + A.length := by
  have empty : (callMarked .nil (.reg 4) 14 15 10 29).overhead ≤ 50 := of_decide_eq_true (by kernel_rfl)
  have call := (overhead_host A).trans_le (Nat.add_le_add_right empty _)
  have pointer : (atom (.acopy 0 (.reg 28)) : Asm.Code (Adjoin Empty) Empty).overhead ≤ 50 :=
    of_decide_eq_true (by kernel_rfl)
  have rest := (overhead_seq_le ..).trans (Nat.add_le_add call pointer)
  exact (overhead_seq_le ..).trans ((Nat.add_le_add (overhead_laying room first) rest).trans (by omega))

/-- The result of the guest was copied to the address in register `r`, to which the last instruction points. -/
theorem result_pointed {F G E : Store} {r d V : ℕ} (store : G.forget = F.forget) (pointer : E.aregs r = d) :
    F.result (64 * V) =
      ((Atom.acopy 0 (.reg r)).act (E.write d (readWords G.mem (G.aregs 0) V))).result (64 * V) := by
  rw [Store.result, Store.result, ← show G.mem = F.mem from congrArg (·.mem) store,
    ← show G.aregs 0 = F.aregs 0 from congrArg (·.aregs 0) store]
  simp only [Atom.act, Operand.eval_reg, Store.write, Store.setAddr, Function.update_self, pointer,
    ← Prog.toWords_readBits_words]
  exact (readBits_writeAt ..).symm

theorem getD_append_copied (input : List Word) {l : List Word} {n : ℕ} (short : l.length ≤ n) (v : ℕ) :
    (input ++ copied n l).getD v 0 = (input ++ l).getD v 0 := by
  rcases lt_or_ge v input.length with early | late
  · rw [List.getD_append _ _ _ _ early, List.getD_append _ _ _ _ early]
  rw [List.getD_append_right _ _ _ _ late, List.getD_append_right _ _ _ _ late]
  rcases lt_or_ge (v - input.length) n with inside | outside
  · simp [inside]
  · rw [List.getD_eq_default _ _ (by simpa using outside), List.getD_eq_default _ _ (by omega)]

/-- The zeros that fill the records up make no difference. -/
private theorem start_laid {Λ n : ℕ} (input : List Word) {wide : List Word} (short : wide.length ≤ n) :
    (Store.start [Λ] (input ++ (List.range n).map (wide.getD · 0))).forget =
      (Store.start [Λ] (input ++ wide)).forget :=
  congrArg _ (Expand.start_of_getD (getD_append_copied input short) _)

/-! ## The run -/

/-- The numbers `κ` and `s` are in the registers 1 and 2, and the memory holds `l`. -/
structure Opens (κ s : ℕ) (l : List Word) (C : Store) : Prop where
  words : C.aregs 1 = κ
  records : C.aregs 2 = s
  mem : ∀ v, C.mem v = l.getD v 0

private theorem opens_start (κ s : ℕ) (l : List Word) : Opens κ s l (.start [κ, s] l) :=
  ⟨aregs_start [κ, s] l 0, aregs_start [κ, s] l 1, fun _ => rfl⟩

/-- The code `first`, which knows `κ` and `j`, puts the numbers `xs` into the registers from 10 on. It reads and writes
below `top` and keeps the registers of the parameters. -/
@[expose] def Tells (first : Asm.Code (Adjoin Empty) Empty) (κ j top N : ℕ) (input : List Word) (xs : List ℕ) : Prop :=
  ∀ (C : Store) (ρ : Fin 4 → ℕ), (∀ i : Fin 4, C.aregs (i + 1) = ρ i) → ρ 0 = κ → ρ 2 = j →
    (∀ v < top, C.mem v = input.getD v 0) → first.Runs Θ₁ 0 ⊤ 0 C (.done ()) fun _ D m =>
      ((∀ f < 16, D.aregs (10 + f) = xs.getD f 0) ∧ (∀ i : Fin 4, D.aregs (i + 1) = ρ i) ∧
        ∀ v, top ≤ v → D.mem v = C.mem v) ∧ first.overhead + m ≤ N

/-- The sizes: `pad` zeros follow `x`, and `t` numbers of `ω₀` words get `gap` more words each; `c` words are enough for
a record; all addresses are at most `X`. -/
structure Sized (κ pad s c top t ω₀ gap V Λ X : ℕ) (narrow wide : List Word) : Prop where
  pos : 0 < ω₀ ∧ 0 < c
  room : t * ω₀ ≤ nextPow2 (s + 1) * c
  short : narrow.length ≤ t * ω₀ ∧ wide.length ≤ t * (ω₀ + gap)
  spreads : Spreads t ω₀ gap (narrow.getD · 0) (wide.getD · 0)
  small : 2 * (κ + nextPow2 (s + 1) * c) + top + κ + pad + t * (ω₀ + gap) + V ≤ X ∧ Λ ≤ X

section
variable {room : List Par} {first : Asm.Code (Adjoin Empty) Empty} {κ pad s c top t ω₀ gap V Λ T N₁ : ℕ}
  {input narrow wide : List Word} {more : List ℕ} {C : Store} (len : input.length = κ)
  (sized : Sized κ pad s c top t ω₀ gap V Λ X narrow wide)
  (values : ∀ ρ : Fin 4 → ℕ, ρ 0 = κ → ρ 2 = (s + 1).log2 → Values ρ T room [c, top])
  (tells : Tells first κ (s + 1).log2 top N₁ (input ++ narrow)
    ([Λ, ω₀, gap, κ + t * ω₀, κ + pad + t * (ω₀ + gap), V, pad] ++ more))
include len sized values

/-- The input is saved. -/
private theorem reaches_saved (opens : Opens κ s (input ++ narrow) C) : let B := κ + nextPow2 (s + 1) * c
    Reaches free (gauge ;; save room) C fun D n =>
      (D.aregs 1 = κ ∧ D.aregs 2 = B + top ∧ D.aregs 3 = (s + 1).log2 ∧ D.aregs 4 = B + top + B) ∧
      (∀ v < top, D.mem v = (input ++ narrow).getD v 0) ∧ (∀ v < B, D.mem (B + top + v) = (input ++ narrow).getD v 0) ∧
      (∀ v, B + top + B ≤ v → D.mem v = 0) ∧
      n ≤ (room.map Par.size).sum * (40 * (T + 1) ^ 3) + 130 * toil X t := by
  intro B
  obtain ⟨pos, room', short, -, small, -⟩ := sized
  have power : 0 < nextPow2 (s + 1) := Nat.two_pow_pos _
  have le : nextPow2 (s + 1) ≤ nextPow2 (s + 1) * c := Nat.le_mul_of_pos_right _ pos.2
  refine seq ((reaches_gauge (X := X) (s := s) opens.records (by omega)).use
    le_free fun D n ⟨log, next, steps⟩ same => ?_)
  have first : D.aregs 1 = κ := (same.aregs 1 (by simp)).trans opens.words
  have mem v : D.mem v = (input ++ narrow).getD v 0 := (same.mem v id).trans (opens.mem v)
  refine (reaches_save (X := X) (fun _ => rfl) (values _ first log) first next ⟨power, pos.2⟩ (by omega)).use
    le_free fun E m ⟨far, base, moved, more⟩ same' =>
      ⟨⟨(same'.aregs 1 (by simp)).trans first, far, (same'.aregs 3 (by simp)).trans log, base⟩,
        fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · rw [moved, writeAt_outside _ _ _ (.inl (by omega)), mem]
  · rw [moved, copied_word hv, mem, Nat.zero_add]
  · rw [moved, writeAt_outside _ _ _ (.inr (by simpa [readWords] using hv)), mem,
      List.getD_eq_default _ _ (by simp only [List.length_append]; omega)]
  · rw [← le_toil]
    omega

include tells

/-- The input of the given program is laid out. -/
private theorem runs_laying (opens : Opens κ s (input ++ narrow) C) : let ℓ := κ + pad + t * (ω₀ + gap)
    (laying room first).Runs Θ₁ 0 ⊤ 0 C (.done ()) fun _ D n => ∃ v,
      (D.aregs 4 = v ∧ D.aregs 14 = ℓ ∧ D.aregs 15 = V ∧ D.aregs 10 = Λ) ∧ v + ℓ + V ≤ X ∧
      (∀ f < 9, D.aregs (17 + f) = more.getD f 0) ∧ (D.aregs 28 = v + ℓ ∧ D.aregs 29 = v + ℓ + V) ∧
      readWords D.mem v ℓ = input ++ .replicate pad 0 ++ (List.range (t * (ω₀ + gap))).map (wide.getD · 0) ∧
      first.overhead + n ≤ N₁ + (room.map Par.size).sum * (40 * (T + 1) ^ 3) + 210 * toil X t := by
  obtain ⟨D, n, saved, ⟨first', far, log, base⟩, low, copy, blank, steps⟩ := reaches_saved len sized values opens
  obtain ⟨pos, room', short, spreads, small, -⟩ := sized
  refine .seq_pure (saved.runs le_top (.seq_pure ((tells D _ (fun _ => rfl) first' log low).mono ?_)))
  rintro _ E m ⟨⟨numbers, kept, mem⟩, more⟩
  generalize nextPow2 (s + 1) * c = Y at *
  have copy' v (hv : v < κ + Y) : E.mem (κ + Y + top + v) = (input ++ narrow).getD v 0 :=
    (mem _ (by omega)).trans (copy v hv)
  obtain ⟨F, k, laid, same, target, cell, rounds, words⟩ := reaches_spread (C := E) (X := X) (V := V) (t := t)
    (ω₀ := ω₀) (gap := gap) (κ := κ) (pad := pad) (wide := (wide.getD · 0))
    ⟨(kept 0).trans first', (kept 1).trans far, (kept 3).trans base⟩
    ⟨numbers 1 (by decide), numbers 2 (by decide), numbers 3 (by decide), numbers 5 (by decide), numbers 6 (by decide)⟩
    pos.1
    (fun i hi r hr => (spreads i hi r hr).trans (ite_congr rfl (fun low => by
      have : i * ω₀ + ω₀ ≤ t * ω₀ := Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hi
      beta_reduce
      rw [Nat.add_assoc _ κ, copy' _ (by omega), ← len, List.getD_append_right _ _ _ _ (by omega),
        Nat.add_sub_cancel_left])
      fun _ => rfl)) (by omega) (fun v hv => (mem v (by omega)).trans (blank v hv)) (by omega)
  have given : readWords E.mem (κ + Y + top) κ = input := List.ext_getElem (by simp [readWords, len]) fun v hv _ => by
    have lt : v < input.length := ‹_›
    simp [readWords, copy' v (by omega), List.getElem?_append_left lt, lt]
  exact laid.runs le_top ⟨_, ⟨(same 4 (by decide)).trans ((kept 3).trans base),
      (same 14 (by decide)).trans (numbers 4 (by decide)), (same 15 (by decide)).trans (numbers 5 (by decide)),
      (same 10 (by decide)).trans (numbers 0 (by decide))⟩, by omega,
    fun f hf => (same _ (by omega)).trans ((congrArg _ (by omega)).trans (numbers (f + 7) (by omega))),
    ⟨target, cell⟩, given ▸ words, by omega⟩

theorem runs_fronted {A : Prog (Adjoin Empty) Empty} {N f : ℕ} (opens : Opens κ s (input ++ narrow) C)
    (guest : (A.tree Θ₁ 0 0 (.start [Λ] (input ++ .replicate pad 0 ++ wide)) f).All fun _ r =>
      A.length + r.2.steps ≤ N) :
    (fronted room first (callMarked A (.reg 4) 14 15 10 29)).Runs Θ₁ 0 ⊤ 0 C
      (A.output Θ₁ [Λ] 0 f (input ++ .replicate pad 0 ++ wide) (64 * V)) fun y D k => y = D.result _ ∧
        (fronted room first (callMarked A (.reg 4) 14 15 10 29)).overhead + k ≤ 3 * N + N₁ +
          (room.map Par.size).sum * (140 * (T + 1) ^ 3) + 3000 * toil X t := by
  refine .seq_pure ((runs_laying len sized values tells opens).mono ?_)
  rintro _ D n ⟨D₀, ⟨base, inWords, out, told⟩, within, -, ⟨result, cell⟩, words, steps⟩
  let u := A.tree Θ₁ 0 0 (.start [Λ] (input ++ .replicate pad 0 ++ wide)) f
  have padded := words ▸ start_laid (Λ := Λ) (input ++ List.replicate pad 0) sized.short.2
  have run : A.Runs Θ₁ 0 0 (.start [Λ] (readWords D.mem D₀ (κ + pad + t * (ω₀ + gap)))) u fun r G κ =>
      (G.forget = r.1.forget ∧ A.length ≤ N) ∧ κ.steps ≤ N - A.length := by
    refine ((Prog.runs_tree guest.total).of_forget_eq padded).of_path ?_
    rintro _ _ _ κ path ⟨_, κ', rfl, same, steps⟩
    have time : A.length + κ'.steps ≤ N := guest.path path
    exact ⟨κ, le_rfl, ⟨same, by omega⟩, by omega⟩
  have call := runs_marked (b := .reg 4) base inWords out told cell run within
  refine .congr (.map (f := fun r : Store × Cost => r.1.result (64 * V)) (.seq_done (call.mono ?_)))
    (by simp [Prog.output, u])
  rintro r _ k ⟨⟨G, E, ⟨store, text⟩, same, rfl⟩, cost⟩
  have pointer : E.aregs 28 = D₀ + (κ + pad + t * (ω₀ + gap)) := (same.aregs 28 id).trans result
  refine .atom trivial ⟨?_, ?_⟩
  · exact result_pointed store pointer
  · have whole := overhead_fronted room first A
    have address := awt_le_awt (D₀ + (κ + pad + t * (ω₀ + gap))) X
    have cube : (room.map Par.size).sum * 100 ≤ (room.map Par.size).sum * (100 * (T + 1) ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
    have unit := le_toil X t
    have level := sized.small.2
    simp only [Atom.steps, Operand.eval_reg, Store.write, pointer, mul_left_comm (List.sum _)] at *
    omega

/-- The program has the qubits and the outputs of `A` on the input that is laid out, and executes what `A` executes. -/
theorem within_fronted {A : Prog Empty Empty} {N : ℕ} {q : ℝ} {Φ : ((BitVec (64 * V) → Prop) → ℝ) → Prop}
    (own : first.HandsNone) (bound : s ≤ X) (h : Within A [Λ] (input ++ .replicate pad 0 ++ wide) N q Φ) :
    let P := silence (fronted room first (callMarked (louder A) (.reg 4) 14 15 10 29)).assemble
    Within P [κ, s] (input ++ narrow) (6 * N + N₁ + (room.map Par.size).sum * (140 * (T + 1) ^ 3) +
      3004 * toil X t : ℕ) q Φ ∧
    ∀ {α fair} {B : Behavior (Sight .empty) α} {spells : BitVec (64 * V) → α → Prop},
      Executes .empty fair [Λ] (input ++ .replicate pad 0 ++ wide) A B spells →
        Executes .empty fair [κ, s] (input ++ narrow) P B spells := by
  obtain ⟨qubits, T', time, halts, law⟩ := h
  have guest := ends_louder halts
  have run := runs_assemble (Q := fun y D => y = D.result _) (decode_start (by simp) _)
    (runs_fronted len sized values tells (opens_start ..) guest)
  refine ⟨?_, fun executes => ?_⟩
  · have silent := runs_silence run
    have told : ([κ, s].map Prog.wt).sum ≤ 4 * (X + 1) :=
      Informed.words_le ⟨by simp, by have := sized.small.1; simp; omega⟩
    have unit := le_toil X t
    have later : T' ≤ N := Nat.cast_le.1 time
    rw [← length_silence, ← output_silence, silence_louder] at silent
    exact within_of_last told (silent.mono fun _ _ _ h => ⟨h.1, h.2.trans (Nat.le_sub_of_add_le (by omega))⟩) (by omega)
      qubits halts law le_rfl
  · have : Withheld none (fronted room first (callMarked (louder A) (.reg 4) 14 15 10 29)).assemble :=
      .assemble ⟨avoids_laying (own.mono id le_top), avoids_markedSite nofun, trivial⟩
    refine (executes.of_output_after (t := .done ()) guest.total trivial (.done _) fun _ => run.output_eq).mono ?_
    rintro _ o r ⟨l₁, l, rfl, none, shown⟩ spelt
    obtain rfl := List.map_eq_nil_iff.1 none
    exact ⟨o, Behavior.to_loose shown, spelt⟩

end

/-! ## The first run is one of the tree machine -/

/-- The level of the first run, from which `κ` and the logarithm are read off. -/
@[expose] def level : Par := (par 0).join (par 2)

/-- A bound for the number of words of a record of `ρ` numbers. -/
@[expose] def span (ρ e : ℕ) : Par := (num ρ).mul ((par 2).add (num (e + 1)))

/-- The data: the numbers of a record, the further words of a number, the code and the rounds of the first run. -/
structure Herald : Type where
  (ρ e : ℕ)
  first : BinaryTree
  a : ℕ × ℕ

namespace Herald

variable (F : Herald)

/-- The first run. -/
@[expose] def run : Long.Front := ⟨level, F.first, F.a⟩

/-- The words of a record and the end of the result of the first run. -/
@[expose] def room : List Par := [span F.ρ F.e, level.add F.run.rounds]

/-- The program that prepares the level and the input of `A` and runs it. -/
@[expose] def before (A : Prog Empty Empty) : Prog Empty Empty :=
  silence (fronted F.room (F.run.before Slots.horner.lift) (callMarked (louder A) (.reg 4) 14 15 10 29)).assemble

/-- The number in which the first run is polynomial. -/
@[expose] def unit (κ j : ℕ) : ℕ :=
  (F.run.size + F.ρ + F.e) * (roundsAt F.a (join κ j) * (join κ j + 2))

open Crypto.Lang in
/-- The first run is classical and hands no name on. -/
private theorem avoids_first : (F.run.before Slots.horner.lift).Avoids True ⊤ :=
  F.run.avoids_before (avoids_lift.2 (avoids_of_hostFree (by kernel_rfl)))

variable {F} {κ j Y : ℕ}

theorem le_unit (h : F.unit κ j ≤ Y) : let k := join κ j
    F.run.size + F.ρ + F.e ≤ Y ∧ roundsAt F.a k * (k + 2) ≤ Y ∧ k + 2 ≤ Y := by
  intro k
  have rounds : 0 < roundsAt F.a k := by unfold roundsAt; positivity
  have size : 0 < F.run.size + F.ρ + F.e := Nat.add_pos_left (Nat.add_pos_left (Nat.succ_pos _) _) _
  have work : roundsAt F.a k * (k + 2) ≤ Y := (Nat.le_mul_of_pos_left _ size).trans h
  exact ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans h, work, (Nat.le_mul_of_pos_left _ rounds).trans work⟩

private theorem below_level {ρ : Fin 4 → ℕ} (hκ : ρ 0 = κ) (hj : ρ 2 = j) :
    level.eval ρ = join κ j ∧ level.Below ρ (join κ j) := by
  have parts := add_le_join κ j
  refine ⟨by simp [level, Par.eval, hκ, hj], .join ?_ ?_ (by simp [Par.eval, hκ, hj])⟩ <;>
    simp only [Par.Below, hκ, hj] <;> omega

/-- The end of what the first run writes depends on `κ` and `j` only. -/
private theorem exists_top (h : F.unit κ j ≤ Y) : ∃ R ≤ 19 * Y, ∀ ρ : Fin 4 → ℕ, ρ 0 = κ → ρ 2 = j →
    F.run.rounds.eval ρ = R ∧ Values ρ (20 * Y + 2 * Y * Y) F.room
      [F.ρ * (j + (F.e + 1)), join κ j + R] := by
  obtain ⟨size, work, small⟩ := le_unit h
  have parts := add_le_join κ j
  obtain ⟨i, power, -, le⟩ := F.run.exists_pow (ρ := ![κ, 0, j, 0]) (k := join κ j) (below_level rfl rfl).1
  have text : textSize F.first < F.run.size := by
    change _ < textSize F.first + _ + _ + _ + _
    omega
  refine ⟨2 ^ i + (join κ j), le_trans (Nat.add_le_add_right le _) ?_, fun ρ hκ hj => ?_⟩
  · change 2 * (roundsAt F.a _ * _ + (3 * textSize F.first + 5)) + _ ≤ _
    omega
  obtain ⟨eval, below⟩ := below_level hκ hj
  have rounds : F.run.rounds.eval ρ = 2 ^ i + (join κ j) := by
    rw [← power]
    simp [Long.Front.rounds, Long.Front.pow, run, level, Par.eval, hκ, hj]
  have few : 2 ^ i ≤ 18 * Y := le.trans (by change 2 * (roundsAt F.a _ * _ + (3 * textSize F.first + 5)) ≤ _; omega)
  have words : F.ρ * (j + (F.e + 1)) ≤ 2 * Y * Y := by nlinarith
  refine ⟨rounds, .cons ⟨by simp [span, Par.eval, hj], below_num (by omega) (by omega),
    ⟨by simp [Par.Below, hj]; omega, below_num (by omega) (by omega), by simp [Par.eval, hj]; omega⟩,
      by simp [Par.eval, hj]; omega⟩ (.cons ⟨congrArg₂ (· + ·) eval rounds, below.mono (by omega),
        Par.Below.wide (below.mono (by omega)) (rounds.le.trans (by omega)), by rw [eval, rounds]; omega⟩ .nil)⟩

private theorem size_room : (F.room.map Par.size).sum ≤ 60 * (F.run.size + F.ρ + F.e) := by
  have digits (x : ℕ) : x.size ≤ x := Nat.size_le.2 x.lt_two_pow_self
  have record := digits F.ρ
  have extra := digits (F.e + 1)
  have factor := digits F.a.1
  have exponent := digits (F.a.2 + 1)
  have text := digits (3 * textSize F.first + 5)
  have wide : F.run.rounds.size = _ := size_wide (3 * textSize F.first + 5) F.a.1 F.a.2 level
  simp only [room, span, List.map, List.sum_cons, List.sum_nil, Par.size, size_num, wide, Long.Front.size, run,
    level] at *
  omega

/-- Each number in the records gets more words. -/
private theorem spreads_listing {ρ ω₀ gap M : ℕ} {l : List (List ℕ)} (fit : Expand.Fit ρ ω₀ l) :
    Spreads (M * ρ) ω₀ gap ((listing ρ ω₀ l).getD · 0) ((listing ρ (ω₀ + gap) l).getD · 0) := by
  have cell {ω} (fit : Expand.Fit ρ ω l) i (hi : i < M * ρ) r (hr : r < ω) : (listing ρ ω l).getD (i * ω + r) 0 =
      .ofNat _ ((l.getD (i / ρ) []).getD (i % ρ) 0 >>> (64 * r)) := by
    have pos : 0 < ρ := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
    have read := congrFun (congrFun (congrFun (Expand.read_listing (n := M) fit)
      ⟨i / ρ, Nat.div_lt_of_lt_mul (mul_comm M ρ ▸ hi)⟩) ⟨i % ρ, Nat.mod_lt _ pos⟩) ⟨r, hr⟩
    refine .trans (congrArg (List.getD _ · 0) ?_) read
    simp only [Lang.Shape.size, Nat.mul_one, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' i ρ]
    ring
  have wider := fit.wider (ω₀.le_add_right gap)
  intro i hi r hr
  beta_reduce
  rw [cell wider i hi r hr]
  split
  · next low => rw [cell fit i hi r low]
  · have small : (l.getD (i / ρ) []).getD (i % ρ) 0 < 2 ^ (64 * ω₀) :=
      List.getD_of_forall (p := (· < 2 ^ (64 * ω₀)))
        (List.getD_of_forall (p := fun v => ∀ y ∈ v, y < 2 ^ (64 * ω₀)) (fun v hv => (fit v hv).2) (by simp) _)
        (Nat.two_pow_pos _) _
    rw [Nat.shiftRight_eq_zero _ _ (small.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
    rfl

/-- The steps of the front: a polynomial in `Y`, PLUS a multiple of the bound `B` for the numbers and of the `a` words
of an address for each record. -/
@[expose] def cost (F : Herald) (s Y B a : ℕ) : ℕ := 2 ^ 455 * (Y ^ 22 + Y * a + F.ρ * (B + (s + 1) * a))

/-- A bound for all addresses. -/
@[expose] def reach (F : Herald) (Y B : ℕ) : ℕ := 40 * Y + 300 * (F.ρ * B)

theorem steps_le {s B a b : ℕ} (pos : 0 < Y ∧ 0 < F.ρ) (address : awt (F.reach Y B) ≤ a) (text : b ≤ 60 * Y) :
    2 ^ 449 * Y ^ 22 + 2 ^ 20 * (Y * (1 + awt (F.reach Y B)) + F.reach Y B) +
      b * (140 * (20 * Y + 2 * Y * Y + 1) ^ 3) + 3004 * toil (F.reach Y B) (nextPow2 (s + 1) * F.ρ) ≤
        F.cost s Y B a := by
  obtain ⟨_, _⟩ := pos
  have power : nextPow2 (s + 1) ≤ 2 * (s + 1) := Nat.two_pow_log2_succ_le
  have square : Y ≤ Y * Y := Nat.le_mul_self Y
  have linear : Y ≤ Y ^ 22 := Nat.le_self_pow (by decide) Y
  have small : 20 * Y + 2 * Y * Y + 1 ≤ 23 * (Y * Y) := by rw [mul_assoc]; omega
  have sizes : b * (140 * (20 * Y + 2 * Y * Y + 1) ^ 3) ≤ 2 ^ 449 * Y ^ 22 := by logs
  have numbers : nextPow2 (s + 1) * F.ρ + 1 ≤ 3 * (F.ρ * (s + 1)) := by nlinarith
  have moved : (nextPow2 (s + 1) * F.ρ + 1) * awt (F.reach Y B) ≤ 3 * (F.ρ * ((s + 1) * a)) :=
    (Nat.mul_le_mul numbers address).trans_eq (by ring)
  have read : Y * (1 + awt (F.reach Y B)) ≤ Y + Y * a := (Nat.mul_le_mul_left _ (by omega)).trans_eq (mul_one_add ..)
  simp only [cost, toil, mul_add F.ρ] at *
  unfold reach at *
  omega

/-- If all is linear in `Z` and polynomial in `Y`, then so is the time, for a program with `Z Y` steps. -/
theorem linear_le {s Z : ℕ} (small : F.unit κ j ≤ Y) (records : s + 1 ≤ Z) (digits : Z ≤ 2 ^ Y) :
    awt (F.reach Y (Z * Y)) ≤ 12 * Y ∧ 6 * (Z * Y) + F.cost s Y (Z * Y) (12 * Y) ≤ Z * (2 ^ 460 * Y ^ 22) := by
  obtain ⟨size, -, level⟩ := le_unit small
  have ⟨numbers, pos, many⟩ : F.ρ ≤ Y ∧ 0 < Y ∧ 0 < Z := by omega
  have far : F.reach Y (Z * Y) ≤ 340 * (Y * (Z * Y)) := by
    have : Y ≤ Y * (Z * Y) := Nat.le_mul_of_pos_right _ (by positivity)
    grw [reach, numbers]
    omega
  have guest : Z * Y ≤ Z * Y ^ 22 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) Y)
  have first : Y ^ 22 ≤ Z * Y ^ 22 := Nat.le_mul_of_pos_left _ many
  have read : Y * (12 * Y) ≤ 12 * (Z * Y ^ 22) := by logs
  have moved : F.ρ * (Z * Y + (s + 1) * (12 * Y)) ≤ 13 * (Z * Y ^ 22) := by
    grw [numbers, records]
    exact le_of_eq_of_le (by ring) (show 13 * (Z * Y ^ 2) ≤ _ by gcongr; omega)
  refine ⟨Prog.awt_le_of_lt (far.trans_lt (by logs [wordBits, digits, Y < 2 ^ Y])), ?_⟩
  rw [cost, mul_left_comm Z]
  omega

section
variable {pad s ω₀ gap V Λ n B : ℕ} {input : List Word} {l : List (List ℕ)} {more : List ℕ} (len : input.length = κ)
  (fit : Expand.Fit F.ρ ω₀ l) (few : l.length ≤ s + 1) (pos : 0 < F.ρ ∧ 0 < ω₀)
  (words : ω₀ ≤ (s + 1).log2 + (F.e + 1) ∧ (s + 1).log2 + (F.e + 1) ≤ 64 * ω₀)
  (first : Announces F.first F.a (join κ (s + 1).log2) (input ++ listing F.ρ ω₀ l) n ([Λ, ω₀, gap,
    κ + nextPow2 (s + 1) * F.ρ * ω₀, κ + pad + nextPow2 (s + 1) * F.ρ * (ω₀ + gap), V, pad] ++ more))
  (small : F.unit κ (s + 1).log2 ≤ Y ∧ V ≤ Y) (large : (s + 1) * (ω₀ + gap) ≤ B ∧ Λ ≤ B ∧ pad ≤ B)
  (further : ∀ y ∈ more, y ≤ B)
include len fit few pos words first small large further

/-- The first run announces the level `Λ`, the sizes and the numbers `more`: all is ready for the front. -/
theorem exists_laid : let X := F.reach Y B; let t := nextPow2 (s + 1) * F.ρ
    ∃ c top, Sized κ pad s c top t ω₀ gap V Λ X (listing F.ρ ω₀ l) (listing F.ρ (ω₀ + gap) l) ∧
      (∀ ρ : Fin 4 → ℕ, ρ 0 = κ → ρ 2 = (s + 1).log2 → Values ρ (20 * Y + 2 * Y * Y) F.room [c, top]) ∧
      Tells (F.run.before Slots.horner.lift) κ (s + 1).log2 top (2 ^ 449 * Y ^ 22 + 2 ^ 20 * (Y * (1 + awt X) + X))
        (input ++ listing F.ρ ω₀ l) ([Λ, ω₀, gap, κ + t * ω₀, κ + pad + t * (ω₀ + gap), V, pad] ++ more) ∧
      (F.room.map Par.size).sum ≤ 60 * Y ∧ (s ≤ X ∧ B + 1 ≤ X) ∧ 0 < Y := by
  intro X t
  unfold X t reach
  obtain ⟨size, work, level_le⟩ := le_unit small.1
  obtain ⟨R, rounds, values⟩ := exists_top small.1
  have power : s + 1 < nextPow2 (s + 1) ∧ nextPow2 (s + 1) ≤ 2 * (s + 1) :=
    ⟨Nat.lt_log2_self, Nat.two_pow_log2_succ_le⟩
  have wider := fit.wider (ω₀.le_add_right gap)
  generalize hj : (s + 1).log2 = j at *
  generalize hM : nextPow2 (s + 1) = M at *
  have parts := add_le_join κ j
  have listed : F.ρ * ((s + 1) * (ω₀ + gap)) ≤ F.ρ * B := Nat.mul_le_mul_left _ large.1
  have records : M * (F.ρ * (j + (F.e + 1))) ≤ 128 * (F.ρ * ((s + 1) * (ω₀ + gap))) :=
    le_of_le_of_eq (by gcongr <;> omega : _ ≤ 2 * (s + 1) * (F.ρ * (64 * (ω₀ + gap)))) (by ring)
  have spread : M * F.ρ * (ω₀ + gap) ≤ 2 * (F.ρ * ((s + 1) * (ω₀ + gap))) :=
    le_of_le_of_eq (by gcongr; omega : _ ≤ 2 * (s + 1) * F.ρ * (ω₀ + gap)) (by ring)
  have narrow : M * F.ρ * ω₀ ≤ M * F.ρ * (ω₀ + gap) := Nat.mul_le_mul_left _ (by omega)
  have ⟨linear, count, long⟩ : B ≤ F.ρ * B ∧ s + 1 ≤ (s + 1) * (ω₀ + gap) ∧ ω₀ + gap ≤ (s + 1) * (ω₀ + gap) :=
    ⟨Nat.le_mul_of_pos_left _ pos.1, Nat.le_mul_of_pos_right _ (by omega), Nat.le_mul_of_pos_left _ s.succ_pos⟩
  have sized : Sized κ pad s (F.ρ * (j + (F.e + 1))) (join κ j + R) (M * F.ρ) ω₀ gap V Λ (40 * Y + 300 * (F.ρ * B))
      (listing F.ρ ω₀ l) (listing F.ρ (ω₀ + gap) l) :=
    ⟨⟨pos.2, Nat.mul_pos pos.1 (by omega)⟩, by rw [hM, mul_assoc]; gcongr; exact words.1, by
      rw [Expand.length_listing fit, Expand.length_listing wider, mul_assoc, mul_assoc]
      constructor <;> gcongr <;> omega, spreads_listing fit, by rw [hM]; omega, by omega⟩
  have tells : Tells (F.run.before Slots.horner.lift) κ j (join κ j + R) _ _ _ := fun C ρ held hκ hρ low =>
    (Long.Front.runs_read (s := F.run) (x := 0) (U := Y) (T := 40 * Y + 300 * (F.ρ * B)) (below_level hκ hρ).1
      (below_level hκ hρ).2 first
        (List.forall_mem_append.2 ⟨by simp; omega, fun y hy => (further y hy).trans (by omega)⟩)
          held (fun v hv => low v (by omega)) (by omega) level_le work).mono
      fun _ D m ⟨⟨numbers, kept, mem⟩, steps⟩ => ⟨⟨numbers, kept, fun v hv => (mem v).trans
        (ite_eq_right (by rw [(values ρ hκ hρ).1]; omega))⟩, steps⟩
  exact ⟨_, _, sized, fun ρ hκ hρ => (values ρ hκ hρ).2, tells, size_room.trans (Nat.mul_le_mul_left 60 size),
    by omega, by omega⟩

/-- The time is six times that of the given program, plus that of the front. -/
theorem within_before {N a : ℕ} {A : Prog Empty Empty} {q : ℝ} {Φ : ((BitVec (64 * V) → Prop) → ℝ) → Prop}
    (address : awt (F.reach Y B) ≤ a)
    (h : Within A [Λ] (input ++ .replicate pad 0 ++ listing F.ρ (ω₀ + gap) l) N q Φ) :
    Within (F.before A) [κ, s] (input ++ listing F.ρ ω₀ l) (6 * N + F.cost s Y B a : ℕ) q Φ ∧
    ∀ {α fair} {B : Behavior (Sight .empty) α} {spells : BitVec (64 * V) → α → Prop},
      Executes .empty fair [Λ] (input ++ .replicate pad 0 ++ listing F.ρ (ω₀ + gap) l) A B spells →
        Executes .empty fair [κ, s] (input ++ listing F.ρ ω₀ l) (F.before A) B spells := by
  obtain ⟨_, _, sized, values, tells, text, bound, some⟩ := exists_laid len fit few pos words first small large further
  have run := within_fronted len sized values tells (F.avoids_first.mono nofun le_rfl) bound.1 h
  refine ⟨run.1.mono (Nat.cast_le.2 ?_) le_rfl fun _ => id, run.2⟩
  have front := steps_le (s := s) ⟨some, pos.1⟩ address text
  omega

end

end Herald

end

/-! ## The same front for a classical program that asks an oracle -/

/-- The names: the recorder, the coin and the oracle. -/
abbrev Names : Type := Adjoin (Adjoin (Adjoin Empty))

/-- Register 17 holds the number of bits of a query. -/
abbrev passing : Asm.Site Names Empty Names Empty :=
  markedSite (fun | none => (.lit 0, .lit 64) | _ => (.reg 17, .reg 17)) 29 ⟨.reg 14, .reg 15, .lit 0, .reg 10⟩

/-- The text in front of `A`, the call of `A`, and the pointer to its result. -/
@[expose] def asking (room : List Par) (first : Asm.Code (Adjoin Empty) Empty) (A : Prog Names Empty) :
    Asm.Code Names Empty :=
  (laying room first).mapNames (fun _ => none) id ;; passing.run A (.reg 4) ;; atom (.acopy 0 (.reg 28))

open Crypto.Lang in
private theorem overhead_asking (room : List Par) (first : Asm.Code (Adjoin Empty) Empty) (A : Prog Names Empty) :
    (asking room first A).overhead ≤ (room.map Par.size).sum * 100 + 1500 + first.overhead + (100 + A.length + 50) := by
  have empty : (passing.run .nil (.reg 4)).overhead ≤ 100 := of_decide_eq_true (by kernel_rfl)
  have call := (overhead_host A).trans_le (Nat.add_le_add_right empty A.length)
  have pointer : (atom (.acopy 0 (.reg 28)) : Asm.Code Names Empty).overhead ≤ 50 := of_decide_eq_true (by kernel_rfl)
  exact (overhead_seq_le ..).trans (Nat.add_le_add ((overhead_mapNames ..).trans_le (overhead_laying ..))
    ((overhead_seq_le ..).trans (Nat.add_le_add call pointer)))

section
variable {room : List Par} {first : Asm.Code (Adjoin Empty) Empty} {κ pad s c top t ω₀ gap V Λ T N₁ X W : ℕ}
  {input narrow wide : List Word} (len : input.length = κ) (sized : Sized κ pad s c top t ω₀ gap V Λ X narrow wide)
  (values : ∀ ρ : Fin 4 → ℕ, ρ 0 = κ → ρ 2 = (s + 1).log2 → Values ρ T room [c, top])
  (tells : Tells first κ (s + 1).log2 top N₁ (input ++ narrow)
    ([Λ, ω₀, gap, κ + t * ω₀, κ + pad + t * (ω₀ + gap), V, pad] ++ [W])) (query : W ≤ X)
include len sized values tells query

private theorem runs_asking {A : Prog Names Empty} {f : ℕ}
    (guest : (A.tree (Rec (oracleAndCoin W)) 0 0 (.start [Λ] (input ++ .replicate pad 0 ++ wide)) f).Total) :
    (asking room first A).Runs (Rec (oracleAndCoin W)) 0 ⊤ 0 (.start [κ, s] (input ++ narrow))
      (A.tree _ 0 0 (.start [Λ] (input ++ .replicate pad 0 ++ wide)) f) fun r D k => r.1.result (64 * V) = D.result _ ∧
        (asking room first A).overhead + k ≤ A.length + 3 * r.2.steps + (N₁ +
          (room.map Par.size).sum * (140 * (T + 1) ^ 3) + 3000 * toil X t) := by
  let Θ := Rec (oracleAndCoin W)
  let φ : Θ₁.Hom Θ := ⟨fun _ => none, id, by rintro (_ | ⟨⟨⟩⟩); rfl, by rintro (_ | ⟨⟨⟩⟩); rfl, nofun, nofun⟩
  have before := Runs.mapNames φ (p' := 0) (runs_laying len sized values tells (opens_start ..))
  refine .seq_pure (before.mono ?_)
  rintro _ D n ⟨v, ⟨base, inWords, out, told⟩, within, more, ⟨result, cell⟩, words, steps⟩
  have padded := words ▸ start_laid (Λ := Λ) (input ++ List.replicate pad 0) sized.short.2
  have entry : passing.frame.Reads (.reg 4) D v _ V 0 Λ := ⟨base, inWords, out, rfl, told⟩
  refine .seq_done (.congr ((runs_markedSite (R := fun r G => G.forget = r.1.forget) (N := fun r => r.2.steps) (y := 0)
    entry ?_ cell (((Prog.runs_tree guest).of_forget_eq (D := D.guest ..) padded).mono ?_) fun _ => le_rfl).mono ?_)
    (fresh_zero _))
  · rintro (_ | _ | ⟨⟨⟩⟩)
    exacts [⟨rfl, rfl⟩, ⟨more 0 (by decide), more 0 (by decide)⟩]
  · rintro _ _ _ ⟨_, _, rfl, both⟩
    exact both
  rintro r _ k ⟨⟨G, E, store, same, rfl⟩, cost⟩
  have pointer : E.aregs 28 = v + (κ + pad + t * (ω₀ + gap)) := (same.aregs 28 id).trans result
  refine .atom trivial ⟨result_pointed store pointer, ?_⟩
  have text := overhead_asking room first A
  have level := sized.small.2
  have frameBelow : awt v ≤ awt X ∧ awt (κ + pad + t * (ω₀ + gap)) ≤ awt X ∧ awt V ≤ awt X :=
    ⟨awt_le_awt .., awt_le_awt .., awt_le_awt ..⟩
  have restBelow : awt Λ ≤ awt X ∧ awt W ≤ awt X ∧ awt (v + (κ + pad + t * (ω₀ + gap))) ≤ awt X :=
    ⟨awt_le_awt .., awt_le_awt .., awt_le_awt ..⟩
  have cube : (room.map Par.size).sum * 100 ≤ (room.map Par.size).sum * (100 * (T + 1) ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
  have unit := le_toil X t
  have small : awt 64 = 0 := Prog.awt_eq_zero (by decide)
  have names : ∑ o, (Prog.wt ((oracleAndCoin W).inLen o) + Prog.wt ((oracleAndCoin W).outLen o)) =
      Prog.wt 0 + Prog.wt 64 + (Prog.wt W + Prog.wt W + 0) := by
    simp only [Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty]
  rw [names] at cost
  simp only [Prog.wt_eq, small, Prog.awt_zero] at cost
  simp only [Atom.steps, Operand.eval_reg, Store.write, pointer, mul_left_comm (List.sum _)] at *
  omega

/-- The program mirrors `A` on the input that is laid out; it is slower by the factor `6` and the time `front` of the
front. -/
theorem mirrors_asking {A : Prog (Adjoin (Adjoin Empty)) Empty} {N T' front : ℕ} (plain : first.Avoids True ⊤)
    (bound : s ≤ X) (halts : HaltsWith (oracleAndCoin W) A [Λ] N (input ++ .replicate pad 0 ++ wide))
    (laid : N₁ + (room.map Par.size).sum * (140 * (T + 1) ^ 3) + 3004 * toil X t ≤ front)
    (time : 6 * N + front ≤ T') :
    Expand.Mirrors W (64 * V) (silence (asking room first (louder A)).assemble) [κ, s] (input ++ narrow) T'
      A [Λ] (input ++ .replicate pad 0 ++ wide) N (6 * · + front) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P, P = (asking room first (louder A)).assemble := ⟨_, rfl⟩
  have text : (asking room first (louder A)).Avoids True (· = none) :=
    ⟨.mapNames _ _ (avoids_laying (plain.mono id le_top)),
      avoids_markedSite fun _ => classical_louder halts.1, trivial⟩
  have own : Withheld none P := hP ▸ .assemble (text.mono nofun le_rfl)
  have timely := (haltsWith_iff.1 halts).2
  have guest := all_tree_louder (Φ := fun l => A.length + l.2.steps ≤ N) (timely.mono fun _ _ _ => by omega)
  have told : ([κ, s].map Prog.wt).sum ≤ 4 * (X + 1) :=
    Informed.words_le ⟨by simp, by have := sized.small.1; simp; omega⟩
  have unit := le_toil X t
  have start : Asm.decode (.start [κ, s] (input ++ narrow)) = .start [κ, s] (input ++ narrow) :=
    decode_start (by simp) _
  have run := (start ▸ runs_asking len sized values tells query guest.total).assemble_steps
  rw [← hP] at run ⊢
  have loud f (le : T' ≤ f) : Rel (fun x r => r.1.result (64 * V) = x.1.result _ ∧
        P.length + ([κ, s].map Prog.wt).sum + x.2.steps ≤ A.length + 3 * r.2.steps + front)
      (P.tree _ 0 0 (.start [κ, s] (input ++ narrow)) f)
      ((louder A).tree (Rec (oracleAndCoin W)) 0 0 (.start [Λ] (input ++ .replicate pad 0 ++ wide)) N) := by
    refine (run.rel_tree fun _ _ _ _ path ⟨_, ⟨_, total⟩, steps⟩ => ?_).mono ?_
    · obtain ⟨_, twice, time⟩ := guest.path path
      rw [overhead_eq, length_louder, ← hP] at total
      omega
    · rintro _ _ ⟨_, ⟨fewer, -⟩, _, ⟨result, total⟩, steps⟩
      rw [overhead_eq, length_louder, ← hP] at total
      exact ⟨result, by omega⟩
  have silent f (le : T' ≤ f) : Rel (fun x r => (silence P).length + ([κ, s].map Prog.wt).sum + x.2.steps ≤
        6 * (A.length + r.2.steps) + front) ((silence P).tree _ 0 0 (.start [κ, s] (input ++ narrow)) f)
      (A.tree (oracleAndCoin W).qsig 0 0 (.start [Λ] (input ++ .replicate pad 0 ++ wide)) N) := by
    refine (((rel_tree_silence f).trans (rel_mute (loud f le))).trans (rel_tree_louder A).flip).mono ?_
    rintro x r ⟨_, ⟨_, ⟨-, fewer, -⟩, -, slowed⟩, -, twice, -⟩
    rw [length_silence]
    omega
  have output f (le : T' ≤ f) : P.output (Rec (oracleAndCoin W)) [κ, s] 0 f (input ++ narrow) (64 * V) =
      (louder A).output _ [Λ] 0 N (input ++ .replicate pad 0 ++ wide) (64 * V) :=
    ((loud f le).mono fun _ _ h => h.1.symm).map_eq
  have ends : HaltsWith (oracleAndCoin W) (silence P) [κ, s] T' (input ++ narrow) := by
    refine ⟨classical_silence.2 (hP ▸ Classical.assemble (text.mono id bot_le)), ceases_iff.2 ?_⟩
    refine ((silent T' le_rfl).total timely.total).of_path fun es l path => ?_
    obtain ⟨_, path', steps⟩ := (silent T' le_rfl).path path
    have := timely.path path'
    omega
  refine ⟨ends, fun K E => ?_, fun {_ B spells} executes => ?_, fun {F} timed => ?_⟩
  · refine (mean_output ends.1 ends.timely fun o y => if E o y then 1 else 0).trans
      (.trans ?_ (mean_output halts.1 halts.timely fun o y => if E o y then 1 else 0).symm)
    rw [output_silence, output T' le_rfl, ← silence_louder A, output_silence, silence_louder]
  · exact executes.of_paths (N := N) (link := Eq) halts.1 output
      fun p r path => ⟨p, r, path, fun _ _ => trivial, rfl, fun _ => id⟩
  · refine (Prog.atHalt_iff fun _ _ => id).2 ?_
    rintro _ rfl f es l path
    obtain ⟨r, path', steps⟩ := (silent _ (le_max_left T' f)).path (Prog.path_tree_mono path (le_max_right ..))
    have spent := (Prog.atHalt_iff fun _ _ => id).1 timed _ rfl _ _ _ path'
    simp only [Prog.pathOutcome] at steps spent ⊢
    omega

end

namespace Herald

/-- The classical program that prepares the level and the input of `A` and runs it. -/
@[expose] def asking (F : Herald) (A : Prog (Adjoin (Adjoin Empty)) Empty) : Prog (Adjoin (Adjoin Empty)) Empty :=
  silence (Play.asking F.room (F.run.before Slots.horner.lift) (louder A)).assemble

/-- The time of a run is a constant times that of `A` PLUS the time of the front. -/
theorem mirrors_asking {F : Herald} {κ pad Y s ω₀ gap V Λ n B W N a : ℕ} {input : List Word} {l : List (List ℕ)}
    {A : Prog (Adjoin (Adjoin Empty)) Empty} (len : input.length = κ) (fit : Expand.Fit F.ρ ω₀ l)
    (few : l.length ≤ s + 1) (pos : 0 < F.ρ ∧ 0 < ω₀)
    (words : ω₀ ≤ (s + 1).log2 + (F.e + 1) ∧ (s + 1).log2 + (F.e + 1) ≤ 64 * ω₀)
    (first : Announces F.first F.a (join κ (s + 1).log2) (input ++ listing F.ρ ω₀ l) n ([Λ, ω₀, gap,
      κ + nextPow2 (s + 1) * F.ρ * ω₀, κ + pad + nextPow2 (s + 1) * F.ρ * (ω₀ + gap), V, pad] ++ [W]))
    (small : F.unit κ (s + 1).log2 ≤ Y ∧ V ≤ Y) (large : (s + 1) * (ω₀ + gap) ≤ B ∧ Λ ≤ B ∧ pad ≤ B)
    (query : W ≤ B) (address : Prog.awt (F.reach Y B) ≤ a) {T : ℕ} (late : 6 * N + F.cost s Y B a ≤ T)
    (halts : HaltsWith (oracleAndCoin W) A [Λ] N (input ++ .replicate pad 0 ++ listing F.ρ (ω₀ + gap) l)) :
    Expand.Mirrors W (64 * V) (F.asking A) [κ, s] (input ++ listing F.ρ ω₀ l) T A [Λ]
      (input ++ .replicate pad 0 ++ listing F.ρ (ω₀ + gap) l) N (6 * · + F.cost s Y B a) := by
  obtain ⟨_, _, sized, values, tells, text, bound, some⟩ := exists_laid len fit few pos words first small large
    (by simp; omega)
  unfold asking
  exact Play.mirrors_asking len sized values tells (by omega) F.avoids_first bound.1 halts
    (steps_le ⟨some, pos.1⟩ address text) late

end Herald

end QL.Play

