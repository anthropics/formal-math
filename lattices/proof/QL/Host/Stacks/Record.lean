/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Guest
public import QL.Machine.Events.Traces
import Crypto.Words.Memory
import QL.Machine.Text.Append

/-! # How the host records: the words of a record are handed to the recorder one by one -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Asm Asm.Code Crypto.Comp
open Prog (Store)
open Machine (Rec beside deaf val_mute mute_mapNames)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- The code `c` is run with the register `9` at each word of the query. -/
@[expose] def sweepC (c : Code Ω Ξ) : Code Ω Ξ :=
  point 9 11 ;; point 10 6 ;; whileNot (.eq (.reg 10) (.reg 11)) (c ;; inc 9 1 ;; dec 10 1)

theorem avoids_sweepC {c : Code Ω Ξ} {q n} (h : c.Avoids q n) : (sweepC c).Avoids q n := by simp [sweepC, h]

/-- The instruction `c` has the effect `f` of the word at the register `9` and changes nothing. -/
structure Looks (c : Code Ω Ξ) (f : Word → Comp Θ Unit) : Prop where
  tame : Tame 20 c
  short : c.length ≤ 1
  run : ∀ (Z : Zone) (C : Store), Z.lo ≤ C.aregs 9 → C.aregs 9 < Z.hi →
    Z.Run c C (f (C.mem (C.aregs 9))) 2 fun _ D => D = C

variable {c : Code Ω Ξ} {f : Word → Comp Θ Unit} {Z : Zone} {q : List Word}

private theorem run_each (h : Looks c f) {C : Store} (cnt : C.aregs 10 = q.length) (zero : C.aregs 11 = 0)
    (mem : Lies C.mem (C.aregs 9) q) (lo : Z.lo ≤ C.aregs 9) (hi : C.aregs 9 + q.length ≤ Z.hi) (far : Z.hi ≤ Z.far) :
    Z.Run (whileNot (.eq (.reg 10) (.reg 11)) (c ;; inc 9 1 ;; dec 10 1)) C (each f q) (6 * q.length + 1) fun ws D =>
      ws = [] ∧ D.mem = C.mem ∧ D.regs = C.regs ∧ ∀ a, a ≠ 9 ∧ a ≠ 10 → D.aregs a = C.aregs a := by
  induction q generalizing C with
  | nil => exact .exit (cnt.trans zero.symm) ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons a q ih =>
    obtain ⟨first, rest⟩ := mem.tail
    rw [List.length_cons] at *
    refine .round (k₁ := 4) (by simp [cnt, zero])
      (.last (k₁ := 2) (first ▸ (h.run Z C lo (by omega)).mono fun _ D e => ?_))
    subst D
    refine .seq (.inc (by omega) (.dec ((ih (by simp [cnt]) (by simpa using zero) (by simpa using rest)
      (by simp; omega) (by simp; omega)).mono ?_)))
    exact fun _ D ⟨e, mem, regs, keep⟩ => ⟨e, mem, regs, fun a ha => by simp [keep a ha, ha]⟩

theorem run_sweepC (h : Looks c f) {C n} (asked : Z.Asked C q n) :
    Z.Run (sweepC c) C (each f q) (7 * q.length + 4) (Wrote C q.length 0) := by
  obtain ⟨h₆, _, zero, mem, lo, hi, far⟩ := asked
  refine .seq (.point zero.le (.seq (.point (n := q.length) (by simp [h₆]) ((run_each h (by simp [h₆])
    (by simpa using zero) (by simpa [zero] using mem) (by omega) (by simp [zero]; omega) far).mono ?_))))
  rintro _ D ⟨rfl, same, regs, keep⟩
  exact ⟨rfl, .nil, regs, fun a ha => by simp [keep a ha.2, ha], fun _ _ => congrFun same _⟩

theorem answers_sweepC (h : Looks c f) : Z.Answers (sweepC c) q 0 (each f q) (7 * q.length + 4) :=
  fun _ => run_sweepC h

theorem tame_sweepC (h : Tame 20 c) : Tame 20 (sweepC c) := (Tame.point (by decide)).seq
  ((Tame.point (by decide)).seq (h.seq (.of_check rfl)).whileNot)

/-! ## What the outside is worth -/

/-- The codes `xc` answer calls and `rc` records a word, and this is worth at most `O`, but for steps that are linear in
the lengths. Guests take the space `S`, or `e` if they need not halt; beside the latter, an answer takes `O(N)` more
steps. -/
structure Serves {ω : Type} (xc : Ext Ω Ξ) (rc : Code Ω Ξ) (V : FnT (effSig Θ) ω) (τ : ℝ≥0∞) (O : FnT outerSig ω)
    (S : ℕ) (e : ℕ∞) (N : ℕ) : Prop where
  good : O.Good ⊤
  tame : ∀ b, Tame 20 (xc b)
  gives : ∀ (Z : Zone) b q n, 64 * ((pack q).length + 1) ≤ Z.far → S + Z.hi + 20 * Prog.wt Z.far ≤ Z.hosted →
    Z.Gives (xc b) (pack q) n V τ (fun Y μ => τ * (30 * ((pack q).length + n + 1) : ℕ) + O (.inl (b, n, q)) Y μ)
      (30 * (N + (pack q).length + n + 1)) e
  looks : ∃ f, Looks rc f ∧ ∀ ws Y μ, val V (each f ws) Y μ ≤ O (.inr ws) Y μ

/-- Calls are worth `o`; records are dropped. -/
@[expose] def callsOnly {ω : Type} (o : Raw → (List Word → ω → ℝ≥0∞) → ω → ℝ≥0∞) : FnT outerSig ω
  | .inl q => o q
  | .inr _ => fun Y => Y []

theorem good_callsOnly {ω : Type} {o : Raw → (List Word → ω → ℝ≥0∞) → ω → ℝ≥0∞}
    (good : ∀ q Y Y' c, (∀ ws μ, Y ws μ ≤ c + Y' ws μ) → ∀ μ, o q Y μ ≤ c + o q Y' μ) : (callsOnly o).Good ⊤ :=
  .of_apply fun | .inl q, Y, Y', c, le => good q Y Y' c (le · trivial) | .inr _, _, _, _, le => le [] trivial

theorem Serves.of_gives {ω : Type} {xc : Ext Ω Ξ} {V : FnT (effSig Θ) ω} {τ o S e N} (tame : ∀ b, Tame 20 (xc b))
    (good : ∀ q Y Y' c, (∀ ws μ, Y ws μ ≤ c + Y' ws μ) → ∀ μ, o q Y μ ≤ c + o q Y' μ)
    (gives : ∀ (Z : Zone) b q n, 64 * ((pack q).length + 1) ≤ Z.far → S + Z.hi + 20 * Prog.wt Z.far ≤ Z.hosted →
      Z.Gives (xc b) (pack q) n V τ (fun Y μ => τ * (30 * ((pack q).length + n + 1) : ℕ) + o (b, n, q) Y μ)
        (30 * (N + (pack q).length + n + 1)) e) :
    Serves xc .skip V τ (callsOnly o) S e N := by
  refine ⟨good_callsOnly good, tame, gives, fun _ => .done (), ⟨.skip, zero_le, fun _ _ _ _ => .skip rfl⟩,
      fun ws Y μ => ?_⟩
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- An outside whose time is paid at the price `x` for `time`. -/
theorem Lends.serves {ω : Type} {xc : Ext Ω Ξ} {X : Outside Θ} {V : FnT (effSig Θ) ω} {τ x : ℝ≥0∞} {S e N time}
    (h : Lends xc X S) (hr : Looks c X.keep) (hV : V.Good ⊤) (fast : ∀ b q n, X.ok b q n → X.time b q n ≤ N)
    (paid : ∀ b q n, X.ok b q n → τ * (30 * X.time b q n : ℕ) ≤ x * time b q n) :
    Serves xc c V τ ({ X with time }.worth V x) S e N := by
  refine ⟨Outside.good_worth _ hV _, h.tame, fun Z b q n wide space => ?_, _, hr, fun _ _ _ => le_rfl⟩
  by_cases ok : X.ok b q n
  · refine (h.finishes Z b q n ok (by omega) space ω V τ hV).mono (fun Y μ => ?_) (by have := fast b q n ok; omega)
        zero_le
    simp only [Outside.worth, ok, iInf_pos, ← add_assoc]
    refine add_le_add_left (le_trans (le_of_eq ?_) (add_le_add_right (paid b q n ok) _)) _
    push_cast; ring
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ => .le .top (by simp [Outside.worth, ok])

/-! ## The recorder is added to the oracles -/

variable {ar : Arity Ω Empty} {xc : Ext Ω} {X : Outside ar.qsig} {S : ℕ} {ω α : Type}

/-- The call of the recorder. -/
@[expose] def recordC : Code (Adjoin Ω) Empty := .call none (.reg 9)

/-- The same calls, beside the recorder. -/
@[expose] def Ext.loud (xc : Ext Ω) : Ext (Adjoin Ω) := fun b => (xc b).mapNames some id

/-- The same outside; the words of records go to the recorder. -/
@[expose] def Outside.loud (X : Outside ar.qsig) : Outside (Rec ar) where
  run b q n := mapNames (beside ar) (X.run b q n)
  ok := X.ok
  time := X.time
  keep a := .ask (.call none) a fun _ => .done ()

theorem looks_recordC : Looks recordC X.loud.keep := by
  refine ⟨.of_check rfl, le_rfl, fun Z C lo high => ?_⟩
  rw [← show readBits C.mem (C.aregs 9) 64 = C.mem (C.aregs 9) from readBits_word ..]
  exact .map (s := perform (Θ := Rec ar) (.call none) _) (f := fun _ => ())
    (.call lo (by simp [words, wordBits]; omega) (by simp [words, wordBits]) fun r => Prog.Store.answered_nil ..)

theorem Lends.loud (h : Lends xc X S) : Lends xc.loud X.loud S :=
  ⟨fun b => (h.tame b).mapNames some, fun Z b q n ok wide space =>
    (h.finishes Z b q n ok wide space).mapNames (beside ar)⟩

variable {V : FnT (effSig ar.qsig) ω}

theorem val_deaf_heard (t : Comp ar.qsig α) (f : α → ω → ℝ≥0∞) :
    val (deaf V) (mapNames (beside ar) t) f = val V t f := by
  rw [← val_mute, mute_mapNames (beside ar) rfl]

theorem val_deaf_each (l : List Word) (f : ω → ℝ≥0∞) : val (deaf V) (each X.loud.keep l) (fun _ => f) = f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

end QL.Tape
