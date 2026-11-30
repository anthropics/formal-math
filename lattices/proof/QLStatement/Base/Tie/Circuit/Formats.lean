/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Banks
public import QLStatement.Base.Tie.Run.Stretches
public import PaperDetails.Common.Laws

/-! TRUSTED. Programs without oracle that run printed circuits: the formats of input and output, and the clauses for
the text, the time and the law of the output in these formats. -/

public section

namespace QL

open Crypto

/-! ## Input and output in machine words -/

/-- In the format of `Within`: told `ps` and given `input`, `P` executes `t`, whose calls are runs of circuits in `R` by
the plans in `book` for their `kind`; the word that it writes `spells` the output. -/
@[expose] def RunsOnInputs (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) {S : Interface}
    (R : ∀ q, Set (InputTrial (S.Answer q))) {α : Type} (t : Alg S α) {m : ℕ} (spells : BitVec m → α → Prop)
    (book : ℕ → Set (List Bool) → Set QAct.Plan) (kind : S.Query → ℕ := 0) : Prop :=
  ∃ n read, Executes .empty ⊤ ps input P (t.Shown (.onInputs R (m := n) read (book ∘ kind))) spells

/-- The output `a` is written as the matrix `w a`, with `k` words for an entry. -/
@[expose]
def writtenAs (k : ℕ) {α : Type} {r c : ℕ} (w : α → Matrix (Fin r) (Fin c) ℤ) (y : MatrixInMemory k r c)
    (a : α) : Prop :=
  y.mat = w a

/-- For a program that runs one circuit: exactly one plan for the numbers that are told and the set of all contents of
the input register. A statement that fixes the plans first says that the operations do not depend on the input
(Convention A.9 of paper 1). -/
abbrev Plans : Type := List ℕ → Set (List Bool) → QAct.Plan

/-- The program runs the circuit `R` on its input, by the plan for `R`, and writes the output. -/
@[expose] def WritesOnInput (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (k : ℕ) {r c : ℕ} (plans : Plans)
    (R : InputTrial (Matrix (Fin r) (Fin c) ℤ)) : Prop :=
  ∃ m read, Executes .empty ⊤ ps input P (R.following {plans ps (.range R.bits)} (m := m) read).framed (writtenAs k id)

/-! ## Written objects -/

namespace Program

/-- What a program without oracle is told and given, and the bits with which its result begins if the output is `y`. -/
structure Setting (β : Type) : Type where
  told : List ℕ
  input : List Word
  code : β → List Bool

section
variable {β : Type} (s : Setting β) (P : Prog Empty Empty)

/-- The word `r` begins with the output `y` (for `objectCode` this is `Says`). -/
@[expose]
def Setting.Reads {m : ℕ} (r : BitVec m) (y : β) : Prop := s.code y <+: bitList r

/-- A result begins with at most one output. -/
@[expose] def Setting.Unique : Prop := ∀ y y' l, s.code y <+: l → s.code y' <+: l → y = y'

/-- `P` behaves as `B` and writes the output. -/
@[expose] def Executes (B : Behavior (Sight .empty) β) : Prop :=
  ∃ m, QL.Executes .empty ⊤ s.told s.input P B (m := m) s.Reads

/-- `P` halts within `N` steps and uses at most `q` qubits; a result is read in one way only, and the law of the output
satisfies `Φ` (`none`: no output). -/
@[expose] def ReturnsWithin (N q : ℝ) (Φ : PMF (Option β) → Prop) : Prop :=
  s.Unique ∧ ∃ m, Within P s.told s.input N q fun p : (BitVec m → Prop) → ℝ =>
    ∃ μ, Φ μ ∧ ∀ y, p (s.Reads · y) = μ.real (some y)

/-- The output is `good` with probability at least `p`. -/
@[expose] def Succeeds (good : β → Prop) (p : ℝ) (μ : PMF (Option β)) : Prop := p ≤ μ.prob {o | ∃ y ∈ o, good y}

/-- The output is `ok`, and it is `good` with probability at least `1 - ε`. -/
@[expose] def OneSided (ok good : β → Prop) (ε : ℝ) (μ : PMF (Option β)) : Prop :=
  Succeeds ok 1 μ ∧ Succeeds good (1 - ε) μ

/-- The law of `f y` for the output `y` is within `ε` of `D` in statistical distance; a missing output lies in no
set. -/
@[expose] def Near {Y : Type} (f : β → Y) (D : Set Y → ℝ) (ε : ℝ) (μ : PMF (Option β)) : Prop :=
  ∀ S, |μ.prob {o | ∃ y ∈ o, f y ∈ S} - D S| ≤ ε

/-- `P` executes `t`, a call `q` being a run of a circuit in `R q` on its input, by a plan in `book (kind q)`. -/
@[expose] def RunsCircuits {S : Interface} (R : ∀ q, Set (InputTrial (S.Answer q))) (t : Alg S β)
    (book : ℕ → Set (List Bool) → Set QAct.Plan) (kind : S.Query → ℕ := 0) : Prop :=
  ∃ m, RunsOnInputs P s.told s.input R t (m := m) s.Reads book kind

/-- As `WritesOnInput`, for a program that writes the output of `R` as the setting `s` says. -/
@[expose] def RunsCircuit (plans : Plans) (R : InputTrial β) : Prop :=
  ∃ m read, Executes s P (R.following {plans s.told (.range R.bits)} (m := m) read).framed

end

/-- A one and the string of the output. -/
@[expose] def objectCode {β : Type} [Enc β] (y : β) : List Bool := true :: bitsOf y

/-- The program is told `κ` and given `κ` words; it writes its output. -/
abbrev written (κ : ℕ) (input : List Word) (β : Type) [Enc β] : Setting β := ⟨[κ], input, objectCode⟩

/-- The clause holds if `x` is given at the beginning of `κ` words, for any `κ`; it may speak of their `64 κ` bits. -/
@[expose] def OnWritten {α : Type} [Enc α] (x : α) (β : Type) [Enc β] (clause : ℕ → Setting β → Prop) : Prop :=
  ∀ κ input, Gives κ input x → clause (64 * κ) (written κ input β)

/-- Given `x` in `b` bits, `P` executes `t` within `N b` steps and `q b` qubits, and the law of its output satisfies
`Φ`; the plans of the circuits depend on `b` and `key` only. -/
@[expose] def RunsGiven (P : Prog Empty Empty) (books : Books) (key : BinaryTree) {α β : Type} [Enc α] [Enc β] (x : α)
    {S : Interface} (R : ∀ q, Set (InputTrial (S.Answer q))) (kind : S.Query → ℕ) (t : Alg S β) (N q : ℕ → ℝ)
    (Φ : PMF (Option β) → Prop) : Prop :=
  OnWritten x β fun b s => RunsCircuits s P R t (books s.told key).1 kind ∧ ReturnsWithin s P (N b) (q b) Φ

variable {α β : Type} [Enc α] [Enc β]

/-- Given `x` in `b` bits, `P` is a Las Vegas program with `N b` steps on average and `q b` qubits; a result is read in
one way only. -/
@[expose] def VegasGiven (P : Prog Empty Empty) (x : α) (N q : ℕ → ℝ) (good : β → Prop) : Prop :=
  OnWritten x β fun b s =>
    s.Unique ∧ ∃ m, LasVegasOn P s.told s.input (N b) (q b) fun r : BitVec m => ∃ y, good y ∧ s.Reads r y

/-- Given `x` in `b` bits, `P` halts within `N b` steps on `q b` qubits; the law of its output satisfies `Φ`. -/
@[expose] def ReturnsGiven (P : Prog Empty Empty) (x : α) (N q : ℕ → ℝ) (Φ : PMF (Option β) → Prop) : Prop :=
  OnWritten x β fun b s => ReturnsWithin s P (N b) (q b) Φ

variable (P : Prog Empty Empty)

/-- A sample `y` has at most `(l + 2)^e` bits on the input `x` of `l` bits; the law of `f y` is within `ε` of `D`. -/
@[expose] def Samples (x : α) (e : ℕ) {Y : Type} (f : β → Y) (D : Set Y → ℝ) (ε : ℝ) (μ : PMF (Option β)) : Prop :=
  Succeeds (leafCount · ≤ (leafCount x + 2) ^ e) 1 μ ∧ Near f D ε μ

/-- The input `x` consists of `x₀` and of data that are not counted: if `x₀` has fewer than `b = 64 κ₀` bits, then `P`,
given `x` in `κ` words, halts within `N b` steps on `q b` qubits, and the law of its output satisfies `Φ`. Here `κ` may
exceed `κ₀` by the words that `x` fills; so every `κ` occurs, and only padding beyond these words is counted in `b`. -/
@[expose] def ReturnsAfter {α₀ : Type} [Enc α₀] (x₀ : α₀) (x : α) (N q : ℕ → ℝ) (Φ : PMF (Option β) → Prop) : Prop :=
  ∀ κ₀, bitSize x₀ < 64 * κ₀ → ∀ κ ≤ κ₀ + bitSize x / 64,
    ∀ input, Gives κ input x → ReturnsWithin (written κ input β) P (N (64 * κ₀)) (q (64 * κ₀)) Φ

/-- Given `x` in `b` bits, `P` runs a circuit in `𝓕` on its input, within `N b` steps and `q b` qubits; the law of its
output satisfies `Φ`. -/
@[expose] def CircuitGiven (plans : Plans) (x : α) (𝓕 : Set (InputTrial β)) (N q : ℕ → ℝ)
    (Φ : PMF (Option β) → Prop) : Prop :=
  OnWritten x β fun b s => (∃ F ∈ 𝓕, RunsCircuit s P plans F) ∧ ReturnsWithin s P (N b) (q b) Φ

/-- As `RunsGiven`, for a Las Vegas program; `N b` bounds the expected number of steps and both numbers of qubits. -/
@[expose] def VegasRuns (books : Books) (key : BinaryTree) (x : α) {S : Interface}
    (R : ∀ q, Set (InputTrial (S.Answer q))) (kind : S.Query → ℕ) (t : Alg S β) (N : ℕ → ℝ) (good : β → Prop) : Prop :=
  (OnWritten x β fun b s => RunsCircuits s P R t (books s.told key).1 kind ∧ CircuitQubits P s.told s.input (N b)) ∧
    VegasGiven P x N N good

end Program

end QL
