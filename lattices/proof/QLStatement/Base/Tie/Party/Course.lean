/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.ProgramCode
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Tie.Party.Marks

/-! TRUSTED. The run of a given program as a text: its lines are the transitions of the machine. -/

public section

namespace QL

open Crypto Prog

/-- A position in a text; data registers, address registers and memory, as lists of places with their contents. -/
abbrev Snapshot : Type := ℕ × List (ℕ × Word) × List (ℕ × ℕ) × List (ℕ × Word)

/-- The position and the store of the text that is running; a place that is not listed holds zero. The lists are not
unique: only the first entry for a place counts. -/
@[expose] def Snapshot.Of {Ω χ : Type} (s : Snapshot) (c : Cfg Ω Empty χ) : Prop :=
  c.a.pc = s.1 ∧ ∀ a, c.C.regs a = (s.2.1.lookup a).getD 0 ∧ c.C.aregs a = (s.2.2.1.lookup a).getD 0 ∧
    c.C.mem a = (s.2.2.2.lookup a).getD 0

/-- From `c` on, a run passes through the states that are recorded in the list, one for each transition, those of
subprograms included, and halts in `c'`, where it may rest. If a transition is an exchange `e` with an oracle, events
`l` with `seen e l` stand between the two records. -/
inductive Passage {Ω E : Type} [DecidableEq Ω] {ar : Arity Ω Empty}
    (seen : Exchange ar.inLen ar.outLen → List E → Prop) :
    (c : Cfg Ω Empty (Transcript ar)) → List (E ⊕ BinaryTree) → (c' : Cfg Ω Empty (Transcript ar)) → Prop
  | last {c} {s : Snapshot} : s.Of c → c.Final → Passage seen c [.inr (enc s)] c
  | next {c O r l es c'} {s : Snapshot} : s.Of c → r ∈ step ar O nofun c →
      (r.1.side = c.side ∧ l = [] ∨ ∃ e, r.1.side = e :: c.side ∧ seen e l) → Passage seen r.1 es c' →
      Passage seen c (.inr (enc s) :: l.map .inl ++ es) c'

/-- `l` lists the states of the program `V` (meant for a classical one) on `x`, given in the fewest words, in the format
of `Maps`. -/
@[expose] def Itinerary {α : Type} [Enc α] (V : Prog Empty Empty) (x : α) (l : List Snapshot) : Prop :=
  ∃ c, Passage (ar := .empty) (E := Empty) ⊥ (V.atStart [(wordsOf x).length] (wordsOf x)) (l.map (.inr <| enc ·)) c

/-- `l x` lists the states of `V` on `x`. An algorithm that calls `V` records such a table in one line. -/
@[expose] def Tabulates {α : Type} [Enc α] (V : Prog Empty Empty) (l : α → List Snapshot) : Prop :=
  ∀ x, Itinerary V x (l x)

namespace Cryptography

open Process

variable {S : Interface} {α β : Type} [Enc α] [Enc β]

/-- The input, the states one by one and the output are recorded. -/
@[expose] def Process.passing (x : α) (l : List Snapshot) (y : β) : Text S β :=
  (step [] x).bind fun _ => (l.mapM (step [])).bind fun _ => step [] y

namespace Code

/-- `t` records the run of the program (meant for a classical one) on `x`, given in the fewest words, in some writing of
its states. -/
@[expose] def Run (P : Code) (x : α) (t : Text S β) : Prop :=
  ∃ l y, Itinerary P.prog x l ∧ Maps P.prog P.C x y ∧
    t = passing x l y

/-- `t` draws the tape, in the format of `Samples`, and is then the run on `x` and the tape. -/
@[expose] def Draw (P : Code) (x : α) (t : Text S β) : Prop :=
  ∃ u, (∀ r : List Bool, r.length = polyIn P.c x → P.Run (x, r) (u r)) ∧ t = draw (coins (polyIn P.c x)) u

end Code

/-- Runs of circuits without input; the answer is the outcome, or `none`. -/
abbrev outcomeSig : Interface := functionInterface Common.QuantumCircuit (Option (List Bool))

/-- `QPT` by the programs `g`, which writes the circuit, and `f`, which computes the output. -/
@[expose] def QPTBy {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] (g f : Code) (x : ∀ i, α i)
    (K : ∀ i, PMF (β i)) (G : Type := Gate) [Gates G] [Gates.Matrices G] [Enc G] : Prop :=
  ∃ (C : ι → Common.QuantumCircuit G) (out : ∀ i, BitSequence → β i), g.Computes x C ∧
    (∀ i, (C i).WellFormed ∧ K i = (outcome (C i)).map (out i)) ∧
    f.Computes (ι := Σ i, {y // y ∈ (outcome (C i)).support}) (fun p => (x p.1, p.2.1)) fun p => out p.1 p.2.1

/-- In the format of `QPTBy`: `t` is the run of `g` on `x`, which writes a circuit; a query for this circuit; and the
run of `f` on `x` and the outcome. It is meant for a well-formed circuit; nothing is said after an answer that is no
possible outcome, and `none` is read as the empty string. -/
@[expose] def RunQ (g f : Code) (x : α) (t : Text outcomeSig β) : Prop :=
  ∃ (t₁ : Text outcomeSig Common.QuantumCircuit) (t₂ : List Bool → Text outcomeSig β), g.Run x t₁ ∧
    (∀ C, Maps g.prog g.C x C → ∀ y ∈ (outcome C).support, f.Run (x, y) (t₂ y)) ∧
    t = t₁.bind fun C => (put (S := outcomeSig) C).bind fun y : Option (List Bool) => t₂ (y.getD [])

end Cryptography

end QL
