/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Behavior
public import PaperDetails.Common.Recorder
public import PaperDetails.P01.Majorized

/-! # Paper 1, Part 3: procedures that call oracles

A printed construction is written as the relation between what its executions show and what they return. An execution
shows only the bits that it exchanges with the oracles and the beginnings of the parts that the paper counts or bounds.
Where the paper leaves a value free, or takes it from a statement of the form «one computes», every value with the
printed property is allowed, anew in each execution, unless it is a parameter of the construction or a comment names one
choice. -/

@[expose] public section

namespace QL.P01

open Crypto Common

/-- What an execution shows: a bit of a query is sent; a bit of an answer is fetched, or its end; a call of the rank-two
oracle on the input `q`, an improvement step or an outer iteration begins; the first stage has returned a submodule;
Approx begins, with the number `D`. -/
inductive Event
  | sent (b : Bool)
  | fetched (b : Option Bool)
  | plane {N : ℕ} (q : PlaneQuery N)
  | descentStep
  | outerIteration
  | newSubmodule
  | approx (D : ℕ)
  deriving DecidableEq

/-- A procedure `t`, by its executions: `t l (some a)` if one shows the events `l`, the first one first, and returns
`a`; `t l none` if `l` are the events of an initial part of one. -/
def Procedure (α : Type) : Type := Behavior Event α

namespace Procedure

variable {α β σ I : Type} {O : I → Type}

/-- Any value with the property `p`; nothing is shown. -/
def any (p : α → Prop) : Procedure α := fun l o => l = [] ∧ ∀ a ∈ o, p a

/-- One procedure is executed after the other. -/
instance : Monad Procedure where
  pure a := any (· = a)
  bind t k := fun l o => t l none ∧ o = none ∨ ∃ l₁ a l₂, t l₁ (some a) ∧ k a l₂ o ∧ l = l₁ ++ l₂

/-- The event `e` is shown. -/
def mark (e : Event) : Procedure Unit := fun l o => l = [e] ∨ l = [] ∧ o = none

/-- The round `body` is repeated from the state `s` on, until it returns `.inr a`. -/
def loop (body : σ → Procedure (σ ⊕ α)) (s : σ) : Procedure α := Behavior.Rounds body s

/-- The rounds `f x` for the members `x` of a list in turn, left as soon as one returns `.inr a`. -/
def forEachUntil (f : β → σ → Procedure (σ ⊕ α)) : List β → σ → Procedure (σ ⊕ α)
  | [], s => pure (.inl s)
  | x :: l, s => f x s >>= Sum.elim (forEachUntil f l) fun a => pure (.inr a)

/-- A call: the string of the query is sent, and the string of the answer is fetched up to its end. -/
def call [Enc I] [Enc α] (q : I) : Procedure α := fun l o => ∃ answer : List Bool,
  let all := (bitsOf q).map Event.sent ++ answer.map (Event.fetched ∘ some) ++ [.fetched none]
  l <+: all ∧ ∀ a ∈ o, l = all ∧ bitsOf a = answer

/-- «One computes» (Convention 17.8): any number of calls `ask q` on any queries that are `ok`, then a `good` value. -/
def computes (ask : ∀ q, Procedure (O q)) (ok : I → Prop) (good : α → Prop) : Procedure α :=
  loop (s := ()) fun _ => do
    match ← any (Sum.elim ok good) with
    | .inl q => let _ ← ask q; return .inl ()
    | .inr a => return .inr a

end Procedure

/-- The events that the oracle sees. -/
def Event.isBit : Event → Bool
  | .sent _ | .fetched _ => true
  | _ => false

/-- What a call of the machine shows: it sends a bit, or it fetches one. -/
noncomputable def Event.ofCall (e : BitVec 64 × BitVec 64) : Event :=
  (Letter.bit e.1).elim (.fetched (Letter.bit e.2)) .sent

/-- The events that a run of the program shows: all but the beginnings of calls of the rank-two oracle. -/
def Event.isShown : Event → Bool
  | .plane _ => false
  | _ => true

/-- The event happens where the value `v` is recorded: a printed line, such as `[22, 6, 1]` for Step 1 of Proposition
22.6, with what it gives. An outer iteration begins when the test `A > A_*` holds; Approx begins with the numbers
`m_c`, `M`, `D`, …. -/
def Event.IsLine : Event → BinaryTree → Prop
  | .descentStep, v => ∃ a : BinaryTree, v = enc ([22, 6, 1], a)
  | .outerIteration, v => v = enc ([17, 15, 2, 1], true)
  | .newSubmodule, v => ∃ a : BinaryTree, v = enc ([17, 15, 2, 2], a)
  | .approx D, v => ∃ a b c : BinaryTree, v = enc ([17, 15, 0], a, b, D, c)
  | _, _ => False

/-- The words of `v` are sent to the recorder. -/
noncomputable def recordOf (v : BinaryTree) : Transcript (recording (oracleAndCoin 64)) :=
  (wordsOf v).map fun w => ⟨none, w, 0⟩

/-- The events that the exchanges with the coin, the oracle and the recorder show, the first one first. -/
inductive Shows : Transcript (recording (oracleAndCoin 64)) → List Event → Prop
  | nil : Shows [] []
  | coin {q a t l} : Shows t l → Shows (⟨some none, q, a⟩ :: t) l
  | bit {q a t l} : Shows t l → Shows (⟨some (some none), q, a⟩ :: t) (.ofCall (q, a) :: l)
  | line {e v t l} : e.IsLine v → Shows t l → Shows (recordOf v ++ t) (e :: l)
  | other {v t l} : (∀ e : Event, ¬e.IsLine v) → Shows t l → Shows (recordOf v ++ t) l

/-- Given `x`, the program carries out the procedure `t`, as long as the answers are possible for `L`: at every time
the bits that it has exchanged with the oracle are those of an initial part of an execution of `t`; if it has halted,
they are those of a whole execution, whose output it has written. The outputs have fewer than `b` bits, for a bound `b`
that holds for all runs, and `m` bits of them are read. With the calls of the recorder put in, a run that halts shows
the other events of a whole execution too, each in its place, but for the beginnings of calls of the rank-two oracle.
The execution may depend on the time and on the answers. -/
def CarriesOut {I α β : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc α] [Enc β] (program : OracleProgram)
    (x : α) (L : OracleClass I O) (t : Procedure β) : Prop :=
  (∃ b, ∀ 𝒪 T m, ∀ r ∈ runsWith (ar := oracleAndCoin 64) program [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    (∃ u, Letter.AnswersFit L (fun _ => u) r.side.base.log) → ∃ l o, t l o ∧
      l.filter Event.isBit = (r.side.base.log.map Event.ofCall).reverse ∧
      (r.halted → ∃ y ∈ o, bitSize y < b ∧ (bitSize y < m → Says r.out y))) ∧
  ∀ m, ∃ voiced, Voices voiced program ∧ ∀ (𝒪 : Oracle (oracleAndCoin 64)) T,
    ∀ r ∈ runsWith (ar := recording _) voiced [(wordsOf x).length] T (wordsOf x) (𝒪.adjoin fun _ _ => 0) m,
      r.weight ≠ 0 → (∃ u, Letter.AnswersFit L (fun _ => u) r.side.base.base.log) →
        ∃ l y, t l (some y) ∧ Shows r.side.reverse (l.filter Event.isShown) ∧ (bitSize y < m → Says r.out y)

end QL.P01
