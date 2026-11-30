/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Inputs
public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED. The qubits of the machine carry out a printed circuit: its gates and measurements fall into consecutive
segments, one for each stage. -/

public section

namespace QL

open Crypto Matrix

namespace QAct

/-- The bank after the act, not normalized. -/
@[expose] noncomputable def apply (K : QBank) : QAct → QBank
  | gate g qs => (qubits id K.W K.W _ qs).elim K fun q => ⟨K.W, .conj (onQubits g.mat q.1) K.qs⟩
  | read q b => if h : q < K.W then ⟨K.W, K.qs.measured ⟨q, h⟩ b⟩ else K
  | fresh _ k => K.extend k
  | free k => ⟨K.W - k, K.qs.traceTo _⟩

/-- The same act, with `base` more qubits below. -/
@[expose] def shift (base : ℕ) : QAct → QAct
  | gate g qs => gate g (base + qs ·)
  | read q b => read (base + q) b
  | fresh top k => fresh (base + top) k
  | free k => free k

end QAct

/-- The branches of a part of a run: one list of acts for each sequence of outcomes. -/
abbrev Branches : Type := Set (List QAct)

/-- Finitely many branches, each of which leads from `n` qubits to `n` qubits. -/
@[expose] def Branches.On (p : Branches) (n : ℕ) : Prop := p.Finite ∧ ∀ l ∈ p, ∀ σ, (l.foldl QAct.apply ⟨n, σ⟩).W = n

/-- The state of `n` qubits after the branches `p`, the outcomes being forgotten. -/
@[expose] noncomputable def Branches.channel (p : Branches) {n : ℕ} (σ : QState n) : QState n :=
  ∑ᶠ l ∈ p, (l.foldl QAct.apply ⟨n, σ⟩).qs.traceTo n

/-- The amplitudes `c` on the qubits, in the part in which `j` has been discarded. -/
@[expose] noncomputable def Layout.part {n : ℕ} {J X : Type} {B : X → Type} (lay : Layout (BitVec n × J) B) (x : X)
    (c : B x → ℂ) (j : J) (y : BitVec n) : ℂ := ∑ᶠ (b) (_ : lay ⟨x, b⟩ = some (y, j)), c b

/-- From a basis state, a branch leads to ONE part of the image under `U`: nothing counts as discarded before the qubits
have been measured or given back. -/
@[expose] def Branches.Separate {n : ℕ} {J X : Type} {A B : X → Type} (p : Branches)
    (U : ∀ x, Matrix (B x) (A x) ℂ) (lay : Layout (BitVec n × J) A) (lay' : Layout (BitVec n × J) B) : Prop :=
  ∀ l ∈ p, ∀ x a, ∀ s ∈ lay ⟨x, a⟩, let left := channel {l} (single s.1 s.1 1)
    left ≠ 0 → ∃ j, left = vecMulVec (lay'.part x (U x · a) j) (star (lay'.part x (U x · a) j))

open Classical in
/-- `n` qubits. A basis state lies on them and in a part `J` that has been discarded (measured, or traced out, which
`InputTrial.ErasedBy` excludes): there is no interference between states with different discarded parts, and what is
discarded stays so. -/
@[expose] def banks (n : ℕ) (J : Type) : Hardware Branches (BitVec n × J) where
  append := Set.image2 (· ++ ·)
  name _ p := p
  applies p _ _ _ U lay lay' := p.On n ∧
    ((∀ σ : QState n, (p.channel σ).trace = σ.trace) ∧ p.Separate U lay lay') ∧
    (∀ b b' s, lay' b = some s → lay' b' = some s → b = b') ∧
    (∀ x a, (lay ⟨x, a⟩).isSome → {b | U x b a ≠ 0}.Finite ∧ ∀ b, U x b a ≠ 0 → (lay' ⟨x, b⟩).isSome) ∧
    ∀ x a s x' a' s', lay ⟨x, a⟩ = some s → lay ⟨x', a'⟩ = some s' →
      let after := ∑ᶠ (b) (b') (r ∈ lay' ⟨x, b⟩) (r' ∈ lay' ⟨x', b'⟩) (_ : r.2 = r'.2),
        single r.1 r'.1 (U x b a * star (U x' b' a'))
      if s.2 = s'.2 then p.channel (single s.1 s'.1 1) = after else
        ∀ b b', ∀ r ∈ lay' ⟨x, b⟩, ∀ r' ∈ lay' ⟨x', b'⟩, U x b a ≠ 0 → U x' b' a' ≠ 0 → r.2 ≠ r'.2
  shows p _ v lay := p = {[]} ∧ Holding v fun a => (lay a).map (·.1)
  leaves p _ v alike lay := p = {[]} ∧ Only (fun y => y.1.getLsbD) v alike lay

/-- The qubits `a`, `a + d`, `a + 2 d`, … hold the bits `l`; all others are zero. -/
@[expose] def HoldsOnly {n : ℕ} (a d : ℕ) (l : List Bool) (s : BitVec n) : Prop :=
  0 < d ∧ ∀ i, s.getLsbD i ↔ ∃ k, i = a + d * k ∧ l.getD k false

/-- Qubits are measured, with the outcomes `found`; then, if `flip` is set, a NOT gate follows for each outcome one. -/
abbrev QAct.group (found : List (ℕ × Bool)) (flip : Bool) : List QAct :=
  found.map (fun x => .read x.1 x.2) ++ (found.filter (flip && ·.2)).map fun x => .gate .x fun _ => x.1

/-- The qubits `qs` are measured; then those that were found in the state one are flipped. -/
@[expose] def Branches.reset (qs : List ℕ) : Branches := {l | ∃ found, found.map (·.1) = qs ∧ l = QAct.group found true}

/-- The number of qubits, the place `a`, `d` of the input register (`HoldsOnly`), and a list of acts and resets. -/
abbrev QAct.Plan : Type := ℕ × ℕ × ℕ × List (QAct ⊕ List ℕ)

/-- The branches of such a list: apart from the flips of a reset, no act depends on an outcome. -/
@[expose] def Branches.planned (acts : List (QAct ⊕ List ℕ)) : Branches :=
  acts.foldr (fun step => Set.image2 (· ++ ·) (step.elim ({[·]}) reset)) {[]}

/-- The acts lead from `n` qubits to `n` qubits and apply the operator `U`, which is determined up to a phase: nothing
is lost with the qubits that are given back. -/
@[expose] def QAct.Apply (n : ℕ) (l : List QAct) (U : QState n) : Prop := ∀ σ, l.foldl apply ⟨n, σ⟩ = ⟨n, .conj U σ⟩

/-- A sequence of groups (`QAct.group`), on qubits from the number `base` on. -/
@[expose] def QAct.Cleared (base : ℕ) (l : List QAct) : Prop := ∃ groups : List (List (ℕ × Bool) × Bool),
  l = groups.flatMap fun g => group (g.1.map fun x => (base + x.1, x.2)) g.2

/-- The acts measure and reset qubits; their operator `U` has the entries zero and one. -/
@[expose] def QAct.Clear (n : ℕ) (l : List QAct) (U : QState n) : Prop :=
  Apply n l U ∧ Cleared 0 l ∧ ∀ u v, U u v = 0 ∨ U u v = 1

/-- Two branches with their operators, up to a COMMON phase: between measurements and resets they apply the
same acts. -/
inductive QAct.Twins (n : ℕ) : List QAct → QState n → List QAct → QState n → Prop
  | nil : Twins n [] 1 [] 1
  | common {g U l K l' K'} : (∀ q b, .read q b ∉ g) → Apply n g U → Twins n l K l' K' →
      Twins n (g ++ l) (K * U) (g ++ l') (K' * U)
  | apart {g U g' U' l K l' K'} : Clear n g U → Clear n g' U' → Twins n l K l' K' →
      Twins n (g ++ l) (K * U) (g' ++ l') (K' * U')

/-- The outcome, if the act is a measurement. -/
@[expose] def QAct.outcome : QAct → Option Bool
  | read _ b => some b
  | _ => none

/-- The branches erase what is not kept. They discard nothing but the qubits that they measure. A branch that occurs
leaves the part of the final state in which `j` has been discarded, and its measurement number `k` finds the bit
`place k` of `j`. The phase is the same for all inputs and for any two branches, as if the measured qubits had been set
aside unmeasured. -/
@[expose] def InputTrial.ErasedBy {Y J : Type} {n : ℕ} (F : InputTrial Y) (body : Branches) (start : F.X → BitVec n)
    (lay : Layout (BitVec n × J) fun x => (F.R x).T) : Prop :=
  ∃ (κ : Type) (gone : J ↪ (κ → Bool)) (place : ℕ → κ), F.Erased (·.1.getLsbD) (gone ·.2) lay ∧
    let Leaves (l : List QAct) (K : QState n) := ∀ x, (K · (start x)) ≠ 0 →
      ∃ j, (K · (start x)) = lay.part x ((F.R x).circuit.mat · ()) j ∧
        ∀ k, gone j (place k) = (l.filterMap QAct.outcome).getD k false
    ∀ l ∈ body, ∀ l' ∈ body, ∃ K K', QAct.Twins n l K l' K' ∧ Leaves l K ∧ Leaves l' K'

open Classical in
/-- The branches `p y` take `n` new qubits, write the input, carry out the circuit, measure, and give the qubits back;
`y` is the output. The acts `body` that carry out the circuit follow one plan, which is among `plans`, and do so for
EVERY input `x`, written in the place that the plan names; they erase what is not kept and leave the input in its
place. The acts `last` measure all qubits and may reset them. -/
@[expose]
def InputTrial.RunBy {Y : Type} (F : InputTrial Y) (p : Y → Branches) (plans : Set QAct.Plan := .univ) : Prop :=
  ∃ (n : ℕ) (J : Type) (j : J) (a d : ℕ) (start : F.X → BitVec n) (write body : Branches)
    (lay : Layout (BitVec n × J) fun x => (F.R x).T) (last : Y → Branches),
    (∀ x, HoldsOnly a d (F.bits x) (start x)) ∧
    (banks n J).applies write (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) (fun _ => some (0, j))
      (fun _ => some (start F.input, j)) ∧
    Compiles (banks n J) body (fun x => (F.R x).circuit) (fun s => some (start s.1, j)) lay ∧
    (∃ acts, (n, a, d, acts) ∈ plans ∧ body ⊆ .planned acts) ∧
    (F.ErasedBy body start lay ∧ F.Stays (fun s k => s.1.getLsbD (a + d * k)) lay) ∧
    (∀ y, ((last y).On n ∧ ∀ l ∈ last y, QAct.Cleared 0 l ∧ ∀ q < n, ∃ b, .read q b ∈ l) ∧
      ∀ t t', ∀ s ∈ lay ⟨F.input, t⟩, ∀ s' ∈ lay ⟨F.input, t'⟩,
        ((last y).channel (single s.1 s'.1 1)).trace = if s.1 = s'.1 ∧ (F.R F.input).out t = y then 1 else 0) ∧
    ∀ y, ∀ l ∈ p y, ∃ l₀ ∈ write, ∃ l₁ ∈ body, ∃ l₂ ∈ last y, l = .fresh 0 n :: l₀ ++ l₁ ++ l₂ ++ [.free n]

/-- A run of the circuit `F` by one of the `plans`. The acts are followed by the record of a word, from which `read`
gives the output; all ways in which the run may go on begin like this, with branches from the same sets. -/
@[expose] def InputTrial.following {Ω Y : Type} {ar : Arity Ω Empty} (F : InputTrial Y) (plans : Set QAct.Plan) {m : ℕ}
    (read : BitVec m → Y) : Behavior (Sight ar) Y :=
  .once fun y l => ∃ (base : ℕ) (p : BitVec m → Branches),
    let events (s : BitVec m) (b : List QAct) : List (Event ar) :=
      b.map (fun a => .act (a.shift base)) ++ (toWords s).map .note
    F.RunBy (fun y => ⋃ s ∈ read ⁻¹' {y}, p s) plans ∧ (∃ s, ∃ b ∈ p s, read s = y ∧ l.map (·.1) = events s b) ∧
      ∀ e ∈ l.head?, ∀ r ∈ e.2, ∃ s, ∃ b ∈ p s, events s b <+: r

/-- A run of the circuit `F` by any plan. -/
abbrev InputTrial.behavior {Ω Y : Type} {ar : Arity Ω Empty} (F : InputTrial Y) {m : ℕ} (read : BitVec m → Y) :
    Behavior (Sight ar) Y := F.following .univ read

/-- A run of a circuit without input. -/
abbrev Trial.behavior {Ω Y : Type} {ar : Arity Ω Empty} (R : Trial Y) {m : ℕ} (read : BitVec m → Y) :
    Behavior (Sight ar) Y := R.closed.behavior read

/-- The call `q` is a run of the circuit `R q`. The law of the answers is Born's if all branches halt and none is
stopped. Classical steps after the last stage `holds` may be left to `read`. -/
@[expose] def Display.trials {Ω : Type} {ar : Arity Ω Empty} {S : Interface} (R : ∀ q, Trial (S.Answer q))
    {m : S.Query → ℕ} (read : ∀ q, BitVec (m q) → S.Answer q) : Display S (Sight ar) :=
  .onMachine fun q => (R q).behavior (read q)

/-- The plans for `F` are looked up under the set of all contents of its input register. A circuit without input is
generated for the data at hand. -/
@[expose] def InputTrial.lookUp {Y : Type} (F : InputTrial Y) (page : Set (List Bool) → Set QAct.Plan) :
    Set QAct.Plan := {plan | Set.range F.bits = {[]} ∨ plan ∈ page (.range F.bits)}

/-- The call `q` is a run of one of the circuits in `R q`, which differ in what the paper leaves open, by a plan on
`page q`. -/
@[expose]
def Display.onInputs {Ω : Type} {ar : Arity Ω Empty} {S : Interface} (R : ∀ q, Set (InputTrial (S.Answer q)))
    {m : S.Query → ℕ} (read : ∀ q, BitVec (m q) → S.Answer q) (page : S.Query → Set (List Bool) → Set QAct.Plan) :
    Display S (Sight ar) :=
  .onMachine fun q l o => l = [] ∧ o = none ∨ ∃ F ∈ R q, F.following (F.lookUp (page q)) (read q) l o

/-- A page for each kind of circuits that a program calls, with at most one plan for each set of contents of an input
register. The statements number the kinds. -/
abbrev Book : Type := {book : ℕ → Set (List Bool) → Set QAct.Plan // ∀ kind S, (book kind S).Subsingleton}

/-- A book for the numbers that are told and the code of further parameters. A statement that fixes the books first says
that the operations of the circuits do not depend on their inputs (Convention A.9 of paper 1). -/
abbrev Books : Type := List ℕ → BinaryTree → Book

end QL
