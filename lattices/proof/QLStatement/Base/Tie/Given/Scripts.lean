/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Gates
public import QLStatement.Base.Tie.Given.Templates
public import QLStatement.Base.Tie.Run.Asking

/-! TRUSTED. Printed algorithms with coherent calls, over the gates of the print and over other sets of gates. -/

public section

namespace QL

/-! ## Scripts

Algorithms with coherent calls as they are printed: a text, and the circuits that it generates around a given circuit;
circuits that are built from a given circuit and passed on. -/

section

open Common

variable {α β I : Type} {O : I → Type}

/-- A text, and for each of its calls the circuit that is run. -/
structure Script (α : Type) : Type 1 where
  S : Interface
  text : Alg S α
  circuit : ∀ q, Trial (S.Answer q)

/-- The script that never ends. -/
@[expose] def Script.stuck : Script α := ⟨noInterface, .stuck, fun q : Empty => q.elim⟩

/-- An algorithm with coherent calls: the scripts that it may follow when the given circuit is `𝓢`. -/
abbrev Printed (α : Type) : Type 1 := ∀ ⦃a o⦄, Socket a o → Script α → Prop

/-- A construction: the circuits that may be built from the given circuit. -/
abbrev Construction : Type 1 := ∀ ⦃a o⦄, Socket a o → ∀ ⦃a' o'⦄, Socket a' o' → Prop

namespace Printed

/-- No call is made. -/
@[expose] def alone (t : Alg noInterface α) : Printed α := fun _ _ _ s => s = ⟨noInterface, t, fun q : Empty => q.elim⟩

/-- The algorithm as a part of the text `f`. -/
@[expose] def within (P : Printed α) (f : ∀ {S}, Alg S α → Alg S β) : Printed β :=
  fun _ _ 𝓢 s => ∃ s', P 𝓢 s' ∧ s = ⟨s'.S, f s'.text, s'.circuit⟩

/-- The algorithm is applied to a circuit that is built from the given one. -/
@[expose] def after (P : Printed α) (B : Construction) : Printed α :=
  fun _ _ 𝓢 s => ∃ (a' o' : ℕ) (𝓢' : Socket a' o'), B 𝓢 𝓢' ∧ P 𝓢' s

/-- `n` fair bits. They are a circuit of Hadamard gates like any other call, so that an algorithm can be run inside a
unitary circuit; the program's own coin is not used for them. -/
@[expose] def toss (n : ℕ) : Printed (Fin n → Bool) := fun _ _ _ s => s = ⟨coinSig, .ask (S := coinSig) n, Trial.coins⟩

/-- The call `q` of the text `u` is answered by a run of the algorithm `P q`, on fresh qubits, or it never returns. A
call of the second kind does not occur in a branch that halts, and halting stands beside the clause. -/
@[expose] def calling {S : Interface} (u : Alg S α) (P : ∀ q, Printed (S.Answer q)) : Printed α :=
  fun _ _ 𝓢 s => ∃ r : ∀ q, Script (S.Answer q), (∀ q, P q 𝓢 (r q) ∨ r q = .stuck) ∧
    let S' : Interface := ⟨Σ q, (r q).S.Query, fun q => (r q.1).S.Answer q.2⟩
    s = ⟨S', u.subst fun q => (r q).text.subst fun q' => .ask (S := S') ⟨q, q'⟩, fun q => (r q.1).circuit q.2⟩

end Printed

/-- A query to the circuit; `rd` reads the answer off the output bits. -/
@[expose]
noncomputable def Socket.answer {a o : ℕ} (𝓢 : Socket a o) {I O : Type} [Enc I] (rd : List Bool → Option O) (x : I) :
    Caller 𝓢.W 1 (Option O) :=
  (𝓢.run fun k => (bitsOf x).getD k false).map fun y => if (bitsOf x).length ≤ a then rd (.ofFn y) else none

/-- One run of the circuit `R 𝓢`, the registers of the calls starting in `|0⟩`. -/
@[expose] def Printed.once {α : Type} {r : ℕ} (R : ∀ ⦃a o⦄ (𝓢 : Socket a o), Caller 𝓢.W r α) : Printed α :=
  fun _ _ 𝓢 s => s = ⟨⟨Unit, fun _ => α⟩, .ask (S := ⟨Unit, fun _ => α⟩) (), fun _ => (R 𝓢).trial 𝓢.zero⟩

variable [Enc I] [∀ x, Enc (O x)]

/-- The circuit as an oracle, as `QuantumCircuit.solver`. -/
@[expose] noncomputable def Socket.ask {a o : ℕ} (𝓢 : Socket a o) (x : I) : Trial (Option (O x)) :=
  (𝓢.answer reading x).trial 𝓢.zero

/-- A classical algorithm that runs the given circuit; the answer to `x` is read up to the size `bd x`. Fair bits are
drawn as in `toss`. -/
@[expose] def Printed.asking (bd : I → ℕ) (t : Alg (Ask I O) α) : Printed α :=
  fun _ _ 𝓢 s => s = ⟨Ask I O, t, Sum.rec Trial.coins fun x => (𝓢.ask x).map (clip (bd x))⟩

/-- A classical algorithm whose query `x` is answered by the algorithm `P x`, up to the size `bd x`. -/
@[expose] def Printed.via (bd : I → ℕ) (t : Alg (Ask I O) α) (P : ∀ x, Printed (Option (O x))) : Printed α :=
  calling t (Sum.rec toss fun x => (P x).within fun s => s.bind fun y => .pure (clip (bd x) y))

/-- The unitary circuit that belongs to the circuits `R 𝓢 x` with measurements: `Socket.Implements` as a construction,
which yields circuits with `a'` input and `o'` output qubits only. -/
@[expose]
def purification {a' o' r : ℕ} (R : ∀ ⦃a o⦄ (𝓢 : Socket a o), (Fin a' → Bool) → Caller 𝓢.W r (Fin o' → Bool)) :
    Construction := fun _ _ 𝓢 a'' o'' 𝓢' => ∃ (_ : a'' = a') (_ : o'' = o') (𝓡 : Socket a' o') (start : _),
  HEq 𝓢' 𝓡 ∧ start (fun _ => 𝓢.zero) = 𝓡.zero ∧ 𝓡.Implements (R 𝓢) start

variable {G : Type} [Gates G] [Gates.Matrices G] (C : QuantumCircuit G) (u : ℕ) [Enc α] [Enc β] (x : α)
  (A : Printed (Option β))

/-- In the format of `Coherent`: with copies of `C`, the classical program `P` follows the printed algorithm `A`. All
calls, also those for fair bits, are templates and count in the size. -/
@[expose] def Common.PolyOracleProgram.Follows (P : PolyOracleProgram) (G' : Type := Crypto.Gate) [Gates G']
    [Gates.Matrices G'] [Enc G'] : Prop :=
  ∃ s, A C.socket s ∧ P.ExecutesAt C s.circuit u x s.text G'

end

/-! ## Other sets of gates

A printed algorithm over another set of gates: each gate is replaced by a word that is close to it. -/

open Crypto Matrix

variable {G₀ G G' : Type} [Gates G₀] [Gates G] [Gates G'] [Gates.Matrices G₀] [Gates.Matrices G]
  [Gates.Matrices G'] (ε : ℝ)

/-- Up to a global phase, the gates `l` act as the gates `l₀` with an error of at most `ε` in operator norm. -/
@[expose] def Placed.Within {w : ℕ} (l₀ : List (Placed w G₀)) (l : List (Placed w G)) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ, stateDistance (circuitOperator l *ᵥ ψ) (z • circuitOperator l₀ *ᵥ ψ) ≤ ε * stateNorm ψ

open Staged in
/-- The words one after the other; after each of them all qubits are seen. -/
@[expose] noncomputable def Staged.wordwise {n : ℕ} : List (List (Placed n)) → Staged (BitVec n) (BitVec n)
  | [] => map id
  | u :: l => step (circuitOperator u) ⨾ holdsBits (fun y (i : Fin n) => y[i]) ⨾ wordwise l

namespace Common

open Staged in
/-- The words `l` on the qubits of `C`. Further qubits stand for the input register: the input is added to them before
the first word and after the last. -/
@[expose]
noncomputable def QuantumCircuit.byWords
    (C : QuantumCircuit G) (l : List (List (Placed (C.inputQubits + C.outputQubits + C.otherQubits)))) :
    Socket C.inputQubits C.outputQubits :=
  ⟨BitVec C.otherQubits × (Fin C.inputQubits → Bool), (0, fun _ => false), fun x =>
    let place (p : (Fin C.outputQubits → Bool) × BitVec C.otherQubits × (Fin C.inputQubits → Bool)) :=
      C.join (.ofFn fun i => x i ^^ p.2.2 i) (.ofFn p.1) p.2.1
    map place ⨾ wordwise l ⨾ (map place).adj⟩

/-- `𝓢` is `C` gate by gate, each gate being replaced by a word over the gates of the machine; the errors add up to at
most `ε`. -/
@[expose] def QuantumCircuit.Spelt (C : QuantumCircuit G) (ε : ℝ) (𝓢 : Socket C.inputQubits C.outputQubits) : Prop :=
  ∃ l : List (ℝ × _), List.Forall₂ (fun g w => Placed.Within w.1 [g] w.2) C.gates l ∧ (l.map (·.1)).sum ≤ ε ∧
    𝓢 = C.byWords (l.map (·.2))

namespace Template

/-- Each gate is replaced by a word that is close to it as an operator on all qubits, and the other steps are kept; the
errors add up to at most the given number. -/
inductive Translates {w r : ℕ} : ℝ → List (Step w r G₀) → List (Step w r G) → Prop
  | nil {η} : 0 ≤ η → Translates η [] []
  | word {δ η g s₀ s} {l : List (Placed w G)} : Placed.Within δ [g] l → Translates η s₀ s →
      Translates (δ + η) (.gate g :: s₀) (l.map (.gate (G := G)) ++ s)
  | call {η b ins outs k s₀ s} : Translates η s₀ s → Translates η (.call b ins outs k :: s₀) (.call b ins outs k :: s)
  | zero {η k t s₀ s} : Translates η s₀ s → Translates η (.zero k t :: s₀) (.zero k t :: s)
  | swap {η c k k' s₀ s} : Translates η s₀ s → Translates η (.swap c k k' :: s₀) (.swap c k k' :: s)

/-- The template is the translation of one over the gates of the machine that carries out `R`. -/
@[expose]
def RunsWithin {Y : Type} (T : Template G') (ε : ℝ) (C : QuantumCircuit G) (out : List Bool → Y) (R : Trial Y) : Prop :=
  ∃ blocks, let T₀ : Template := ⟨T.qubits, T.registerCount, blocks⟩
    T₀.Runs C out R ∧ Translates ε T₀.steps T.steps

end Template

variable [Enc G'] (C : QuantumCircuit G) {S : Interface} (R : ∀ q, Trial (S.Answer q)) {α β : Type} [Enc α] [Enc β]

variable (G') in
/-- As `templateDisplay`, up to the translation. -/
@[expose] noncomputable def wordsDisplay (out : ∀ q, List Bool → S.Answer q) (W : ℕ) :
    Display S (Sight (oracleAndCoin W)) :=
  queryDisplay (fun q (T : Template G') => T.WellFormed C.inputQubits C.outputQubits ∧ T.RunsWithin ε C (out q) (R q))
    out W

/-- The runs of `t` that make at most `N` calls. The others do not end, so a program that halts and shows a complete
execution of `t.atMost N` has carried out a whole run of `t`: a smaller `N` asks more. -/
@[expose] def _root_.QL.Alg.atMost (N : ℕ) (t : Alg S β) : Alg S β := (t.budget N).bind (·.elim .stuck .pure)

variable (G') in
/-- As `PolyOracleProgram.Follows`, the templates being translated to the gates `G'`, with errors of at most `ε` in
all. -/
@[expose] def PolyOracleProgram.FollowsOver (P : PolyOracleProgram) (u : ℕ) (x : α) (A : Printed (Option β)) : Prop :=
  ∃ s out, ∃ (N : ℕ) (δ : ℝ), N * δ ≤ ε ∧ A C.socket s ∧
    P.Behaves u x (fun _ => ⊤) fun W => (s.text.atMost N).Shown (wordsDisplay G' δ C s.circuit out W)

/-- The quantum program `P` follows the printed algorithm `A`; in each call it applies the gates of `C` one by one. -/
@[expose] def PolyQuantumProgram.Follows (P : PolyQuantumProgram) (C : QuantumCircuit) (u : ℕ) (x : α)
    (A : Printed (Option β)) : Prop :=
  ∃ s, A (C.byWords (C.gates.map ([·]))) s ∧ P.Executes s.circuit u x s.text

omit [Enc β] in
/-- The algorithm `A` applied to `C`, each copy of `C` being carried out gate by gate with an error of at most `ε/N`,
where `N` bounds the number of runs. The number of copies in a run is not bounded here: the total error is bounded by
the clause on the law that stands beside. The result does not depend on the circuit to which it is applied. -/
@[expose] def _root_.QL.Printed.spelt (A : Printed β) (C : QuantumCircuit G) (ε : ℝ) : Printed β := fun _ _ _ s =>
  ∃ 𝓢, ∃ (N : ℕ) (δ : ℝ), N * δ ≤ ε ∧ C.Spelt δ 𝓢 ∧ A.within (Alg.atMost N) 𝓢 s

/-- As `PolyQuantumProgram.Follows`, the gates of `C` being replaced by words; the factor `2^(-|x|-u)` leaves room for
the copies in a run. -/
@[expose] def PolyQuantumProgram.FollowsOver (P : PolyQuantumProgram) (u : ℕ) (x : α) (A : Printed (Option β)) : Prop :=
  ∃ s, A.spelt C (ε / 2 ^ ((bitsOf x).length + u)) C.socket s ∧ P.Executes s.circuit u x s.text

end Common

end QL
