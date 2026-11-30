/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Guest.Behind
public import QLStatement.Base.Model.Listing
public import QLStatement.Base.Tie.Guest.Clocked
public import QLStatement.Base.Tie.Run.Strays

/-! TRUSTED. An algorithm that is given a circuit, with its templates written out on the machine. -/

public section

namespace QL.Common

open Crypto Density

variable {G : Type} [Gates G] [Enc G]

variable {a W : ℕ} (ρ ω : ℕ) (σ : QState a)

variable [Gates.Matrices G]

/-! ## From coherent calls to circuits -/

/-- How an event is passed on: a record or a coin as it is, the query for a template as the listing, in parts, of this
template written out; the outcomes, in the answer to the last part, are the answer. -/
@[expose] def Relayed (Z : Glue G) (D : QuantumCircuit G) {V W : ℕ} :
    Event (oracleAndCoin V) → List (Event (oracleAndCoin W)) → Prop
  | .note x, l => l = [.note x]
  | .call ⟨none, q, x⟩, l => l = [.call ⟨none, q, x⟩]
  | .call ⟨some none, q, x⟩, l => ∃ T R, ∃ (e : BitVec W × BitVec W) (es : List _), IsQuery q T ∧
      Copies T D (Z.lines D.inputQubits D.outputQubits D.otherQubits) R ∧ IsListing ρ ω ((e :: es).map (·.1)) R ∧
      x = word V (bitsOf (List.ofFn fun i : Fin T.qubits => e.2.getLsbD i)) ∧
      l = (e :: es).reverse.map fun e => .call ⟨some none, e.1, e.2⟩
  | _, _ => False

/-- Told `told` and given `input'`, the classical program `P`, whose queries have `W` bits, halts within `time` steps.
The circuits that it has run on copies of `σ` are templates written out, with copies of `D` without its measurements and
of its inverse; the list `l'` of the templates (the latest first) is in `E`, the sizes of the circuits, a gate being one
step, add up to at most `size l'`, and the run takes at most `spent l'` steps. The law of the output satisfies `Φ`.
Whatever `P₀` executes on `input`, told `κ` and `u`, the program executes it too, event by event, unless some outcomes
are impossible. -/
@[expose] def PolyOracleProgram.Relays {γ : Type} [Enc γ] (P P₀ : PolyOracleProgram) (Z : Glue G) (D : QuantumCircuit G)
    (σ : QState D.otherQubits) (κ u : ℕ) (told : List ℕ) (W : ℕ) (input input' : List Word)
    (size spent : List (Template G) → ℕ) (time : ℕ) (E : List (Template G) → Prop) (Φ : PMF (Option γ) → Prop) : Prop :=
  HasRun ρ ω σ P.prog told input' W (P.width κ u) time
    (fun l steps =>
      ∃ l', List.Forall₂ (fun S R => Copies S D (Z.lines D.inputQubits D.outputQubits D.otherQubits) R) l' l ∧
      (l.map Routine.size).sum ≤ size l' ∧ steps ≤ spent l' ∧ E l') Φ ∧
    ∀ B : Behavior (Sight (oracleAndCoin (P₀.width κ u))) (Option γ),
      QL.Executes _ ⊤ [κ, u] input P₀.prog B (m := P₀.width κ u) (orFailure Says) →
      QL.Executes (oracleAndCoin W) ⊤ told input' P.prog
        (Behavior.unless (fun l o => ∃ l₀ parts, List.Forall₂ (fun s => Relayed ρ ω Z D s.1) l₀ parts ∧
          l.map (·.1) = parts.flatten ∧ B l₀ o) fun t => ¬Possible G ρ ω σ t.reverse)
        (m := P.width κ u) fun r o => ∀ y ∈ o, orFailure Says r y

/-- AN ALGORITHM THAT IS GIVEN THE CIRCUIT `D`, IN TIME LINEAR IN ITS SIZE. The classical program is given `x` in `κ`
words, a zero and `u` ones, which makes `k` words, and then the listing of `D`; it is told `k` and the orders of
magnitude of `N` and of the size of `D`. The size of the circuits is at most `(N + 1) (|D| + 1)` times a polynomial in
`k` and `lg N`; on the machine, where a number takes `ω` words, the time has the further factor `ω`. The constant `e`
makes room for the qubits and the numbers of the gates of `G`; `width` is the number of words of a query, as an
expression in the number that is told; like `Z`, it is fixed before the programs and the inputs. This form serves for
all programs `P₀` (`WritesOut`), where `N` need not be a function of the input; if it is one, nothing but lengths is
told (`PolyOracleProgram.Unrolls`). -/
@[expose] def PolyOracleProgram.Written {α γ : Type} [Enc α] [Enc γ] (P : PolyOracleProgram) (e : ℕ) (Z : Glue G)
    (width : LenExpr) (P₀ : PolyOracleProgram) (u : ℕ) (x : α) (D : QuantumCircuit G) (σ : QState D.otherQubits)
    (N : ℕ) (E : List (Template G) → Prop) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ κ input, Gives κ input x →
    let k := κ + u + 1
    let n := Nat.clog 4 (3 * N + 2 * k + 2)
    let g := Nat.clog 4 (D.size + k + 1)
    let ω := numberWords n g + e
    let T := (N + 1) * (D.size + 1) * P.time k n
    let told := listingLevel k n g
    P.Relays (5 + e) ω P₀ Z D σ κ u [told] (64 * width.eval told) input
      (input ++ 0 :: .replicate u 1 ++ listing (5 + e) ω D.lines) (fun _ => T) (fun _ => T * ω) (T * ω) E Φ

variable (G) in
/-- From the model of coherent calls to the machine (paper 3, Section 2.1; Section 19.1 of paper 2 has the same model),
for ALL programs `P` with the exponents `a` and `C` and outputs with an injective code. The program `W P` is ONE host
with the guest `P`, which stands behind one list of instructions and has its calls of the recorder put back; its
exponents do not depend on `P`. What `P` does with coherent calls to a circuit and copies of its advice, told `u`, the
program `W P` does with the circuits written out, given `u` in unary. The list of the templates has every property `E`
that it surely has in the runs of `P`, such as a bound for the number of calls. -/
@[expose] def WritesOut (e a C : ℕ) (W : PolyOracleProgram → PolyOracleProgram) : Prop :=
  ∃ (H : HostProgram _ Empty _ Empty) (l : List (Instr _ Empty)) (C' : ℕ) (Z : Glue G) (width : LenExpr),
    ∀ A, let P : PolyOracleProgram := ⟨A, a, C⟩
  W P = ⟨H.plug ((Machine.louder A).behind l), a, C'⟩ ∧
  ∀ (α γ : Type) [Enc α] [Enc γ] [Enc.Injective γ] (u : ℕ) (x : α) (D : QuantumCircuit G) (σ : D.State)
    (ok : Template G → Prop) Q N
    (Φ : PMF (Option γ) → Prop), D.WellFormed → P.CoherentWithState u x D σ ok Q N Φ →
      ∀ E, P.Asks u x (D.specWithState σ G) E → (W P).Written e Z width P u x D σ.1 N E Φ

end QL.Common
