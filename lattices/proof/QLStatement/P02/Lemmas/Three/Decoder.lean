/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.ProgramCode
public import PaperDefs.Common.Circuits
public import QLStatement.P02.Text.Three.Chained
public import QLStatement.Base.Routines.Chain

/-! TRUSTED. Lemma 19.4 of paper 2, which is Lemma 2.4 of paper 3: from algorithms to decoders. Cosets in `𝔾 / X^*` and
points of `𝔾` are given by their `k = n'` coefficients, modulo `R = 2^l` for cosets. -/

public section

namespace QL.P02

open Crypto Common

variable {k l w : ℕ} {G : Type} [Gates G]

/-- A coin, and an oracle from `a` bits to `o` bits. -/
abbrev runAr (a o : ℕ) : Arity (Adjoin (Adjoin Empty)) Empty := (Arity.empty.adjoin ⟨a, o, 1⟩).withCoin

/-- In a description the coin has the number `0` and the oracle the number `1`. -/
@[expose] def nameNo : Adjoin (Adjoin Empty) → ℕ := (·.elim 0 fun _ => 1)

/-- The coin returns the bits `r`, a word at a time, and the runs return `u`. -/
@[expose] noncomputable def givenRuns {a o : ℕ} (r : List Bool) (u : List (List Bool)) : OracleLaw (runAr a o)
  | h, none, _ => .pure (word 64 (r.drop (64 * h.log.length)))
  | h, some none, _ => .pure (word o (u.getD h.base.log.length []))

/-- Given the coset `x` and the coins `r`, whatever `j` runs return, `P` halts within `t` steps, it asks for runs on
`input` of the outputs so far, and a point that it outputs is `output` of them all; the runs for which it does not ask
have the input `0`. -/
@[expose] def AsksAs (P : Prog (Adjoin (Adjoin Empty)) Empty) {a : ℕ} (o t j : ℕ) (x : Coset k l) (r : List Bool)
    (input : List (List Bool) → Fin a → Bool) (output : List (List Bool) → Coefficients k) : Prop :=
  ∀ u, u.length = j → (∀ y ∈ u, y.length = o) →
    (givenRuns (a := a) (o := o) r u).prob (m := 64 * t) P [(wordsOf x).length] t (wordsOf x) (fun e =>
      (∀ i < j, input (u.take i) = fun b : Fin a => (e.side.base.log.reverse[i]?.elim 0 Prod.fst).getLsbD b) ∧
        ∀ y, Says e.out y → output u = y) = 1

/-- The coin is fair, and a call of the oracle is a run of the given circuit on a fresh copy of the advice; `ν` is the
law of the output of a run. -/
@[expose] noncomputable def freshRuns {a o : ℕ} (ν : (Fin a → Bool) → PMF (Fin o → Bool)) : OracleLaw (runAr a o) :=
  .withCoin fun _ => fun | none => fun q => (ν fun i => q[i]).map .ofFnLE

/-- On the coset `x` the program takes at most `t` steps and makes at most `j` runs, whatever the coins and the outputs
of the runs are; it outputs a point with the law `μ`. -/
structure Consults (P : Prog (Adjoin (Adjoin Empty)) Empty) {a o : ℕ} (ν : (Fin a → Bool) → PMF (Fin o → Bool))
    (t j : ℕ) (x : Fin k → ZMod (2 ^ l)) (μ : PMF (Fin k → ℤ)) : Prop where
  steps : HaltsWith (runAr a o) P [(wordsOf x).length] t (wordsOf x)
  runs : ∀ O : Oracle (runAr a o), ∀ r ∈ runsWith P [(wordsOf x).length] t (wordsOf x) O 0,
    r.calls (.inl (some none)) ≤ j
  law : ∀ y, (freshRuns ν).prob (m := 64 * t) P [(wordsOf x).length] t (wordsOf x) (Says ·.out y) = μ y

section
variable [Gates.Matrices G]

/-- The vector `𝔞`: the qubits `coin i` are in the state `(|0⟩ + |1⟩)/√2`, the qubits `reg r ·` hold a copy of `φ` for
each `r`, and the other qubits are in the state `|0⟩`. -/
@[expose]
noncomputable def adviceVec {n c j : ℕ} (φ : BitVec w → ℂ) (coin : Fin c → Fin n) (reg : Fin j → Fin w → Fin n)
    (h : BitVec n) : ℂ :=
  open Classical in
  if ∀ q, (∀ i, coin i ≠ q) → (∀ r p, reg r p ≠ q) → h[q] = false then
    (√2 : ℝ)⁻¹ ^ c * ∏ r, φ (.ofFnLE fun p => h[reg r p]) else 0

/-- With copies of `V` the template carries out the circuit `𝓤`. The input bit `i` lies on the qubit `ins i` and the
output bits on the qubits from `out` on; in the state `start g` of the work register the registers hold `g` and the
other qubits are in the state `|0⟩`. -/
@[expose] def CarriesWith (S : Template G) (V : QuantumCircuit G) {a o j : ℕ} (𝓤 : Socket a o) (ins : Fin a → ℕ)
    (out : ℕ) (start : (Fin j → BitVec V.otherQubits) → 𝓤.W) : Prop :=
  ∃ place : (Fin a → Bool) → (Fin o → Bool) × 𝓤.W → BitVec S.qubits × (Fin S.registerCount → BitVec V.otherQubits),
    (∀ x p, (∀ i, (place x p).1.getLsbD (ins i) = x i) ∧ ∀ i : Fin o, (place x p).1.getLsbD (out + i) = p.1 i) ∧
    (∀ x g, let y := place x (fun _ => false, start g)
      List.ofFn y.2 = .ofFn g ∧ ∀ q, (∀ i, ins i ≠ q) → y.1.getLsbD q = false) ∧
    Compiles (Template.hardware G V S.qubits S.registerCount) S.steps 𝓤.circuit (fun p => some (place p.1 p.2))
      fun p => some (place p.1 p.2)

/-- The circuit `D` with `k l` input bits is the template `S` written out with copies of `V`, without its measurements,
on the qubits `reg r ·` of the work register. A run with the advice `σ` has the law `ν σ`, and `copy σ φ` says that the
unit vector `φ` may stand for `σ` in `𝔞`. With the vector `𝔞` for `64 t` coins (a step tosses at most a word) it has
the law of every program that `d` describes; the output register holds `64 t + 1` bits for each coefficient. The
template carries out the printed circuit on the coset and the coins: the values that it computes, the inputs of the runs
and the output, are those of these programs (what else `work` contains is not specified). -/
@[expose] def DecoderOf (V : QuantumCircuit G) {A : Type}
    (ν : A → (Fin V.inputQubits → Bool) → PMF (Fin V.outputQubits → Bool))
    (copy : A → V.Advice → Prop) (k l t j : ℕ) (d : ProgramTable.Table × ℕ) (S : Template G) (D : QuantumCircuit G) :
    Prop :=
  ∃ (ea : D.inputQubits = k * l) (eo : k * (64 * t + 1) = D.outputQubits) (coin : Fin (64 * t) → Fin D.otherQubits)
    (reg : Fin S.registerCount → Fin V.otherQubits → Fin D.otherQubits), D.WellFormed ∧ D.Unitary ∧
      S.WellFormed V.inputQubits V.outputQubits ∧ (Sum.elim coin reg.uncurry).Injective ∧
    (∃ Z inv place, (∀ r p, place r (V.inputQubits + V.outputQubits + p.1) = D.inputQubits + D.outputQubits + reg r p) ∧
      P03.CopiedAt S V D Z inv place) ∧
    (∃ ρ, ∃ work : _ → _ → Fin ρ → Bool, let 𝓤 := chain V.socket j (k * (64 * t + 1)) work
      CarriesWith S V 𝓤 (Fin.append (·.1) (D.inputQubits + D.outputQubits + coin ·)) D.inputQubits (𝓤.zero.1,
        𝓤.zero.2.1, ·) ∧
      ∀ σ P, ProgramTable.DescribesAt d.1 nameNo P d.2 → ∀ (x : Coset k l) μ, Consults P (ν σ) t j x μ → ∀ r,
        let value n u := Chain.first n (work (Fin.append (vecBits l x) r) u)
        AsksAs P V.outputQubits t j x (.ofFn r) (value V.inputQubits) fun u => coefOf k (64 * t + 1) (value _ u)) ∧
    ∀ σ, ∃ φ, copy σ φ ∧ ∃ 𝔞 : D.Advice, 𝔞.1 = adviceVec φ.1 coin reg ∧
      ∀ P, ProgramTable.DescribesAt d.1 nameNo P d.2 → ∀ (x : Coset k l) μ, Consults P (ν σ) t j x μ →
        (D.lawFrom 𝔞 fun i => vecBits l x (i.cast ea)).map (fun y => coefOf k _ fun i => y (i.cast eo)) = μ

end

/-- All gates are those of `𝒢`. From `k`, `l`, `t`, `j`, the description `d` and `V` the program `M` computes the
circuit of the decoder in polynomial time; `M'` computes its template without `V`, and the number of gates outside the
copies is polynomial in these numbers, the length of `d` and the numbers of input and output bits of `V`. -/
@[expose] def DecoderBy (𝒢 : GateSet) (M M' : Prog Empty Empty) (C e : ℕ)
    (good : QuantumCircuit 𝒢.Gate → (k l t j : ℕ) → ProgramTable.Table × ℕ → Template 𝒢.Gate → QuantumCircuit 𝒢.Gate →
      Prop) : Prop :=
  ∃ (D : (Fin 4 → ℕ) × (ProgramTable.Table × ℕ) × QuantumCircuit 𝒢.Gate → QuantumCircuit 𝒢.Gate)
    (S : (Fin 6 → ℕ) × ProgramTable.Table × ℕ → Template 𝒢.Gate),
    FPBy M C (fun i : (Fin 4 → ℕ) × (ProgramTable.Table × ℕ) × QuantumCircuit 𝒢.Gate => (fun k => unary (i.1 k), i.2))
      D ∧ FPBy M' C (fun i : (Fin 6 → ℕ) × ProgramTable.Table × ℕ => (fun k => unary (i.1 k), i.2)) S ∧
    ∀ k l t j d (V : QuantumCircuit 𝒢.Gate), V.WellFormed → let S := S (![k, l, t, j, V.inputQubits, V.outputQubits], d)
      Chained S j ∧ (1 ≤ k → 1 ≤ l → S.size ≤ (t + j + k * l + bitSize d + V.inputQubits + V.outputQubits + 2) ^ e) ∧
        good V k l t j d S (D (![k, l, t, j], d, V))

/-- P02 Lemma 19.4; P03 Lemma 2.4; for advice that is a unit vector; nothing is assumed. -/
@[expose] def AlgDecoder (𝒢 : GateSet) (M M' : Prog Empty Empty) (C e : ℕ) : Prop :=
  DecoderBy 𝒢 M M' C e fun V => DecoderOf V V.lawFrom Eq

/-- The circuit with `n` more qubits, on which no gate acts. -/
@[expose, reducible] def withIdle (V : QuantumCircuit G) (n : ℕ) : QuantumCircuit G :=
  let e := Fin.castLE (Nat.add_le_add_left (V.otherQubits.le_add_right n) (V.inputQubits + V.outputQubits))
  ⟨V.inputQubits, V.outputQubits, V.otherQubits + n,
    V.steps.map (Sum.map (fun g => ⟨g.gate, e ∘ g.qubit, (Fin.castLE_injective _).comp g.distinct⟩) e)⟩

/-- `φ` is a purification of `σ` on added qubits. -/
@[expose] def Purifying (V : QuantumCircuit G) (σ : V.State) (φ : (withIdle V V.otherQubits).Advice) : Prop :=
  ∀ h h', ∑ u : BitVec V.otherQubits, φ.1 (.ofFnLE (Fin.append (h[·]) (u[·]))) *
    star (φ.1 (.ofFnLE (Fin.append (h'[·]) (u[·])))) = σ.1 h h'

/-- P02 Lemma 19.4; P03 Lemma 2.4; for advice that is a mixed state; nothing is assumed. The vector `𝔞` contains copies
of a purification, and no gate acts on the added qubits. -/
@[expose] def MixedDecoder (𝒢 : GateSet) (M M' : Prog Empty Empty) (C e : ℕ) : Prop :=
  DecoderBy 𝒢 M M' C e fun V => DecoderOf (withIdle V V.otherQubits) V.lawWithState (Purifying V)

/-- P02 Lemma 19.4; P03 Lemma 2.4; nothing is assumed. A mixed advice has a purification on added qubits, with which
the runs have the same law. -/
@[expose] def Purifies (𝒢 : GateSet) : Prop :=
  ∀ (V : QuantumCircuit 𝒢.Gate) (σ : V.State), V.WellFormed →
    (withIdle V V.otherQubits).WellFormed ∧
      ∃ φ, Purifying V σ φ ∧ (withIdle V V.otherQubits).lawFrom φ = V.lawWithState σ

end QL.P02
