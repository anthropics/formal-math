/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartOne
public import QLStatement.P01.Circuits.Lists
public import QLStatement.P01.PartFive
public import QLStatement.P01.Text.Ideals.Ideals

/-! TRUSTED. Paper 1: the uniform circuits of Proposition 38.1; Proposition 38.2. Nothing is assumed. -/

public section

namespace QL.Iso

open Crypto IntLat
open Matrix

section

open Ball Sharp
open Decoder (errors)

/-- The inputs: a Gram matrix of rank at most `k - 1` modulo `2`, a full-rank set of Gram-Schmidt norm at most `R₁` and
a target. -/
structure SharpData (m β k : ℕ) (Rsq : ℚ) : Type where
  G : Matrix (Fin m) (Fin m) ℤ
  W : Matrix (Fin m) (Fin m) ℤ
  t : Fin m → ℚ
  bits : leafCount (G, W, t) ≤ β
  form : Matrix.PosDef G
  frame : Pair.IsFrame (ratM G) (Pair.dualLat G) (Pair.dualRows G W) Rsq
  rank : rankTwo G ≤ k - 1

instance {m β k : ℕ} {Rsq : ℚ} : Enc (SharpData m β k Rsq) := ⟨fun x => enc (x.G, x.W, x.t)⟩

/-- `q 𝖲_k'(m + 1, R)` -/
@[expose] noncomputable def listSize (m k : ℕ) (τ Rsq : ℚ) : ℝ :=
  listDen m τ Rsq * Four.szK (kNext k m) (m + 1) (radius τ Rsq ^ 2)

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ)

/-- Theorem 38.3 (b): the circuit `𝒞₀` on the input `x`; the points `t - z` for the `z` in its output. As in
`Five.circuits`, the gate of order `16` is the phase shift of the paragraph after Theorem 37.13. -/
@[expose] noncomputable def SharpData.closePoints {m β k : ℕ} {Rsq : ℚ} (x : SharpData m β k Rsq) (ε τ : ℚ) :
    InputTrial (List (Fin m → ℤ)) :=
  letI := Four.Sixteenth.compiled
  .of (UnaryNumber.mk m, UnaryNumber.mk β, UnaryNumber.mk k, ε, τ, Rsq)
    (fun y => (ballDecoder β k ε τ Rsq y.G y.W y.t).compute (toPoints y.t)) x

/-- Proposition 38.1 (a); `k` is given in unary. The output register is as in Proposition 27.1. -/
@[expose] def SharpListCircuit : Prop :=
  letI := Four.Sixteenth.printed
  ∀ (m β k : ℕ) (ε τ Rsq : ℚ), 1 ≤ m → m ≤ β → 1 ≤ k → k ≤ m + 1 → SmallEps ε → SmallEps τ → 0 < Rsq →
    leafCount ε ≤ β → leafCount τ ≤ β → leafCount Rsq ≤ β →
    let R (x : SharpData m β k Rsq) := listDecoder β k ε τ Rsq x.G x.W x.t
    let n := listDen m τ Rsq * listWidth m ε τ Rsq
    ∃ κ, UniformIn 𝒢 P C m β (UnaryNumber.mk k, ε, τ, Rsq) (listSize m k τ Rsq * (β + 2) ^ C)
      (listDen m τ Rsq * (β + 2) ^ C)
        R (fun l => Common.inCells κ (slots n l)) {n * κ} ∧
      ∀ x, ListsSet n κ (R x) (errors x.G (1 - τ) x.t) ε ∧
        (errors x.G (1 - τ) x.t).encard ≤ ((m + 1) * listDen m τ Rsq : ℕ)

/-- Proposition 38.1 (b). -/
@[expose] def SharpBallCircuit : Prop :=
  letI := Four.Sixteenth.printed
  ∀ (m β k : ℕ) (ε Rsq : ℚ), 1 ≤ m → m ≤ β → 1 ≤ k → k ≤ m + 1 → SmallEps ε → 0 < Rsq →
    leafCount ε ≤ β → leafCount Rsq ≤ β →
    let R (x : SharpData m β k Rsq) := oneDecoder β k ε Rsq x.G x.W x.t
    let n := (2 * m + 1) * oneWidth m ε Rsq
    ∃ κ, UniformIn 𝒢 P C m β (UnaryNumber.mk k, ε,
      Rsq) ((2 * m + 1 : ℕ) * listSize m k (1 / (10 * m)) Rsq * (β + 2) ^ C)
        (listDen m (1 / (10 * m)) Rsq * (β + 2) ^ C) R (fun l => Common.inCells κ (slots n l)) {n * κ} ∧
      ∀ x, ListsSet n κ (R x) (errors x.G 1 x.t) ε

/-- Proposition 38.2 (a): the unitary circuit and the state; `k` is given in unary. -/
@[expose] def SharpSamplesCircuit (P' : Prog Empty Empty) : Prop :=
  letI := Four.Sixteenth.printed
  ∃ F, ∀ (q : Sampler.Draw) (β k : ℕ), 1 ≤ q.m → IsDraw q → leafCount q ≤ β → 1 ≤ k → k ≤ q.m + 1 →
    rankTwo q.G ≤ k - 1 → WritesSampler 𝒢 P C P' F (fun x => IsDraw x ∧ rankTwo x.G ≤ k - 1) (drawDecoding k) q β
      (UnaryNumber.mk k) (T C k q.m (β + 2))

end

/-! ## Proposition 38.2 on the machine -/

open Real Five Program

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] (P : Prog Empty Empty) (C : ℕ)

/-- Proposition 38.2 (a): the measurement (the unitary circuit and the state: `SharpSamplesCircuit`); the input is that
of Proposition 7.3. -/
@[expose] def SharpSamples : Prop := ∃ books : Books,
  ∀ (q : Sampler.Draw) k, 1 ≤ q.m → 1 ≤ k → k ≤ q.m + 1 → IsDraw q → rankTwo q.G ≤ k - 1 →
    RunsGiven P books (enc (q.m, rankTwo q.G)) q circuits kind (calls.draw q) (T C k q.m) (T C k q.m)
      (Samples q C id (drawProb q) q.ε)

/-- Proposition 38.2 (b). -/
@[expose] def SharpDual : Prop := ShortData C ∧ ∃ books : Books,
  ∀ m ≥ 1, ∀ (G : Matrix (Fin m) (Fin m) ℤ) ε, Matrix.PosDef G → SmallEps ε →
    RunsGiven P books (enc m) (G, ε) circuits kind (calls.dual ⟨m, G, ε⟩) (T C 1 m) (T C 1 m)
      (OneSided (∀ Y ∈ ·, IsShortDual G Y ((12 * m) ^ 2)) (· ≠ none) ε)

/-- The hypotheses of Proposition 30.1; `A = H⁻¹ G` for the Gram matrix `H` of `⟨·,·⟩`. -/
structure IsShape (q : NumberFields.ShapeQuery) : Prop where
  form : Matrix.PosDef q.G
  short : IsShortDual q.G q.X ((12 * q.m) ^ 2)
  posDef : q.H.PosDef
  eps : SmallEps q.ε
  width : let A : Matrix _ _ ℝ := (q.H⁻¹ * q.G.map (↑) : Matrix _ _ ℚ).map (↑)
    √A.trace + √(17 * sSup (spectrum ℝ A)) ≤ √(π / 2) * √q.sSq

/-- The rows of `Y` are a full-rank set in `Λ*` of norm at most `s √(2m)`; `y ∈ Λ*` is given by the `⟨y, e_i⟩`. -/
@[expose] def _root_.QL.NumberFields.ShapeQuery.Short (q : NumberFields.ShapeQuery) (Y : Matrix (Fin q.m) (Fin q.m) ℤ) :
    Prop :=
  det Y ≠ 0 ∧ ∀ i, ratV (Y i) ⬝ᵥ q.H⁻¹ *ᵥ ratV (Y i) ≤ 2 * q.m * q.sSq

/-- Proposition 38.2 (c). -/
@[expose] def SharpShape : Prop :=
  ∃ books : Books, ∀ q : NumberFields.ShapeQuery, 1 ≤ q.m → IsShape q → rankTwo q.G = 0 →
  RunsGiven P books (enc q.m) q circuits kind (Alg.answeredBy (S₂ := NumberFields.shapeSig) NumberFields.ShapeQuery.alg
    calls.draw q)
    (T C 1 q.m) (T C 1 q.m) (OneSided (∀ Y ∈ ·, q.Short Y) (· ≠ none) q.ε)

end QL.Iso
