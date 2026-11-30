/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Inputs

/-! TRUSTED. Part 1 of paper 1: the main results on integral lattices. Nothing is assumed. `ModuleLattices.QuickMethods`
states the time of the methods `Means` and `Elimination`. -/

public section

namespace QL.Program

open Crypto

/-- Convention A.9, Independence. After a past `h` the program is executed anew on `x h`, which consists of `x₀` and of
data that are not counted, within `N` steps and qubits as in `ReturnsAfter`; `law h` is the law of its output.
Conditionally on every event `B` of the past, the result is within `ε` of `D`. -/
@[expose] def NearAfter (P : Prog Empty Empty) {H α₀ α β Y : Type} [Enc α₀] [Enc α] [Enc β] (past : PMF H) (x₀ : α₀)
    (x : H → α) (N : ℕ → ℝ) (f : β → Y) (D : Set Y → ℝ) (ε : ℝ) : Prop :=
  ∀ κ₀, bitSize x₀ < 64 * κ₀ → ∀ κ : H → ℕ, (∀ h, κ h ≤ κ₀ + bitSize (x h) / 64) →
    ∀ input : H → _, (∀ h, Gives (κ h) (input h) (x h)) → ∃ law : H → PMF (Option β),
      (∀ h, ReturnsWithin (written (κ h) (input h) β) P (N (64 * κ₀)) (N (64 * κ₀)) (· = law h)) ∧
      ∀ B S, |(past.bind fun h => (law h).map (h, ·)).prob {z | z.1 ∈ B ∧ ∃ y ∈ z.2, f y ∈ S} - D S * past.prob B| ≤
        ε * past.prob B

end QL.Program

namespace QL.IntLat

open Crypto Matrix Real Program

/-! ## The main results

Theorems 1.1, 1.4, Corollary 1.5 and Propositions 7.3 to 7.5 (Theorem 5.2, Corollary 5.3 and Proposition 6.3 are stated
for circuits: `UnitsCircuit`, `AmplifyCircuit`, `DecoderCircuit`), of a program `P` with the constants `C` and `e`; in
1.1, 1.4 and 1.5 the bound `N m β` for steps and qubits is to be `T(m, β) = TT C_T m β`, where the input is written in
`β` bits. The program executes the printed algorithm. `CircuitQubits` is the number of qubits of Definition A.8; where
the steps are bounded in every execution, they bound this number (`Within.circuitQubits`). -/

open Sieve (parN unitsSig frame summandsQuery)

variable [Means] [Elimination] (P : Prog Empty Empty) (N : ℕ → ℕ → ℝ) (C e : ℕ)

/-- Given `x` in `β` bits, the program executes `t` within `N β` steps and qubits, a call being a run of the circuit of
Proposition 7.3. The plans depend on `β` and the rank `m`. -/
abbrev DrawsGiven (books : Books) (m : ℕ) {α γ : Type} [Enc α] [Enc γ] (x : α) (t : Alg Sampler.drawSig γ)
    (N : ℕ → ℝ) :=
  RunsGiven P books (enc m) x Sampler.Draw.runs 0 t N N

/-- Theorem 1.1. The Gram matrices of the bases of lattices isometric to `ℤ^m` are the `Bᵀ B` with `B ∈ GL_m(ℤ)`. -/
@[expose] def ThmRotations : Prop := ∃ books, ∀ m ≥ 1, ∀ G : Matrix (Fin m) (Fin m) ℤ,
  (∃ B : Matrix (Fin m) (Fin m) ℤ, IsUnit B ∧ G = Bᵀ * B) →
    VegasRuns P books (enc m) G (S := Sampler.drawSig ⊞ unitsSig) (Sum.rec Sampler.Draw.runs amplifying) (Sum.elim 0 1)
      (frame G) (N m) fun U => IsUnit U ∧ Uᵀ * G * U = 1

/-- Theorem 1.4 (a). -/
@[expose] def ThmShortDual : Prop := ∃ books, ∀ m ≥ 1, ∀ G : Matrix (Fin m) (Fin m) ℤ, Matrix.PosDef G →
  VegasRuns P books (enc m) G Sampler.Draw.runs 0 (Sampler.prepare G) (N m) (IsShortDual G · ((12 * m) ^ 2))

/-- Theorem 1.4 (b). -/
@[expose] def ThmDecoder : Prop := ∃ plans, ∀ m ≥ 1, ∀ (G X : Matrix (Fin m) (Fin m) ℤ) ε t, IsInput G X ε →
  CircuitGiven P plans (G, X, ε, t) (decoding G X t ε pointOf) (N m) (N m) fun μ =>
    Succeeds (∀ v ∈ ·, IsNear G t v) 1 μ ∧
      ∀ v, IsNear G t v → (∀ v', IsNear G t v' → v' = v) ∧ Succeeds (· = some v) (1 - ε) μ

/-- Theorem 1.4 (c). -/
@[expose] def ThmSampler : Prop := ∃ books, ∀ m ≥ 1, ∀ (G X : Matrix (Fin m) (Fin m) ℤ) ε Sg c,
  IsInput G X ε → IsWide G Sg ε → let x := (G, X, ε, Sg, c)
    DrawsGiven P books m x (Sampler.gauss G X Sg c ε) (N m) (Samples x e id (gaussProb G Sg c) ε)

/-- Theorem 1.4 (d). -/
@[expose] def ThmSummands : Prop := ∃ plans, ∀ m ≥ 1, ∀ (G X : Matrix (Fin m) (Fin m) ℤ) ε, IsInput G X ε →
  CircuitGiven P plans (G, X, ε) (amplifying (summandsQuery G X ε)) (N m) (N m)
    (OneSided (IsSummandList G) (IsFullList G) ε)

/-- Corollary 1.5 (a): a full-rank set as in Theorem 1.4 (a) has `poly(β)` bits. -/
@[expose] def ShortData : Prop :=
  ∀ m (G χ : Matrix (Fin m) (Fin m) ℤ), Matrix.PosDef G → IsShortDual G χ ((12 * m) ^ 2) →
  leafCount χ ≤ (leafCount G + 2) ^ e

/-- Corollary 1.5. `𝒜₀` computes the data `χ`, a full-rank set as in Theorem 1.4 (a); given any such `χ`, `𝒜₁` samples.
Every execution of a program starts on fresh qubits, so the bound holds conditionally on `χ` and on all previous
executions (`CorSampler.conditionally`). In (b) the data `χ` are not counted in `β`. -/
@[expose] def CorSampler (A₀ A₁ : Prog Empty Empty) (N : ℕ → ℕ → ℝ) (e₀ e : ℕ) : Prop :=
  ThmShortDual A₀ N ∧ ShortData e₀ ∧ ThmSampler A₁ N e ∧
    ∀ m ≥ 1, ∀ (G χ : Matrix (Fin m) (Fin m) ℤ) ε Sg c, IsInput G χ ε → IsWide G Sg ε → let x := (G, χ, ε, Sg, c)
      ReturnsAfter A₁ (G, ε, Sg, c) x (N m) (N m) (Samples x e id (gaussProb G Sg c) ε)

/-- Proposition 7.3, the measurement (the unitary circuit and the state: `SamplesCircuit`). `q.H` is the Gram matrix of
`⟨·,·⟩` and `c_i = ⟨c, e_i⟩`. -/
@[expose] def PropSamples : Prop := ∃ books, ∀ q : Sampler.Draw, 1 ≤ q.m → IsDraw q →
  DrawsGiven P books q.m q (.ask (S := Sampler.drawSig) q) (parN (q.m + 1) (145 * q.m ^ 2) * · ^ C)
    (Samples q C id (drawProb q) q.ε)

/-- Proposition 7.4. -/
@[expose] def PropShape : Prop := ∃ books, ∀ m ≥ 1, ∀ (G X : Matrix (Fin m) (Fin m) ℤ) ε, IsInput G X ε →
  DrawsGiven P books m (G, X, ε) (Sampler.shape G X ε) (parN (m + 1) (145 * m ^ 2) * · ^ C)
    (OneSided (∀ Y ∈ ·, IsShortDual G Y ((6 * m) ^ 2)) (· ≠ none) ε)

/-- Proposition 7.5. -/
@[expose] def PropDual : Prop := ShortData C ∧ ∃ books,
  ∀ m ≥ 1, ∀ (G : Matrix (Fin m) (Fin m) ℤ) ε, Matrix.PosDef G → 0 < ε → ε ≤ 1 / 2 →
    DrawsGiven P books m (G, ε) (Sampler.dual G ε) (parN (m + 1) (145 * m ^ 2) * · ^ C)
      (OneSided (∀ Y ∈ ·, IsShortDual G Y ((12 * m) ^ 2)) (· ≠ none) ε)

end QL.IntLat
