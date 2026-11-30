/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Given
public import QLStatement.P01.Data.Verified
public import QLStatement.Base.Lattice.Basic
public import PaperDefs.P01.Notions

/-! TRUSTED. Part 2 of paper 1, on module lattices: the outputs of Theorem A (stated in `Classical`), and the quantum
algorithms of Corollary 9.9, of Theorem B and of their corollaries. A program is told the number `κ` of words of its
input. The statements do not name (Sampler): see `Ends`. -/

public section

/-- The number `κ_r` of Corollary 13.2. -/
@[expose] def QL.kappa (r : ℕ) : ℚ := 1 + 1 / (30 * r)

namespace QL.ModuleLattices

open Crypto Real Module Submodule

/-! ## The outputs in Theorem A, Corollary 9.9, Theorem B (a)

A sublattice is written as a list of generators, in coordinates. Any list is read, so that the verifier is bound on all
inputs; that the programs write bases in Hermite normal form is said by their texts (`basisRows`). -/

/-- The chain `Y` is the canonical filtration of `Λ`. -/
@[expose] def ModuleLattice.HasFiltration (Λ : ModuleLattice) (Y : List (List (Fin Λ.r → ℤ))) : Prop :=
  IsCanonicalList (spannedLattice Λ.b) (Y.map (sublattice Λ.b))

/-- The same, by HNF bases. -/
@[expose] def ModuleLattice.HasWrittenFiltration (Λ : ModuleLattice) (Y : List (List (Fin Λ.r → ℤ))) : Prop :=
  (∀ W ∈ Y, IsHNF (.of W.get)) ∧ Λ.HasFiltration Y

/-- `w` has at most `(2kn)^(C k²) β^C` bits, and `V` accepts `(Λ, Y, w)`. -/
@[expose]
def ModuleLattice.IsCertificate (Λ : ModuleLattice) (V : Prog Empty Empty) (C : ℕ) (Y : List (List (Fin Λ.r → ℤ)))
    (w : List Bool) : Prop :=
  w.length ≤ (2 * Λ.k * Λ.n) ^ (C * Λ.k ^ 2) * (bitsOf Λ.data).length ^ C ∧ Maps V C (Λ.data, Y, w) true

variable (P V : Prog Empty Empty) (C : ℕ)

/-- Corollary 9.9: the quantum algorithm `P`, told the length of its input, computes the canonical filtration and a
certificate; `V` is to be a `Verifier`. -/
@[expose] def Filtration : Prop := ∀ (Λ : ModuleLattice) κ, 1 ≤ κ →
  SolvesWithin P κ Λ.data (steps C Λ.n Λ.k κ) fun o : List (List (Fin Λ.r → ℤ)) × List Bool =>
    Λ.HasWrittenFiltration o.1 ∧ Λ.IsCertificate V C o.1 o.2

/-- Theorem B (a): list decoding up to the distance `nd_min(Λ)/γ`; the output is `(ϱ², list)`, and `V` verifies it (the
text after the proof, at the end of Section 11). -/
structure Decoding : Prop where
  decodes : ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (γ : ℚ) (κ : ℕ), 1 < γ → 1 ≤ κ →
    SolvesVerifiably P V C κ (Λ.data, t, γ) (steps C Λ.n (decodingRank Λ.k γ) κ)
      (certBits C Λ.n (decodingRank Λ.k γ) κ) (2 ^ (leastListIndex γ + 1) ^ 2) fun y : ℚ × List (Fin Λ.r → ℤ) =>
        minNormalizedDet (spannedLattice Λ.b) / γ ≤ √y.1 ∧ y.2.Nodup ∧
        (∀ x, x ∈ y.2 ↔ ‖rationalPoint Λ.b t - latticePoint Λ.b x‖ ≤ √y.1) ∧
        y.2.length ≤ (1 + 2 / decodingRatio (leastListIndex γ)) ^ (leastListIndex γ - 1) ∧ (2 < γ → y.2.length ≤ 1)
  least : ∀ γ : ℝ, 1 < γ → 1 ≤ leastListIndex γ ∧ decodingRatio (leastListIndex γ) < γ ∧
    (γ ≤ 2 → leastListIndex γ < 1 + 3 / (2 * (γ - 1)) * log (exp 1 / (γ - 1)))

/-! ## Theorem B (b), (c), (d) and Corollary 13.2 -/

/-- `Φ_r` (Definition 11.7) -/
@[expose] noncomputable def Phi (r : ℕ) : ℝ := (√r + 7) ^ 2 / (2 * π)

/-- `ς_ε(r)` (Definition 11.7) -/
@[expose] noncomputable def minWidth (ε : ℝ) (r : ℕ) : ℝ := (√r + √(14 * log (2 / ε))) / √(2 * π)

/-- The probability of the set `A` of coordinate vectors under `D_{Λ,ς,c}`. -/
@[expose]
noncomputable def ModuleLattice.gauss (Λ : ModuleLattice) (s : ℝ) (c : Fin Λ.r → ℚ) (A : Set (Fin Λ.r → ℤ)) : ℝ :=
  gaussianShare (fun x => ‖latticePoint Λ.b x - rationalPoint Λ.b c‖ ^ 2 / s ^ 2) A

/-- Told `ps` and given `x` in `κ` words, `P` halts within `N` steps, with at most `N` qubits, and returns a sample
whose distribution is within `ε` of `μ` in statistical distance. -/
@[expose] def SamplesWithin {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (ps : List ℕ) (κ : ℕ) (x : α) (N : ℝ)
    (μ : Set β → ℝ) (ε : ℝ) : Prop :=
  ∀ input, Gives κ input x → QubitsOn P ps input N ∧ ∃ T m : ℕ, T ≤ N ∧ m ≤ N ∧ HaltsOn P ps input T ∧
    outputWeight P ps T input (fun r : BitVec m => ∃ y : β, Says r y) = 1 ∧
      ∀ A, |outputWeight P ps T input (fun r : BitVec m => ∃ y ∈ A, Says r y) - μ A| ≤ ε

/-- `y` is a list of `r` linearly independent vectors. -/
@[expose] def ModuleLattice.IsFull (Λ : ModuleLattice) (y : List (Fin Λ.r → ℤ)) : Prop :=
  y.length = Λ.r ∧ LinearIndependent ℝ fun j : Fin y.length => latticePoint Λ.b y[j]

/-- Theorem B (b): approximate SIVP and successive minima problem. -/
@[expose] def SIVP : Prop := ∀ (Λ : ModuleLattice) κ, 1 ≤ κ →
  SolvesWithin P κ Λ.data (steps C Λ.n (Λ.k + 1) κ) fun y : List (Fin Λ.r → ℤ) =>
    Λ.IsFull y ∧ ∀ j : Fin y.length, ‖latticePoint Λ.b y[j]‖ ≤
      Phi Λ.r * successiveNormalizedDet (spannedLattice Λ.b) (j + 1) ∧
      Phi Λ.r * successiveNormalizedDet (spannedLattice Λ.b) (j + 1) ≤
        Phi Λ.r * successiveMinimum (spannedLattice Λ.b) (j + 1)

/-- Theorem B (c): approximate CVP; the output is `(y, 𝖫²)`. -/
@[expose] def CVP : Prop := ∀ (Λ : ModuleLattice) (τ : Fin Λ.r → ℚ) κ, 1 ≤ κ →
  SolvesWithin P κ (Λ.data, τ) (steps C Λ.n (Λ.k + 1) κ) fun o : (Fin Λ.r → ℤ) × ℚ =>
    let t := rationalPoint Λ.b τ
    let y := latticePoint Λ.b o.1
    let d := Metric.infDist t (spannedLattice Λ.b)
    ∃ L : ℝ, 0 ≤ L ∧ L ^ 2 = o.2 ∧ L ≤ d ∧ d ≤ ‖t - y‖ ∧ ‖t - y‖ ≤ √(1 + 4 * Phi Λ.r ^ 2) * L ∧
      ‖t - y‖ ≤ √(1 / 4 + Phi Λ.r ^ 2) * successiveNormalizedDet (spannedLattice Λ.b) Λ.r ∧
      (d ≤ 0.49 * successiveNormalizedDet (spannedLattice Λ.b) 1 → ∀ x ∈ spannedLattice Λ.b, x ≠ y → ‖t - y‖ < ‖t - x‖)

/-- Theorem B (d): discrete Gaussian sampling; the input is `(Λ, c, ε, ς²)`. -/
@[expose]
def DGS : Prop := ∀ (Λ : ModuleLattice) (c : Fin Λ.r → ℚ) (ε sq : ℚ) (s : ℝ) κ, 0 < ε → ε ≤ 1 / 2 → s ^ 2 = sq →
  minWidth ε Λ.r * determinantSmoothing (spannedLattice Λ.b) ≤ s → 1 ≤ κ →
    SamplesWithin P [κ] κ (Λ.data, c, ε, sq) (steps C Λ.n (Λ.k + 1) κ) (Λ.gauss s c) ε

/-- Corollary 13.2 (a): short vectors; `λ = l` is given by `a`, in unary, and `L = λ^(2a)`. -/
@[expose] def ShortVectors : Prop := ∀ (Λ : ModuleLattice) (a : ℕ) (L : ℚ) (l : ℝ) κ, 1 ≤ a → l ^ (2 * a) = L →
  determinantSmoothing (spannedLattice Λ.b) ≤ l → 1 ≤ κ →
    SolvesWithin P κ (Λ.data, List.replicate a false, L) (steps C Λ.n (Λ.k + 1) κ)
      fun y : List (Fin Λ.r → ℤ) => Λ.IsFull y ∧ ∀ v ∈ y, ‖latticePoint Λ.b v‖ ≤ Phi Λ.r * l / kappa Λ.r

/-- Corollary 13.2 (b): a close vector. -/
@[expose]
def CloseVector : Prop := ∀ (Λ : ModuleLattice) (a : ℕ) (L : ℚ) (l : ℝ) (t : Fin Λ.r → ℚ) κ, 1 ≤ a → l ^ (2 * a) = L →
  determinantSmoothing (spannedLattice Λ.b) ≤ l → 1 ≤ κ →
    SolvesWithin P κ (Λ.data, List.replicate a false, L, t) (steps C Λ.n (Λ.k + 1) κ)
      fun y : Fin Λ.r → ℤ => ‖rationalPoint Λ.b t - latticePoint Λ.b y‖ ≤ Phi Λ.r * l / kappa Λ.r

end QL.ModuleLattices
