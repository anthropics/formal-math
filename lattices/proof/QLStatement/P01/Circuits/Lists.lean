/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Applied
public import QLStatement.P01.Circuits.PartOne
public import QLStatement.P01.Text.One.Lists
public import QLStatement.P01.Circuits.Space

/-! TRUSTED. Paper 1: lists in output registers (Convention A.9); the uniform circuits of Proposition 27.1 and
Corollary 27.2, over a set `𝒢` of gates as in Definition A.8. Nothing is assumed. -/

public section

namespace QL.IntLat

open Crypto Matrix Sieve Ball Decoder

/-- Convention A.9: the list as it stands in a register for `n` entries. The empty entries, which are zero, come first;
a member is written as a one and its string. -/
@[expose] def slots {α : Type} [Enc α] (n : ℕ) (l : List α) : List (List Bool) :=
  List.replicate (n - l.length) [] ++ l.map (true :: bitsOf ·)

/-- The list has at most `n` members, whose strings have less than `κ` bits. -/
@[expose]
def FitsIn {α : Type} [Enc α] (n κ : ℕ) (l : List α) : Prop := l.length ≤ n ∧ ∀ a ∈ l, (bitsOf a).length < κ

/-- As `UniformIn`, for a circuit that returns a list: its output register has `n` entries of one length. -/
@[expose] def UniformList {α X Y : Type} [Enc α] [Enc X] [Enc Y] (𝒢 : GateSet) (P : Prog Empty Empty)
    (C r β : ℕ) (p : α) (T s : ℝ) (n : ℕ) (R : X → Trial (List Y))
    (among : Set (Common.QuantumCircuit 𝒢.Gate) := .univ) : Prop :=
  ∃ κ > 0, (∀ x K, (R x).HasLaw K → ∀ l ∈ K.support, FitsIn n κ l) ∧
    UniformIn 𝒢 P C r β p T s R (fun l => Common.inCells κ (slots n l)) {n * κ} among

/-- The list fits into `n` entries of `κ` bits, which are filled up with zeros, and the entries are in the lexicographic
order of these strings. -/
structure SortedIn {α : Type} [Enc α] (n κ : ℕ) (l : List α) : Prop where
  count : (slots n l).length = n
  width : ∀ e ∈ slots n l, e.length ≤ κ
  sorted : (slots n l).Pairwise fun e e' => e.takeD κ false ≤ e'.takeD κ false

/-- Every output is a subset of `E`, as a sorted list without repetitions in `n` entries of `κ` bits; with probability
at least `1 - ε` it is `E`. -/
@[expose] def ListsSet {m : ℕ} (n κ : ℕ) (R : Trial (List (Fin m → ℚ))) (E : Set (Fin m → ℚ)) (ε : ℝ) : Prop :=
  ∃ μ, R.HasLaw μ ∧ (∀ l ∈ μ.support, SortedIn n κ l ∧ l.Nodup ∧ ∀ z ∈ l, z ∈ E) ∧
    1 - ε ≤ μ.prob {l | ∀ z, z ∈ l ↔ z ∈ E}

variable [Means] [Elimination] (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ)

/-- Proposition 27.1. The output register has an entry for each of the `n` places that are sorted; `P` computes its
length `n κ`. -/
@[expose] def ListCircuit : Prop :=
  ∀ (m β : ℕ) (ε τ Rsq : ℚ), 1 ≤ m → m ≤ β → 0 < ε → ε ≤ 1 / 2 → 0 < τ → τ ≤ 1 / 2 → 0 < Rsq →
    leafCount ε ≤ β → leafCount τ ≤ β → leafCount Rsq ≤ β →
    let R (x : DecoderData m β Rsq) := listDecoderTrial x.G x.W x.t β ε τ Rsq
    let n := listDen m τ Rsq * listWidth m ε τ Rsq
    ∃ κ, Uniform 𝒢 P C m β (ε, τ, Rsq) (listDen m τ Rsq * parN (m + 1) (listBound τ Rsq) * (β + 2) ^ C)
        R (fun l => Common.inCells κ (slots n l)) {n * κ} ∧
      ∀ x, ListsSet n κ (R x) (errors x.G (1 - τ) x.t) ε ∧
        (errors x.G (1 - τ) x.t).encard ≤ ((m + 1) * listDen m τ Rsq : ℕ)

/-- Corollary 27.2, with an output register as in Proposition 27.1. -/
@[expose] def BallCircuit : Prop :=
  ∀ (m β : ℕ) (ε Rsq : ℚ), 1 ≤ m → m ≤ β → 0 < ε → ε ≤ 1 / 2 → 0 < Rsq → leafCount ε ≤ β → leafCount Rsq ≤ β →
    let τ : ℚ := 1 / (10 * m)
    let R (x : DecoderData m β Rsq) := oneDecoderTrial x.G x.W x.t β ε Rsq
    let n := (2 * m + 1) * oneWidth m ε Rsq
    ∃ κ, Uniform 𝒢 P C m β (ε, Rsq) ((2 * m + 1) * listDen m τ Rsq * parN (m + 1) (listBound τ Rsq) * (β + 2) ^ C)
        R (fun l => Common.inCells κ (slots n l)) {n * κ} ∧
      ∀ x, ListsSet n κ (R x) (errors x.G 1 x.t) ε

end QL.IntLat
