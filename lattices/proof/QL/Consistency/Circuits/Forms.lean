/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Applied
public import QLStatement.Base.Tie.Circuit.Formats
public import QLStatement.Base.Tie.Party.Marks
public import QLStatement.Base.Tie.Given.Listed
public import QLStatement.Base.Tie.Given.Scripts
import QL.Given.Interp.Coin
import QL.Quantum.Built.Applied

/-! # Small forms of the tie for circuits: what they imply and what they refuse -/

public section

namespace QL.Consistency

open Crypto Matrix Common

/-! ## Distances -/

/-- CONSISTENCY of `StateNear`. Each amplitude is near. -/
theorem norm_sub_le_of_stateNear {T Z : Type} {val : T → Z} {ψ φ δ} (h : StateNear val ψ φ δ) (t : T) :
    ‖ψ t - φ (val t)‖ ≤ δ := by
  simpa [h.1.extend_apply] using h.2 {val t}

/-- What no basis state stands for has a small amplitude. -/
theorem norm_le_of_stateNear {T Z : Type} {val : T → Z} {ψ φ δ} (h : StateNear val ψ φ δ) {z} (off : ¬∃ t, val t = z) :
    ‖φ z‖ ≤ δ := by
  simpa [Function.extend_apply' _ _ _ off] using h.2 {z}

example {T : Type} (ψ : T → ℂ) : StateNear id ψ ψ 0 := ⟨Function.injective_id, fun _ => by simp⟩

section
variable {A N : Type} [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N] [Zero N]

/-- CONSISTENCY of `Approximates`. With blank ancillas, each entry is near; the ancillas nearly stay blank. -/
theorem norm_sub_le_of_approximates {U : Matrix (A × N) (A × N) ℂ} {U₀ δ} (h : Approximates U U₀ δ) (a b : A) (c : N) :
    ‖U (a, c) (b, 0) - if c = 0 then U₀ a b else 0‖ ≤ δ := by
  have column : besideZero (Pi.single b 1) = Pi.single (M := fun _ : A × N => ℂ) (b, 0) 1 :=
    funext fun ⟨_, _⟩ => by simp [besideZero, Pi.single_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
  have near := h.2 (Pi.single b 1)
  rw [column] at near
  refine le_trans ?_ (near.trans_eq (by simp [stateNorm, Pi.single_apply, apply_ite]))
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (a, c))))
  by_cases c = 0 <;> simp [besideZero, *]

example : Approximates (1 : Matrix (A × N) (A × N) ℂ) 1 0 :=
  ⟨by simp [Ket.IsUnitary], fun _ => by simp [stateDistance, stateNorm]⟩

end

/-! ## Words for gates, events that are passed on, tapes -/

variable {G : Type} [Gates G] [Gates.Matrices G]

/-- CONSISTENCY of `QuantumCircuit.Spelt`. One word for each gate: none is left out. -/
theorem exists_words_of_spelt {C : QuantumCircuit G} {ε 𝓢} (h : C.Spelt ε 𝓢) :
    ∃ words, words.length = C.gates.length ∧ 𝓢 = C.byWords words :=
  have ⟨_, each, _, e⟩ := h; ⟨_, by simpa using each.length_eq.symm, e⟩

/-- CONSISTENCY of `Relayed`. No event is passed over. -/
theorem ne_nil_of_relayed [Enc G] {ρ ω} {Z : Glue G} {D : QuantumCircuit G} {V W : ℕ} {e : Event (oracleAndCoin V)}
    {l : List (Event (oracleAndCoin W))} (h : Relayed ρ ω Z D e l) : l ≠ [] := by
  unfold Relayed at h
  split at h
  · simp [h]
  · simp [h]
  · obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := h
    simp
  · exact h.elim

/-- CONSISTENCY of `Process.Taped`. A text that draws is not the form of any text with its tape given. -/
theorem not_taped_draw {S : Interface} {α β : Type} {ans : AllowedAnswers S} {ε} {t : Cryptography.Text S α} {m}
    {μ : PMF β} {k} :
    ¬Cryptography.Process.Taped ans ε t m fun _ => .draw μ k := fun h => h.1 []

/-- CONSISTENCY of `Setting.Unique`. A program whose results spell two outputs at once returns nothing. -/
example {P : Prog Empty Empty} {told input N q Φ} :
    ¬Program.ReturnsWithin ⟨told, input, fun _ : Bool => []⟩ P N q Φ :=
  fun h => nomatch h.1 true false [] List.nil_prefix List.nil_prefix

/-! ## Programs that write circuits -/

variable {𝒢 : GateSet} {P : Prog Empty Empty} {α X : Type} [Enc α] [Enc X] {p : α} {A B : X → Type}
  {U : ∀ x, Staged (A x) (B x)}

/-- CONSISTENCY of `BuildsOn`. The program writes a circuit with the operator of the staged circuit. -/
theorem exists_of_buildsOn {T src tgt} (h : BuildsOn 𝒢 P p T U src tgt) (x : X) (a : A x) :
    ∃ (C : QuantumCircuit 𝒢.Gate) (F : Finset (B x)), DeterministicTime P p T (· = C) ∧ C.size ≤ T ∧
      (∀ y, (U x).mat y a ≠ 0 → y ∈ F) ∧ circuitOperator C.gates *ᵥ Pi.single (C.join (bitsOf x) (src x a) 0) 1 =
        ∑ y ∈ F, (U x).mat y a • Pi.single (C.join (bitsOf x) (tgt x y) 0) 1 :=
  have ⟨C, ⟨size, applies⟩, written⟩ := (h ⟨x⟩).exists_output
  have ⟨F, support, image⟩ := applies_mulVec applies x a
  ⟨C, F, written, size, fun y ne => (support y ne).1, image⟩

/-- CONSISTENCY of `ListsOnCells`. The circuit that is listed has the operator of the staged circuit, on cells of one
length. -/
theorem exists_of_listsOnCells {t T src tgt} (h : ListsOnCells 𝒢 P p t T U src tgt) (x : X) (a : A x) :
    ∃ (C : QuantumCircuit 𝒢.Gate) (b : ℕ) (F : Finset (B x)), C.IsUniform P p t ∧ C.size ≤ T ∧
      (∀ y, (U x).mat y a ≠ 0 → y ∈ F) ∧
      circuitOperator C.gates *ᵥ Pi.single (C.join (bitsOf x) (inCells b (src x a)) 0) 1 =
        ∑ y ∈ F, (U x).mat y a • Pi.single (C.join (bitsOf x) (inCells b (tgt x y)) 0) 1 :=
  have ⟨C, b, listed, size, _, _, applies⟩ := h ⟨x⟩
  have ⟨F, support, image⟩ := applies_mulVec applies x a
  ⟨C, b, F, listed, size, fun y ne => (support y ne).1, image⟩

end QL.Consistency
