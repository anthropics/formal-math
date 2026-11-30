/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Sieve

/-! TRUSTED; no machine here. Paper 1, Sections 32.3 and 32.5: elementary abelian series, the numbers of Theorem 32.16,
and what its circuit returns. The indices of the `μ_i` and `φ_i` start at `0`. -/

public section

namespace QL.Stab

open Sieve F2

section
variable {G : Type} [Group G] {μ : ℕ}

/-- Lemma 32.5 (b), Definition 32.7: `g a g⁻¹ a⁻¹ ∈ A'` for all `g ∈ G` and `a ∈ A`. -/
@[expose] def Central (A A' : Subgroup G) : Prop := ∀ g, ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ A'

/-- Definition 32.7: `(A / A', φ)` is an elementary abelian subquotient with `μ` generators. It is central if
`Central A A'`. Phase estimation is the circuit `estimate`; the `P_η` are `proj` in `Lemmas/Five/Hiding`. -/
structure IsLayer (A A' : Subgroup G) (φ : V μ → G) : Prop where
  normal : A.Normal
  normal' : A'.Normal
  le : A' ≤ A
  mem : ∀ z, φ z ∈ A
  hom : ∀ z z', (φ (z + z'))⁻¹ * (φ z * φ z') ∈ A'
  onto : ∀ a ∈ A, ∃ z, (φ z)⁻¹ * a ∈ A'

end

variable {Γ : Type} [Group Γ] {n : ℕ}

/-- Definition 32.13: `Γ = S 0 ⊇ ⋯ ⊇ S ℓ = 1` is an elementary abelian series. Computable series and preparation
circuits are in `P01/Lemmas/Circuits/Sieve`. -/
structure IsSeries (ℓ : ℕ) (μ : ℕ → ℕ) (S : ℕ → Subgroup Γ) (φ : ∀ j, V (μ j) → Γ) : Prop where
  pos : 1 ≤ ℓ
  mu_pos : ∀ j < ℓ, 1 ≤ μ j
  top : S 0 = ⊤
  bot : S ℓ = ⊥
  layer : ∀ j < ℓ, IsLayer (S j) (S (j + 1)) (φ j)

/-- Definition 32.13: all subquotients of the series are central. -/
@[expose] def CentralSeries (ℓ : ℕ) (S : ℕ → Subgroup Γ) : Prop := ∀ j < ℓ, Central (S j) (S (j + 1))

/-- The cases (General) and (Central) of Theorem 32.16: `w_i = μ_i + d` with `d ≥ 1`; in the case (Central) the series
is central and `d = 1`. -/
structure Case (central : Bool) (d ℓ : ℕ) (S : ℕ → Subgroup Γ) : Prop where
  pos : 1 ≤ d
  series : central → CentralSeries ℓ S
  one : central → d = 1

/-- Proof of Theorem 32.16, Step 1: `h_i = w_(i+1) ⋯ w_ℓ` for `w_i = μ_i + d`; the case (Central) has `d = 1`. -/
@[expose] def widths (ℓ : ℕ) (μ : ℕ → ℕ) (d i : ℕ) : ℕ := ∏ j ∈ Finset.Ico i ℓ, (μ j + d)

/-- Theorem 32.16: the bound `𝖲 = μ̄ ℓ (1 + μ_Σ) w_2 ⋯ w_ℓ` for the number of copies. -/
@[expose] def copies (ℓ : ℕ) (μ : ℕ → ℕ) (d : ℕ) : ℕ := muBar ℓ μ * ℓ * (1 + muBelow μ ℓ) * widths ℓ μ d 1

/-- Theorem 32.16: the error `δ` is `0` in the case (Central), `2^((1-d)/2)` in the case (General). -/
@[expose] noncomputable def stepError (central : Bool) (d : ℕ) : ℝ := if central then 0 else (2 : ℝ) ^ ((1 - d : ℝ) / 2)

variable (e : Γ ≃ V n)

/-- The operations on the strings that represent the elements of `Γ`. -/
@[expose] def Strings.of : Strings n := ⟨e 1, fun a b => e (e.symm a * e.symm b), fun a => e (e.symm a)⁻¹⟩

/-- The output in 32.15, 32.16 and 37.13: at most `len` strings are returned; except with probability `err` their
elements lie in `H` and generate it. -/
structure FindsGenerators (K : PMF (List (V n))) (H : Subgroup Γ) (len : ℕ) (err : ℝ) : Prop where
  length : ∀ L ∈ K.support, L.length ≤ len
  pr : 1 - err ≤ K.prob {L | (∀ a ∈ L, e.symm a ∈ H) ∧ Subgroup.closure {g | e g ∈ L} = H}

end QL.Stab
