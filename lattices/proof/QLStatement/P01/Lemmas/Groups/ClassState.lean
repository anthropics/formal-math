/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Bases

/-! TRUSTED; no machine here. Paper 1, Definitions 3.4 and 33.5: class states. A tuple of vectors of `L` is a map
`Fin n → L`. -/

public section

namespace QL.Pair

open Matrix Real

variable {ι V : Type} [AddCommGroup V] {r ν : ℕ} {L : Submodule ℤ (ι → ℚ)}

/-- The members of a tuple as vectors of `L_ℚ`. -/
abbrev vecs {n : ℕ} (Y : Fin n → L) : Fin n → ι → ℚ := fun j => Y j

/-- The tuple `B T` (before Lemma 3.3). -/
@[expose] def comb {M : Type} [AddCommGroup M] (B : Fin r → M) (T : Matrix (Fin r) (Fin ν) ℤ) : Fin ν → M :=
  fun j => ∑ i, T i j • B i

/-- The pairs `(B, T)` of a basis of `L` and a matrix of rank `r` in Hermite normal form. -/
@[expose] def pairs (L : Submodule ℤ (ι → ℚ)) (r ν : ℕ) : Set ((Fin r → L) × Matrix (Fin r) (Fin ν) ℤ) :=
  {p | IsBasis (vecs p.1) L ℚ ∧ IsHNF p.2}

/-- The tuple `Y` spans `L_ℚ`. -/
@[expose] def Spans (Y : Fin ν → L) : Prop := Submodule.span ℚ (Set.range (vecs Y)) = ⊤

/-- `(B_Y, T_Y)` -/
@[expose] noncomputable def split (r : ℕ) (Y : Fin ν → L) : (Fin r → L) × Matrix (Fin r) (Fin ν) ℤ :=
  Function.invFunOn (fun p => comb p.1 p.2) (pairs L r ν) Y

/-- `L / M` -/
abbrev Cls (L M : Submodule ℤ (ι → ℚ)) : Type := L ⧸ M.submoduleOf L

/-- The quotient map `L → L / M`. -/
abbrev quot (L M : Submodule ℤ (ι → ℚ)) : L →ₗ[ℤ] Cls L M := (M.submoduleOf L).mkQ

/-- The basis states `|a, 𝗀, T⟩`; `𝗀` consists of `gram` and `grams`. -/
@[ext] structure Label (V : Type) (r ν : ℕ) : Type where
  /-- `a` -/
  cls : Fin r → V
  /-- `Gram(B)` -/
  gram : Matrix (Fin r) (Fin r) ℚ
  /-- the sets of the `Gram_ω(B)` -/
  grams : List (Finset (Matrix (Fin r) (Fin r) ℚ))
  /-- `T` -/
  hnf : Matrix (Fin r) (Fin ν) ℤ

variable [Fintype ι] (S : Matrix ι ι ℚ) (Ω : EndStr ι) (s sStar : ℝ)

/-- `‖y‖` -/
noncomputable abbrev len (y : ι → ℚ) : ℝ := √(quad S y : ℚ)

/-- The finite set `𝒴` of the tuples that span `L_ℚ` and whose members have norm at most `s_*`. -/
@[expose] def tuples (L : Submodule ℤ (ι → ℚ)) (S : Matrix ι ι ℚ) (sStar : ℝ) (ν : ℕ) : Set (Fin ν → L) :=
  {Y | Spans Y ∧ ∀ j, len S (vecs Y j) ≤ sStar}

/-- `|ψ(B), Gram_Ω(B), T⟩` -/
@[expose] def label (ψ : L →ₗ[ℤ] V) (p : (Fin r → L) × Matrix (Fin r) (Fin ν) ℤ) : Label V r ν :=
  ⟨fun i => ψ (p.1 i), gramOn S.bilin (vecs p.1), gramSets S Ω (vecs p.1), p.2⟩

open Classical in
/-- `f(B, T)` of Definition 3.4 and Definition 33.5 -/
@[expose] noncomputable def amp (p : (Fin r → L) × Matrix (Fin r) (Fin ν) ℤ) : ℝ :=
  if ∀ j, len S (vecs (comb p.1 p.2) j) ≤ sStar then
    exp (-π / (2 * s ^ 2) * ((ratM p.2)ᵀ * gramOn S.bilin (vecs p.1) * ratM p.2).trace) else 0

variable (L) in
/-- `Z = ∑ f(B, T)²` -/
@[expose] noncomputable def classNorm (r ν : ℕ) : ℝ := ∑ᶠ p ∈ pairs L r ν, amp S s sStar p ^ 2

/-- Definition 33.5: the class state `Θ(L, ψ)`, in a register `Λ` that stores `|a, 𝗀, T⟩` as `enc ⟨a, 𝗀, T⟩`. -/
@[expose] noncomputable def classState {Λ : Type} [DecidableEq Λ] (ψ : L →ₗ[ℤ] V) (enc : Label V r ν → Λ) : Λ → ℂ :=
  ((√(classNorm L S s sStar r ν) : ℝ) : ℂ)⁻¹ •
    ∑ᶠ p ∈ pairs L r ν, (amp S s sStar p : ℂ) • Pi.single (enc (label S Ω ψ p)) 1

end QL.Pair
