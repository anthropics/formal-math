/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Groups
public import QLStatement.P01.Lemmas.Groups.ClassState

/-! TRUSTED; no machine here. The notions of Section 33 of paper 1. Homomorphisms of abelian groups are
written as `ℤ`-linear maps, and `Aut V` is `V ≃ₗ[ℤ] V`. -/

public section

namespace QL.Pair

open Matrix
open scoped Pointwise

/-! ## Theorem 33.2 -/

/-- The assertions of Theorem 33.2. -/
structure LevelTwo {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℚ) (N L : Submodule ℤ (ι → ℚ)) : Prop where
  four : ∀ h : GL ι ℚ, IsIsometry S L S L h → h.1 - 1 ∈ (4 : ℤ) • nn L N → h = 1
  bijection : Set.BijOn (fun p => 1 - 2 • p) (BB S L N) (Units.val '' OrthQ S L [] ((2 : ℤ) • nn L N))
  closed : ∀ p ∈ BB S L N, ∀ p' ∈ BB S L N,
    p * p' = p' * p ∧ p * p' ∈ BB S L N ∧ p - p * p' ∈ BB S L N ∧ p + p' - p * p' ∈ BB S L N
  boolean : (BB S L N).Finite ∧ ∃ _ : BooleanAlgebra (BB S L N), ∀ p p' : BB S L N,
    (p' ≤ p ↔ p.1 * p'.1 = p'.1) ∧ (symmDiff p p').1 = p.1 + p'.1 - 2 • (p.1 * p'.1) ∧
      (1 - 2 • p.1) * (1 - 2 • p'.1) = 1 - 2 • (symmDiff p p').1
  summands : Set.BijOn (act · L) (BB S L N) {P | S.bilin.IsSummand P L ∧ P ≤ N}
  atoms : ∀ p ∈ BB S L N, p ∈ atoms (BB S L N) ↔ S.bilin.IsIndecomposable (act p L)
  unique : ∃! D : Set (Submodule ℤ (ι → ℚ)),
    (∀ P ∈ D, S.bilin.IsIndecomposable P) ∧ D.Pairwise (fun P Q => P ≤ S.bilin.perp Q) ∧ sSup D = L

/-! ## Level structures -/

section
variable {ι ι' V : Type} [AddCommGroup V] {r ν : ℕ} {L : Submodule ℤ (ι → ℚ)} {L' : Submodule ℤ (ι' → ℚ)}

/-- Definition 33.4: a level structure on `L` with values in `V`. -/
structure IsLevel (ψ : L →ₗ[ℤ] V) : Prop where
  finite : Finite V
  surj : Function.Surjective ψ

/-- `ker ψ`, as a subgroup of `L_ℚ`. -/
@[expose] def kernel (ψ : L →ₗ[ℤ] V) : Submodule ℤ (ι → ℚ) := (LinearMap.ker ψ).map L.subtype

/-- Definition 33.4: `γ ψ`. -/
abbrev twist (γ : V ≃ₗ[ℤ] V) (ψ : L →ₗ[ℤ] V) : L →ₗ[ℤ] V := γ.toLinearMap ∘ₗ ψ

/-- Definition 33.5: `U_γ |a, 𝗀, T⟩ = |γ a, 𝗀, T⟩`. -/
instance : MulAction (V ≃ₗ[ℤ] V) (Label V r ν) where
  smul γ l := { l with cls := fun i => γ (l.cls i) }
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The register represents the basis states in `O`, and `Γ` acts on its contents as `ρ(Γ) ⊆ Aut V` on them (Convention
A.9, Registers). -/
structure Stores {Λ Γ : Type} [Group Γ] [MulAction Γ Λ] (ρ : Γ →* (V ≃ₗ[ℤ] V)) (O : Set (Label V r ν))
    (enc : Label V r ν → Λ) : Prop where
  injOn : O.InjOn enc
  smul : ∀ γ, ∀ l ∈ O, enc (ρ γ • l) = γ • enc l

variable [Fintype ι] [Fintype ι']

/-- The basis states whose entries `𝗀` and `T` occur in the class states of `L`. -/
@[expose] def occurring (V : Type) (L : Submodule ℤ (ι → ℚ)) (S : Matrix ι ι ℚ) (Ω : EndStr ι) (sStar : ℝ) (r ν : ℕ) :
    Set (Label V r ν) :=
  {l | ∃ Y ∈ tuples L S sStar ν, l.gram = gramOn S.bilin (vecs (split r Y).1) ∧
    l.grams = gramSets S Ω (vecs (split r Y).1) ∧
    l.hnf = (split r Y).2}

/-- An isomorphism `(L, ψ) → (L', ψ')` (Definition 33.4). -/
structure IsIso (S : Matrix ι ι ℚ) (Ω : EndStr ι) (ψ : L →ₗ[ℤ] V) (S' : Matrix ι' ι' ℚ) (Ω' : EndStr ι')
    (ψ' : L' →ₗ[ℤ] V) (g : Matrix ι' ι ℚ) : Prop where
  isometry : IsIsometry S L S' L' g
  respects : Respects g Ω Ω'
  level : ∀ (x : L) (x' : L'), (x' : ι' → ℚ) = g *ᵥ x → ψ' x' = ψ x

/-- Theorem 33.7 (c): `ψ h = γ ψ`. -/
@[expose] def Induces (ψ : L →ₗ[ℤ] V) (h : Matrix ι ι ℚ) (γ : V ≃ₗ[ℤ] V) : Prop :=
  ∀ x x' : L, (x' : ι → ℚ) = h *ᵥ x → ψ x' = γ (ψ x)

variable (L) (S : Matrix ι ι ℚ) (Ω : EndStr ι) (s sStar : ℝ)

/-- The data of Definition 33.5, but for `Ω` and `ψ`. -/
structure ClassData (r ν : ℕ) : Prop where
  posDef : S.PosDef
  lat : L.IsLattice ℚ
  card : Fintype.card ι = r
  le_ν : r ≤ ν
  s_pos : 0 < s
  sStar_pos : 0 < sStar
  span : Submodule.span ℚ {y | y ∈ L ∧ len S y ≤ sStar} = ⊤

variable {L}

open Classical in
/-- The class state of Definition 33.5 in the space with the basis states `|a, 𝗀, T⟩`. -/
noncomputable abbrev theta (r ν : ℕ) (ψ : L →ₗ[ℤ] V) : Label V r ν → ℂ := classState S Ω s sStar ψ id

/-- The inner product in the space with the basis states `Λ`, for vectors with finitely many nonzero entries. -/
@[expose] noncomputable def inner {Λ : Type} (Φ Ψ : Λ → ℂ) : ℂ := ∑ᶠ l, star (Φ l) * Ψ l

/-- `U_γ Φ`, for a group that permutes the basis states. -/
@[expose] def shift {Γ Λ : Type} [Group Γ] [MulAction Γ Λ] (γ : Γ) (Φ : Λ → ℂ) : Λ → ℂ := fun l => Φ (γ⁻¹ • l)

/-- The assertions (c) of Theorem 33.7. -/
structure Stabilizer [DecidableEq ι] (r ν : ℕ) (ψ : L →ₗ[ℤ] V) : Prop where
  induces : ∀ h : GL ι ℚ, IsIsometry S L S L h → act h.1 (kernel ψ) = kernel ψ → ∃! γ, Induces ψ h γ
  injective : ∀ h h' : GL ι ℚ, IsIsometry S L S L h → IsIsometry S L S L h' → ∀ γ, Induces ψ h γ → Induces ψ h' γ →
    h = h'
  hides : ∃ H : Subgroup (V ≃ₗ[ℤ] V), (∀ γ, γ ∈ H ↔ ∃ h : GL ι ℚ, (IsIsometry S L S L h ∧ Respects h.1 Ω Ω) ∧
      act h.1 (kernel ψ) = kernel ψ ∧ Induces ψ h γ) ∧
    (∀ γ ∈ H, inner (theta S Ω s sStar r ν ψ) (shift γ (theta S Ω s sStar r ν ψ)) = 1) ∧
    ∀ γ ∉ H, inner (theta S Ω s sStar r ν ψ) (shift γ (theta S Ω s sStar r ν ψ)) = 0

end

end QL.Pair
