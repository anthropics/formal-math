/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Groups.Series
public import QLStatement.Base.Registers.Representations

/-! TRUSTED; no machine here. The notions of Sections 32.1 to 32.4 of paper 1. A vector on two
registers is a function of two basis states, and the product `K E` of a subgroup and a normal subgroup is `K ⊔ E`. -/

public section

namespace QL

open Matrix Ket Sieve F2 Staged
open scoped ComplexOrder

section
variable {Γ Γ' G G₀ Y Ω : Type} [Group G] [Group G₀] [Fintype Y] [DecidableEq Y] {μ : ℕ}

namespace Sieve.Representation

open F2

/-- Lemma 32.4 (d): `Π = |E|⁻¹ ∑ u ∈ E, Δ(u)`. -/
@[expose] noncomputable def avg [Finite G] (Δ : Representation G Y) (E : Subgroup G) : Matrix Y Y ℂ :=
  have := Fintype.ofFinite E
  (Nat.card E : ℂ)⁻¹ • ∑ u : E, Δ.act u

/-- Definition 32.3: `c_Φ(g) = ⟨Φ, Δ(g) Φ⟩`. -/
@[expose] def coeff (Δ : Representation G Y) (Φ : Y → ℂ) (g : G) : ℂ := braket Φ (Δ.act g *ᵥ Φ)

end Sieve.Representation

namespace Stab

/-- The operators `U g` form a unitary representation, with respect to which `Φ` hides `K`. -/
@[expose] def HidesUnder (U : G → Matrix Y Y ℂ) (K : Subgroup G) (Φ : Y → ℂ) : Prop :=
  ∃ Δ : Representation G Y, Δ.act = U ∧ Hides Δ K Φ

/-- `ψ` is within `δ` of such a state. -/
@[expose] def NearlyHides (U : G → Matrix Y Y ℂ) (K : Subgroup G) (δ : ℝ) (ψ : Y → ℂ) : Prop :=
  ∃ Φ, HidesUnder U K Φ ∧ stateDistance ψ Φ ≤ δ

/-- Lemma 32.5: `M' ⊆ M`, `M'` is normal in `M`, and `M / M'` is abelian (`abelianOver_iff`). -/
structure AbelianOver (M M' : Subgroup G) : Prop where
  le : M' ≤ M
  comm : ∀ v ∈ M, ∀ v' ∈ M, v * v' * v⁻¹ * v'⁻¹ ∈ M'

/-- The character `η` of `M` is trivial on `M ∩ K`. -/
@[expose] def TrivialOn {M : Subgroup G} (η : M →* ℂˣ) (K : Subgroup G) : Prop := ∀ v : M, ↑v ∈ K → η v = 1

/-- The characters of `M` that are trivial on `M'`. -/
abbrev Chars (M M' : Subgroup G) : Type := {η : M →* ℂˣ // TrivialOn η M'}

/-- Definition 32.7: `η · z = 0` whenever `φ(z) ∈ A'`. -/
@[expose] def IsChar (A' : Subgroup G) (φ : V μ → G) (η : V μ) : Prop := ∀ z, φ z ∈ A' → η ⬝ᵥ z = 0

/-- Lemma 32.12: `F_g(a, z) = φ(z) g^a` on `𝔽₂ × 𝔽₂^μ`, with the coordinate `a` first. -/
@[expose] def liftMap (φ : V μ → G) (g : G) (v : V (μ + 1)) : G := φ (Fin.tail v) * g ^ (v 0).val

/-- The circuits `T` carry out the representation `Δ`; the element `g` is represented by `e g`. -/
@[expose] def Action.Is (T : Action Γ Y) (e : G → Γ) (Δ : Representation G Y) : Prop := ∀ g, (T (e g)).mat = Δ.act g

section
variable [Finite G]

instance {M M' : Subgroup G} : Finite (Chars M M') := Subtype.finite

noncomputable instance {M M' : Subgroup G} : Fintype (Chars M M') := .ofFinite _

/-- Lemma 32.5: `P_η = |M|⁻¹ ∑ v ∈ M, conj(η(v)) Δ(v)`. -/
@[expose] noncomputable def proj (Δ : Representation G Y) {M : Subgroup G} (η : M →* ℂˣ) : Matrix Y Y ℂ :=
  have := Fintype.ofFinite M
  (Nat.card M : ℂ)⁻¹ • ∑ v : M, star (η v : ℂ) • Δ.act v

/-- Lemma 32.5 (b). The matrix coefficients of `Φ_η` are `η(v) ‖Φ_η‖²` on `K v`, and `0` outside `K M`. -/
abbrev CentralCoeff (Δ : Representation G Y) (K : Subgroup G) (Φ : Y → ℂ) {M : Subgroup G} (η : M →* ℂˣ) : Prop :=
  (∀ k ∈ K, ∀ v : M, Δ.coeff (proj Δ η *ᵥ Φ) (k * v) = η v * (∑ y, ‖(proj Δ η *ᵥ Φ) y‖ ^ 2 : ℝ)) ∧
    ∀ g ∉ K ⊔ M, Δ.coeff (proj Δ η *ᵥ Φ) g = 0

end

variable [Finite G₀]

/-- The hypotheses of Lemma 32.6. -/
structure Selection (Δ : Representation G₀ Y) (K₀ : Subgroup G₀) (Φ : Y → ℂ) (M M' : Subgroup G₀) (E : Subgroup G)
    (𝒪 : Finset Ω)
    (ι : Ω → G →* G₀) (K : Subgroup G) : Prop where
  hides : Hides Δ K₀ Φ
  abelian : AbelianOver M M'
  le : M' ≤ K₀
  normal : E.Normal
  nonempty : 𝒪.Nonempty
  maps : ∀ o ∈ 𝒪, ∀ u ∈ E, ι o u ∈ M
  comap : ∀ o ∈ 𝒪, K₀.comap (ι o) = K

/-- Lemma 32.6: `𝖼 = |E| / (|K ∩ E| |𝒪|)`. -/
@[expose] noncomputable def cst (K E : Subgroup G) (𝒪 : Finset Ω) : ℝ := Nat.card E / (Nat.card (K ⊓ E :) * 𝒪.card)

open Classical in
/-- Lemma 32.6: `Sol(η)`, the `o ∈ 𝒪` with `η ∘ ι_o = 1` on `E`. -/
@[expose]
noncomputable def sol (E : Subgroup G) (𝒪 : Finset Ω) (ι : Ω → G →* G₀) {M : Subgroup G₀} (η : M →* ℂˣ) : Finset Ω :=
  {o ∈ 𝒪 | TrivialOn η (E.map (ι o))}

omit [Finite G₀] in
/-- Lemma 32.6 (a): the state `Υ = 𝖼^(1/2) ∑ o ∈ 𝒪, |o⟩ ⊗ Π_o Φ`. -/
@[expose] noncomputable def selected [Finite G] [DecidableEq Ω] (Δ : Representation G₀ Y) (Φ : Y → ℂ) (E : Subgroup G)
    (𝒪 : Finset Ω) (ι : Ω → G →* G₀) (K : Subgroup G) (x : Ω × Y) : ℂ :=
  if x.1 ∈ 𝒪 then √(cst K E 𝒪) * ((Δ.comp (ι x.1)).avg E *ᵥ Φ) x.2 else 0

/-- Lemma 32.6 (b): the vector `Φ_a = ∑ o η, a(o, η) |o⟩ ⊗ Φ_η`. -/
@[expose] noncomputable def weighted [Fintype Ω] [DecidableEq Ω] (Δ : Representation G₀ Y) (Φ : Y → ℂ)
    {M M' : Subgroup G₀} (a : Ω → Chars M M' → ℝ) : Ω × Y → ℂ :=
  ∑ o, ∑ η, (a o η : ℂ) • tensorOfTwo (ket o) (proj Δ η.1 *ᵥ Φ)

/-- The numbers `a(o, η)` of Lemma 32.6 (b). -/
@[expose] def Admissible (Δ : Representation G₀ Y) (Φ : Y → ℂ) (E : Subgroup G) (𝒪 : Finset Ω) (ι : Ω → G →* G₀)
    (K : Subgroup G) {M M' : Subgroup G₀} (a : Ω → Chars M M' → ℝ) : Prop :=
  ∀ η, proj Δ η.1 *ᵥ Φ ≠ 0 → ∀ o, 0 ≤ a o η ∧ a o η ≤ √(cst K E 𝒪) ∧ (o ∉ sol E 𝒪 ι η.1 → a o η = 0)

end Stab

end

namespace Stab

/-! ## Registers of different kinds

The registers of the circuits have the basis states `R`. Those of the given register `j` are the `pad j y`, as when
idle qubits in the state `|0⟩` are added to it (Convention A.9). -/

variable {Γ G X Y R : Type} [Group G] [Fintype Y] [DecidableEq Y]

/-- The circuits `T` carry out a representation that acts on the basis states `pad y` as `Δ` does on the `y`. -/
@[expose] def Action.IsOn [Fintype R] [DecidableEq R] (T : Action Γ R) (e : G → Γ) (pad : Y ↪ R)
    (Δ : Representation G Y) : Prop :=
  ∃ Δ' : Representation G R, T.Is e Δ' ∧ ∀ g, (Δ'.act g).submatrix pad pad = Δ.act g

/-- Only the basis states `pad y` occur in `ψ`. On them `ψ` is within `δ` of a state that hides `K` with respect to
the representation by which the `U g` act there. -/
@[expose] def NearlyHidesOn (pad : Y → X) (U : G → Matrix X X ℂ) (K : Subgroup G) (δ : ℝ) (ψ : X → ℂ) : Prop :=
  (∀ x ∉ Set.range pad, ψ x = 0) ∧ NearlyHides (fun g => (U g).submatrix pad pad) K δ (ψ ∘ pad)

/-- Proposition 32.9: the registers `j ≤ w` are in the states `Φ j`, the other qubits are fresh, and `C` is applied. The
result is within `δ` of a state that hides `K` with respect to the representation controlled by `y`. -/
@[expose] def Converts [Enc Γ] [Fintype R] {w μ : ℕ} {Y : Fin w → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (code : G → Γ) (pad : ∀ j, Y j ↪ R) (T : Fin w → Action Γ R) (Φ : ∀ j, Y j → ℂ)
    (C : Staged (Node w μ R) (Node w μ R)) (K : Subgroup G) (δ : ℝ) : Prop :=
  NearlyHidesOn (fun x : V w × ∀ j, V μ × Y j => (x.1, fun j => ((x.2 j).1, pad j (x.2 j).2)))
    (fun g => (Action.onNode (code 1) μ T (code g)).mat) K δ
    ((map (fun x => fresh μ fun j => pad j (x j)) ⨾ C).mat *ᵥ fun x : ∀ j, Y j => ∏ j, Φ j (x j))

end Stab

end QL
