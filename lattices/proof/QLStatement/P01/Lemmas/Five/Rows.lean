/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Five.Rings
public import QLStatement.P01.Text.Five.Four

/-! TRUSTED; no machine here. The notions of Sections 37.2 to 37.5 of paper 1. -/

public section

namespace QL.Four

open Matrix Ket Sieve F2 Stab Staged Pair
open scoped Pointwise

section
variable {Γ J J' : Type} [Group Γ]

/-- Definition 37.7: `Z' ⊆ Z` are normal subgroups, and `Z / Z'` lies in the center of `Γ / Z'`. -/
structure CentralOver (Z Z' : Subgroup Γ) : Prop where
  normal : Z.Normal
  normal' : Z'.Normal
  le : Z' ≤ Z
  central : Central Z Z'

/-- Definition 37.7: `∇(Z, Z') = {(z₁, z₂) ∈ Z × Z : z₁ z₂ ∈ Z'}`. -/
@[expose] def nabla {Z Z' : Subgroup Γ} (h : CentralOver Z Z') : Subgroup (Γ × Γ) where
  carrier := {z | z.1 ∈ Z ∧ z.2 ∈ Z ∧ z.1 * z.2 ∈ Z'}
  one_mem' := ⟨one_mem _, one_mem _, by simp⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, mul_mem ha.2.1 hb.2.1, by
    simpa [mul_assoc] using mul_mem (mul_mem (h.normal'.conj_mem _ (h.central b.1 _ ha.2.1) a.1) ha.2.2) hb.2.2⟩
  inv_mem' ha := ⟨inv_mem ha.1, inv_mem ha.2.1, by simpa using inv_mem (h.normal'.mem_comm ha.2.2)⟩

/-- Groups `V, V₁, V₂, V₃` and a map `φ : S → Γ`. -/
structure Quad (Γ J J' : Type) [Group Γ] : Type where
  /-- `V` -/
  V : Subgroup Γ
  /-- `V₁` -/
  V₁ : Subgroup Γ
  /-- `V₂` -/
  V₂ : Subgroup Γ
  /-- `V₃` -/
  V₃ : Subgroup Γ
  /-- `φ` -/
  φ : Sg J J' → Γ

/-- The assertions of Lemma 37.3 (c). The isomorphism of `S` onto `V / V₃` is stated on representatives (`mem`, `hom`,
`onto`, `mem₃`); see `Valid.exists_mulEquiv`. -/
structure Quad.Valid (q : Quad Γ J J') (H : Subgroup Γ) : Prop where
  upper : CentralOver q.V q.V₁
  le : q.V₂ ≤ q.V₁
  lower : CentralOver q.V₂ q.V₃
  disjoint : H ⊓ q.V = ⊥
  mem : ∀ u, q.φ u ∈ q.V
  hom : ∀ u u', (q.φ (u + u'))⁻¹ * (q.φ u * q.φ u') ∈ q.V₃
  onto : ∀ v ∈ q.V, ∃ u, (q.φ u)⁻¹ * v ∈ q.V₃
  mem₁ : ∀ u, q.φ u ∈ q.V₁ ↔ low u.1 = 0
  mem₂ : ∀ u, q.φ u ∈ q.V₂ ↔ low u.1 = 0 ∧ u.2 = 0
  mem₃ : ∀ u, q.φ u ∈ q.V₃ ↔ u = 0

end

section
open scoped Real
variable {J J' : Type} [Fintype J] [Fintype J']

/-- Definition 37.4: `exp(2πi ⟨η, u⟩)`, where `⟨η, u⟩ = ∑ η'_t u'_t / 16 + ∑ η''_t u''_t / 4`. -/
@[expose] noncomputable def pairing (η u : Sg J J') : ℂ :=
  Complex.exp (2 * π * Complex.I *
    (∑ t, ((η.1 t).val * (u.1 t).val : ℂ) / 16 + ∑ t, ((η.2 t).val * (u.2 t).val : ℂ) / 4))

/-- Definition 37.4: the quantum Fourier transform `|u⟩ ↦ |S|^(-1/2) ∑ η, exp(-2πi ⟨η, u⟩) |η⟩` of `S`. -/
@[expose] noncomputable def dftS (J J' : Type) [Fintype J] [Fintype J'] : Matrix (Sg J J') (Sg J J') ℂ :=
  .of fun η u => ((√(Nat.card (Sg J J')) : ℝ) : ℂ)⁻¹ * (pairing η u)⁻¹

/-- Definition 37.4: the character `χ` of `V` is identified with `η ∈ S`: `χ(φ(u)) = exp(2πi ⟨η, u⟩)`. -/
@[expose] def Quad.Names {Γ : Type} [Group Γ] (q : Quad Γ J J') (η : Sg J J') (χ : Chars q.V q.V₃) : Prop :=
  ∀ u (mem : q.φ u ∈ q.V), (χ.1 ⟨q.φ u, mem⟩ : ℂ) = pairing η u

end

section
variable {G G₀ Y O A X : Type} [Group G] [Group G₀] [Finite G₀] [Fintype Y] [DecidableEq Y] [Fintype O]
  [DecidableEq O] [Zero O] [Fintype A] [DecidableEq A] [Zero A] [Fintype X] [DecidableEq X] [Zero X]

/-- The first circuit in Definition 37.5: `F` is unitary and maps `|0⟩ ⊗ Ξ` to `∑ |η⟩ ⊗ P_η Ξ` for every vector `Ξ` that
`Δ(M')` fixes; the basis states of the register `X` stand for the characters. -/
structure IsSplit (Δ : Representation G₀ Y) {M M' : Subgroup G₀} (e : X ≃ Chars M M') (F : Matrix (X × Y) (X × Y) ℂ) :
    Prop where
  unitary : Ket.IsUnitary F
  map : ∀ Ξ, (∀ u ∈ M', Δ.act u *ᵥ Ξ = Ξ) → ∀ η y, ∑ y', F (η, y) (0, y') * Ξ y' = (proj Δ (e η).1 *ᵥ Ξ) y

/-- Definition 37.5: `∑ |η⟩⟨η| ⊗ U η` is a selection circuit with the numbers `a(o, η)`. The registers are those of `o`,
of the ancilla qubits and of the flag qubit; `amplitude` gives the part of `U η |0⟩` with the flag `0`. -/
structure IsSelection (Δ : Representation G₀ Y) (Φ : Y → ℂ) (E : Subgroup G) (𝒪 : Finset O) (ι : O → G →* G₀)
    (K : Subgroup G)
    {M M' : Subgroup G₀} (e : X ≃ Chars M M') (U : X → Matrix (O × A × ZMod 2) (O × A × ZMod 2) ℂ)
    (a : O → Chars M M' → ℝ) : Prop where
  unitary : ∀ η, Ket.IsUnitary (U η)
  admissible : Admissible Δ Φ E 𝒪 ι K a
  amplitude : ∀ η, proj Δ (e η).1 *ᵥ Φ ≠ 0 → ∀ o z, U η (o, z, 0) 0 = if z = 0 then (a o (e η) : ℂ) else 0

/-- Definition 37.5: the circuit `A⁻¹ S A`, on fresh qubits and the given register: `F`, the selection circuit, the
inverse of `F`. -/
@[expose] noncomputable def associatedCircuit (F : Matrix (X × Y) (X × Y) ℂ)
    (U : X → Matrix (O × A × ZMod 2) (O × A × ZMod 2) ℂ) : Staged Y ((O × A × ZMod 2) × X × Y) :=
  map (0, 0, ·) ⨾ (onSnd fun _ => step F) ⨾ (onFst fun x => step (U x.1)) ⨾ onSnd fun _ => step Fᴴ

/-- Lemma 37.6: `φ = ∑ ‖Φ_η‖² (1 - ∑ a(o, η)²)`. -/
@[expose] noncomputable def flagProb (Δ : Representation G₀ Y) (Φ : Y → ℂ) {M M' : Subgroup G₀}
    (a : O → Chars M M' → ℝ) : ℝ :=
  ∑ η : Chars M M', (∑ y, ‖(proj Δ η.1 *ᵥ Φ) y‖ ^ 2) * (1 - ∑ o, a o η ^ 2)

end

/-- Lemma 37.8: `γ ↦ (γ, γ)`. -/
@[expose] def diag (Γ : Type) [Group Γ] : Γ →* Γ × Γ := (MonoidHom.id Γ).prod (MonoidHom.id Γ)

/-- Lemma 37.2: `k₀ = dim_(𝔽₂) (N + 2L) / 2L`. -/
@[expose] noncomputable def kZero {ι : Type} (L N : Submodule ℤ (ι → ℚ)) : ℕ :=
  dimTwo (N ⊔ (2 : ℤ) • L) ((2 : ℤ) • L)

/-- Definition 37.1: `𝔞(i, j) = 2^i 𝔠 + 2^j 𝔟`. -/
@[expose] def aa {A : Type} [Ring A] {c b : ℕ} (x : Fin c → A) (x' : Fin b → A) (i j : ℕ) : Submodule ℤ A :=
  (2 ^ i : ℤ) • Submodule.span ℤ (Set.range x) ⊔ (2 ^ j : ℤ) • Submodule.span ℤ (Set.range x')

/-! Short cuts for the search of instances. -/

instance (n m : ℕ) : DecidableEq (Pos n m) := inferInstance
instance (n m : ℕ) : Fintype (Pos n m) := inferInstance
instance (n : ℕ) : DecidableEq (V n) := inferInstance
instance (n m : ℕ) : DecidableEq (V n × V m × ZMod 2) := inferInstance
instance (c b d : ℕ) : DecidableEq (Fam c b d) := inferInstance
instance (c b d : ℕ) : Fintype (Fam c b d) := inferInstance
instance (c b d : ℕ) : DecidableEq ((Regs c b d → ZMod 2) × Anc c b d × ZMod 2) := inferInstance
instance (c b d : ℕ) : Fintype ((Regs c b d → ZMod 2) × Anc c b d × ZMod 2) := inferInstance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c b : ℕ}

section
variable (L N : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (κ : ℕ)

/-- Before Lemma 37.3: `Γ = Γ(2𝔯)`. -/
abbrev GamTwo : Type := Gam L ((2 : ℤ) ^ κ • N) ((2 : ℤ) • rr L N Ω)

/-- `Γ(𝔞)` as a subgroup of `Γ`. -/
noncomputable abbrev gamSub (a : Submodule ℤ (Matrix ι ι ℚ)) : Subgroup (GamTwo L N Ω κ) := Gam.sub _ _ _ a

/-- `1 + X̄` -/
noncomputable abbrev gamOf (X : Matrix ι ι ℚ) : GamTwo L N Ω κ := Gam.of _ _ _ X

variable (x : Fin c → Matrix ι ι ℚ) (x' : Fin b → Matrix ι ι ℚ)

/-- `Γ(𝔞(i, j))` -/
@[expose] noncomputable def gamA (i j : ℕ) : Subgroup (GamTwo L N Ω κ) := gamSub L N Ω κ (aa x x' i j)

/-- The groups `V, V₁, V₂, V₃` and the map `φ` of Lemma 37.3 (c). -/
@[expose] noncomputable def quad (i : ℕ) : Quad (GamTwo L N Ω κ) (Fin c) (Fin b) where
  V := gamA L N Ω κ x x' i (i + 2)
  V₁ := gamSub L N Ω κ ((2 ^ (i + 2) : ℤ) • rr L N Ω)
  V₂ := gamA L N Ω κ x x' (i + 2) (i + 4)
  V₃ := gamSub L N Ω κ ((2 ^ (i + 4) : ℤ) • rr L N Ω)
  φ u := gamOf L N Ω κ ((2 ^ i : ℤ) • ∑ t, (u.1 t).val • x t + (2 ^ (i + 2) : ℤ) • ∑ t, (u.2 t).val • x' t)

end

/-- The notation of Definition 37.1, and `κ ≥ 7`. -/
structure Rows (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (κ : ℕ) (x : Fin c → Matrix ι ι ℚ)
    (x' : Fin b → Matrix ι ι ℚ) : Prop where
  pair : IsPair S N L
  single : Ω.Single
  core : IsCore (rr L N Ω) x x'
  seven_le : 7 ≤ κ

/-- Before Lemma 37.3: `H`, the image of `O(L; 2𝔯)` in `Γ`. -/
noncomputable abbrev gamH (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (κ : ℕ) :
    Subgroup (GamTwo L N Ω κ) := Gam.image L _ S Ω _

end

end QL.Four
