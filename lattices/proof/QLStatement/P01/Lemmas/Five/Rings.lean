/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Five.Classes
public import QLStatement.P01.Lemmas.Five.Hiding
public import QLStatement.P01.Text.Five.Strings
public import Mathlib.GroupTheory.PGroup

/-! TRUSTED; no machine here. The notions of Section 35 of paper 1. Products and powers of subgroups of a
ring `A` are those of `Submodule ℤ A`. -/

public section

/-! ## Lemma 35.1. The ring `𝔮̄` is a subgroup `q` of a ring `A` with identity, in which `1 + X` is taken -/

namespace QL.Adjoint

section
variable {A : Type} [Ring A]

/-- `q` is a ring with `q^c = 0` for some `c ≥ 1`. -/
structure NilRing (q : Submodule ℤ A) : Prop where
  mul_le : q * q ≤ q
  pow_eq : ∃ c, 1 ≤ c ∧ q ^ c = ⊥

/-- `a` is an ideal of the ring `q`. -/
structure IsIdeal (q a : Submodule ℤ A) : Prop where
  le : a ≤ q
  mul_le : q * a ⊔ a * q ≤ a

/-- The coset `g (1 + a)`. -/
@[expose] def coset (g : A) (a : Submodule ℤ A) : Set A := (fun X => g * (1 + X)) '' a

/-- The assertions of Lemma 35.1; `1 + a` is `coset 1 a`. In (c), `H` and `H'` are the groups `1 + a` and `1 + a'`. -/
structure Groups (q : Submodule ℤ A) : Prop where
  group : ∃ G : Subgroup Aˣ, Units.val '' G = coset 1 q ∧ Nat.card G = Nat.card q
  normal : ∀ a, IsIdeal q a → ∃ H : Subgroup Aˣ, Units.val '' H = coset 1 a ∧
    ∀ g : Aˣ, g.1 ∈ coset 1 q → (∀ γ ∈ H, g * γ * g⁻¹ ∈ H) ∧
      coset g.1 a = (g.1 + ·) '' a ∧ (g.1 + ·) '' a = (fun X => (1 + X) * g.1) '' a
  layer : ∀ a a', IsIdeal q a → IsIdeal q a' → a' ≤ a → a * a ≤ a' →
    (∀ H H' : Subgroup Aˣ, Units.val '' H = coset 1 a → Units.val '' H' = coset 1 a' →
      ∃ (_ : (H'.subgroupOf H).Normal) (φ : Multiplicative a →* H ⧸ H'.subgroupOf H),
        (∀ (X : a) (g : H), g.1.1 = 1 + X.1 → φ (.ofAdd X) = QuotientGroup.mk g) ∧ Function.Surjective φ ∧
        ∀ X : a, φ (.ofAdd X) = 1 ↔ X.1 ∈ a') ∧
    (q * a ⊔ a * q ≤ a' → ∀ g : Aˣ, g.1 ∈ coset 1 q → ∀ X ∈ a, g.1 * (1 + X) * g⁻¹.1 ∈ coset (1 + X) a')

end

end QL.Adjoint

/-! ## The groups `Γ(𝔮)`. The ring `𝔯̄` is identified with its image in the endomorphisms of `L/2^κ N` -/

namespace QL.Pair

open Matrix Adjoint
open F2 (V)
open scoped Pointwise

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

section
variable (L M : Submodule ℤ (ι → ℚ))

open Classical in
/-- The endomorphism `X̄` of `L/M` that `X` induces, if `X L ⊆ L` and `X M ⊆ M`. -/
@[expose] noncomputable def induce (X : Matrix ι ι ℚ) : Module.End ℤ (Cls L M) :=
  if h : X ∈ nn L L ∧ X ∈ nn M M then
    Submodule.mapQ _ _ ((X.mulVecLin.restrictScalars ℤ).restrict h.1) fun y hy => h.2 y hy
  else 0

/-- `𝔞̄` -/
@[expose] noncomputable def bar (a : Submodule ℤ (Matrix ι ι ℚ)) : Submodule ℤ (Module.End ℤ (Cls L M)) :=
  .span ℤ (induce L M '' a)

/-- `Γ(𝔞) = 1 + 𝔞̄`, for `M = 2^κ N` (Definition 35.2); see `IsNil.mem_Gam`. -/
@[expose] noncomputable def Gam (a : Submodule ℤ (Matrix ι ι ℚ)) : Subgroup (Module.End ℤ (Cls L M))ˣ :=
  .closure {g | (g : Module.End ℤ (Cls L M)) - 1 ∈ bar L M a}

/-- `Γ(𝔞)` as a subgroup of `Γ(𝔮)`. -/
@[expose]
noncomputable def Gam.sub (q a : Submodule ℤ (Matrix ι ι ℚ)) : Subgroup (Gam L M q) := (Gam L M a).subgroupOf _

open Classical in
/-- The element `1 + X̄` of `Γ(𝔮)`, for `X ∈ 𝔮`; see `IsNil.val_of`. -/
@[expose] noncomputable def Gam.of (q : Submodule ℤ (Matrix ι ι ℚ)) (X : Matrix ι ι ℚ) : Gam L M q :=
  if h : ∃ g : Gam L M q, (g.1 : Module.End ℤ (Cls L M)) = 1 + induce L M X then h.choose else 1

/-- The image of `O(L; 𝔮)` in `Γ(𝔮)`. -/
@[expose] noncomputable def Gam.image (S : Matrix ι ι ℚ) (Ω : EndStr ι) (q : Submodule ℤ (Matrix ι ι ℚ)) :
    Subgroup (Gam L M q) := .closure {γ | ∃ h ∈ OrthQ S L Ω q, γ.1.1 = induce L M h.1}

end

/-- `Γ(𝔮)` is a group of automorphisms of `L/M`. -/
@[expose] noncomputable def Gam.toAut (L M : Submodule ℤ (ι → ℚ)) (q : Submodule ℤ (Matrix ι ι ℚ)) :
    Gam L M q →* Cls L M ≃ₗ[ℤ] Cls L M :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Cls L M)).toMonoidHom.comp (Gam L M q).subtype

/-- The chain with the further terms `𝔮_(j₀+i) = 2^(i+1) 𝔯` of Proposition 35.3. -/
@[expose] def extChain (r : Submodule ℤ (Matrix ι ι ℚ)) (q : ℕ → Submodule ℤ (Matrix ι ι ℚ)) (j₀ j : ℕ) :
    Submodule ℤ (Matrix ι ι ℚ) :=
  if j < j₀ then q j else (2 : ℤ) ^ (j - j₀ + 1) • r

/-- `Γ_j = Γ(𝔮_j)` (Proposition 35.3) -/
@[expose]
noncomputable def chainLayer (L N : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (κ : ℕ) (c : ℕ → Submodule ℤ (Matrix ι ι ℚ))
    (j₀ j : ℕ) : Subgroup (Gam L ((2 : ℤ) ^ κ • N) (c 0)) :=
  Gam.sub _ _ _ (extChain (rr L N Ω) c j₀ j)

/-- Definition 35.4: `(x_t)` is a basis of `𝔯`, `ε_t ∈ {1, 2}`, and the `ε_t x_t` form a basis of `𝔮`. -/
structure Adapted {M : Type} [AddCommGroup M] (r q : Submodule ℤ M) (x : Fin D → M) (ε : Fin D → ℕ) : Prop where
  indep : LinearIndependent ℤ x
  span : Submodule.span ℤ (Set.range x) = r
  eps : ∀ t, ε t = 1 ∨ ε t = 2
  span_smul : Submodule.span ℤ (Set.range fun t => ε t • x t) = q

/-- Definition 35.4: the map `φ_(j+1)(z) = 1 + ∑ t, z_t X̄_(j,t)`. The series consists of the groups `chainLayer` and
these maps; the string `b` stands for `1 + X̄` with `X = ofBits κ x ε b`. -/
@[expose]
noncomputable def chainPhi (L M : Submodule ℤ (ι → ℚ)) (q : Submodule ℤ (Matrix ι ι ℚ)) (x : Fin D → Matrix ι ι ℚ)
    (Y : ℕ → ℕ → Matrix ι ι ℚ) (μ : List ℕ) (j : ℕ) (z : V (gens D μ j)) : Gam L M q :=
  Gam.of L M q (chainSum x Y μ.length j z)

/-- Definition 35.4, second item: for `j < j₀` the `Y j t`, `t < μ_j`, are elements of `𝔮_j` whose classes span
`𝔮_j/𝔮_(j+1)`. -/
structure IsGens {A : Type} [AddCommGroup A] (c : ℕ → Submodule ℤ A) (μ : List ℕ) (Y : ℕ → ℕ → A) : Prop where
  pos : ∀ m ∈ μ, 1 ≤ m
  mem : ∀ j < μ.length, ∀ t < μ.getD j 0, Y j t ∈ c j
  span : ∀ j < μ.length, Submodule.span ℤ {y | ∃ t < μ.getD j 0, y = Y j t} ⊔ c (j + 1) = c j

variable (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (κ : ℕ)

local notation "M" => (2 : ℤ) ^ κ • N

/-- The assertions of Proposition 35.3 (c), for `q = 𝔮₀`. The class state hides the image in the space with all basis
states, and in every register that stores those that occur. -/
structure GroupOfChain (q : Submodule ℤ (Matrix ι ι ℚ)) : Prop where
  embedding : ∃ O : Subgroup (GL ι ℚ), O = OrthQ S L Ω q ∧ Finite O ∧ IsPGroup 2 O ∧ (∀ h ∈ O, act h.1 N = N) ∧
    ∃ bar : O →* Gam L (M) q, Function.Injective bar ∧ bar.range = Gam.image L (M) S Ω q ∧
      ∀ h, Induces (quot L (M)) h.1.1 (Gam.toAut L (M) q (bar h))
  hides : ∀ r ν s sStar, ClassData L S s sStar r ν → ∀ γ,
    let Θ := theta S Ω s sStar r ν (quot L (M))
    let x := inner Θ (shift (Gam.toAut L (M) q γ) Θ)
    (γ ∈ Gam.image L (M) S Ω q → x = 1) ∧ (γ ∉ Gam.image L (M) S Ω q → x = 0)
  stored : ∀ r ν s sStar (Λ : Type) [Fintype Λ] [DecidableEq Λ] [MulAction (Cls L (M) ≃ₗ[ℤ] Cls L (M)) Λ]
    (enc : Label (Cls L (M)) r ν → Λ), ClassData L S s sStar r ν →
    Stores (.id _) (occurring (Cls L (M)) L S Ω sStar r ν) enc →
    Stab.HidesUnder (fun γ => .of fun x y => if x = Gam.toAut L (M) q γ • y then 1 else 0) (Gam.image L (M) S Ω q)
      (classState S Ω s sStar (quot L (M)) enc)

end

end QL.Pair
