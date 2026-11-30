/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Metrics
public import Mathlib.Data.Int.Log
public import PaperDetails.Common.Spans

/-! # Paper 1, Part 3: forms over the ring of integers; rounding; restriction of scalars -/

@[expose] public section

namespace QL

open NumberField Module Matrix

/-! ## Triples of forms (Definition 17.1), the metrics of rank two (Definition 17.7), bases over `ℤ` (Lemma 19.2) -/

section

variable {E : Type} [Field E] {ι : Type}

variable (E ι) in
/-- The data `(φ, G, s)` of a majorized form (Definition 17.1); `s` is its bound. -/
@[ext] structure MForm where
  φ : Matrix ι ι E
  G : Matrix ι ι E
  s : ℚ

/-- The Gram matrix of `𝔤_(r,t) = r (z₁ - t z₂)² + z₂² / r` (Definition 17.7). -/
def RankTwo.gram (r : ℚ) (t : E) : Matrix (Fin 2) (Fin 2) E := !![r, -(r * t); -(r * t), r * t ^ 2 + (r : E)⁻¹]

end

section

variable {E : Type} [Field E] [NumberField E] {ι κ : Type} [Fintype ι]

/-- The product `𝓞^♯ X`. -/
def sharpMod (X : Submodule (𝓞 E) (ι → E)) : Submodule (𝓞 E) (ι → E) :=
  Submodule.span (𝓞 E) {y | ∃ a ∈ sharp E, ∃ x ∈ X, a • x = y}

/-- The family `e` is a `ℤ`-basis of `X`. -/
abbrev IsZBasis (X : Submodule (𝓞 E) (ι → E)) (e : κ → ι → E) : Prop := IsBasis e (X.restrictScalars ℤ) ℚ

/-- The Gram matrix of `tr ∘ F` on the family `e`. -/
noncomputable def trGram (F : Matrix ι ι E) (e : κ → ι → E) : Matrix κ κ ℚ := .of fun j l => tr (e j ⬝ᵥ F *ᵥ e l)

/-- The values of `tr ∘ c` on the family `e`. -/
noncomputable def trVal (c : ι → E) (e : κ → ι → E) : κ → ℚ := fun j => tr (c ⬝ᵥ e j)

/-! ## Rounding and the least eigenvalue (Lemmas 17.4 and C.4) -/

variable {N : ℕ}

/-- The coordinates of `a`, rounded to nearest multiples of `ε`; ties are rounded up, where the paper allows both. -/
noncomputable def roundCoordinates (θ : Basis (Fin N) ℚ E) (ε : ℚ) (a : E) : E :=
  θ.equivFun.symm fun j => ε * round (θ.repr a j / ε)

/-- Lemma C.4 (b): `τ₀`, here the largest power of two that is at most half the bound `det Q / (Tr Q)^(r-1)` of Lemma
C.1 (b) for the least eigenvalue of the rational matrix `Q` of `tr ∘ T` on the `θ_j e_a`, of order `r`. The paper does
not fix `τ₀`. -/
noncomputable def eigenvalueBound [DecidableEq ι] (θ : Fin N → E) (T : Matrix ι ι E) : ℚ :=
  let Q := trGram T fun p : ι × Fin N => Pi.single p.1 (θ p.2)
  2 ^ Int.log 2 (Q.det / Q.trace ^ (Fintype.card (ι × Fin N) - 1) / 2)

end

/-! ## Restriction of scalars (Lemmas 23.1, 23.2), in a basis `β` of `E^ι` over `E'` -/

variable {E' E : Type} [Field E'] [Field E] [Algebra E' E] {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] (β : Basis κ E' (ι → E)) (θ : E)

/-- The Gram matrix of `½ Tr ∘ G` in the basis `β`. -/
noncomputable def resGram (G : Matrix ι ι E) : Matrix κ κ E' :=
  of fun k l => 1 / 2 * Algebra.trace E' E (β k ⬝ᵥ G *ᵥ β l)

/-- The matrix over `E'` of the multiplication by `a` in the basis `β`. -/
noncomputable def mulMat (a : E) : Matrix κ κ E' := of fun k l => β.equivFun (a • β l) k

/-- The span over `E` of a set that is given in the coordinates of `β`. -/
noncomputable def upSpan (Y : Set (κ → E')) : Submodule E (ι → E) :=
  Submodule.span E (β.equivFun.symm '' Y)

/-- The subspace `Y_E' ∩ θ₁ Y_E'` of Lemma 23.2. -/
noncomputable def thetaInf (S : Submodule E' (κ → E')) : Submodule E' (κ → E') :=
  S ⊓ S.map (mulMat β θ).mulVecLin

/-- The subspace over `E` that Lemma 23.2 attaches to a submodule `Y` of `Res M` with the span `S = Y_E'`: it is `E Y`
if `rk Y ≤ 2`, and `Y_E' ∩ θ₁ Y_E'` otherwise. The line `ℓ` of the lemma is its intersection with `M`. -/
noncomputable def lineSpace (S : Submodule E' (κ → E')) :
    Submodule E (ι → E) :=
  if finrank E' S ≤ 2 then upSpan β S else upSpan β (thetaInf β θ S)

variable (F' : Matrix κ κ E')

/-- The value in `E` of a form `F'` over `E'` at two vectors over `E`. -/
noncomputable def resVal (x y : ι → E) : E :=
  algebraMap E' E (β.equivFun x ⬝ᵥ F' *ᵥ β.equivFun y)

/-- The number `F(x, y)` of Lemma 23.1 (e). -/
noncomputable def liftVal (x y : ι → E) : E :=
  4 / θ ^ 2 * (θ ^ 2 * resVal β F' x y + resVal β F' (θ • x) (θ • y) +
    θ * (resVal β F' (θ • x) y + resVal β F' x (θ • y)))

/-- The matrix of the form `F` of Lemma 23.1 (e). -/
noncomputable def liftForm : Matrix ι ι E :=
  of fun i j => liftVal β θ F' (Pi.single i 1) (Pi.single j 1)

end QL
