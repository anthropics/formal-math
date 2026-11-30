/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Quotients
public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.Base.Tie.Gauss.Oracle
public import QLStatement.P01.Text.Three.Approx

/-! TRUSTED; no machine here. Restriction of scalars along the tower of the rings `𝓞_N` (paper 1, Section 23: 23.1,
23.2); the variety of complete flags and calls that are made (23.9). Nothing is assumed.

Here `N = 2^(k+1)`, `E = E_N`, `E' = E_(N/2)`. A lattice `M` over `𝓞` lies in `E^ι`; a basis `β` of `E^ι` over `E'`
gives the coordinates in which `Res M` is written. Every basis is allowed. -/

public section

namespace QL

open NumberField Module Matrix Real

section
variable {E' E : Type} [Field E'] [Field E] [Algebra E' E] {ι κ : Type} (β : Basis κ E' (ι → E))

/-- The matrix that maps a real vector at the place below v to its component at v. -/
@[expose] noncomputable def upAt (v : Place E) : Matrix ι κ ℝ := of fun i k => v (β k i)

end

namespace Tower

variable {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (β : Basis κ (EN k) (ι → EN (k + 1)))
  (M : HermitianLattice (EN (k + 1)) ι) (M' : HermitianLattice (EN k) κ)

/-- `θ₁ ∈ E_N`. -/
noncomputable abbrev θ₁ (k : ℕ) : EN (k + 1) := theta (k + 1) 1

/-- `v₁` and `v₂` are the two places of `E` above the place `v'` of `E'`. -/
structure Above (v₁ v₂ : Place (EN (k + 1))) (v' : Place (EN k)) : Prop where
  ne : v₁ ≠ v₂
  left : v₁.comp (algebraMap _ _) = v'
  right : v₂.comp (algebraMap _ _) = v'

/-- The metric of `M` is defined over `E`, and `M' = Res M`: the same group, with the form `h' = ½ Tr ∘ h`. -/
structure IsRes : Prop where
  mod : ∀ x, β.equivFun x ∈ M'.carrierModule ↔ x ∈ M.carrierModule
  form : ∃ G, M.metric.Over G ∧ M'.metric.Over (resGram β G)

/-- What Lemma 23.1 (e) says of the form `F` for the form `F'`. -/
structure IsLift (F' : Matrix κ κ (EN k)) (F : Matrix ι ι (EN (k + 1))) : Prop where
  value : ∀ x y, x ⬝ᵥ F *ᵥ y = liftVal β (θ₁ k) F' x y
  symm : F.IsSymm
  valued : M.HasIntegralValues F
  places : ∀ v₁ v₂ v', Above v₁ v₂ v' → ∀ c c', upAt β v₂ *ᵥ c = 0 → upAt β v₂ *ᵥ c' = 0 →
    (upAt β v₁ *ᵥ c) ⬝ᵥ F.map v₁ *ᵥ upAt β v₁ *ᵥ c' = 16 * (c ⬝ᵥ F'.map v' *ᵥ c')
  bounds : ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → (∀ v', M'.IsAtMostAt v' (c₁ • M'.metric.gram v') (F'.map v')) →
    (∀ v', M'.IsAtMostAt v' (F'.map v') (c₂ • M'.metric.gram v')) → M.IsIntegralForm F ∧
      (∀ v, M.IsAtMostAt v ((8 * c₁) • M.metric.gram v) (F.map v)) ∧
        ∀ v, M.IsAtMostAt v (F.map v) ((8 * c₂) • M.metric.gram v)

/-- What (Lemma 23.1 (b) to (e)) says of `M' = Res M`. Multiplication by `θ₁` has the matrix `mulMat β θ₁`. -/
structure ResLaws : Prop where
  /-- (b) -/
  rank : M'.rank = 2 * M.rank
  norm : ∀ x, (mean fun v' => M'.metric.squaredNormAt v' (β.equivFun x)) = mean fun v => M.metric.squaredNormAt v x
  sum : ∀ v₁ v₂ v', Above v₁ v₂ v' →
    Set.BijOn (fun c => (upAt β v₁ *ᵥ c, upAt β v₂ *ᵥ c)) (M'.fiber v') (M.fiber v₁ ×ˢ M.fiber v₂) ∧ ∀ c c',
      M'.metric.form v' c c' = 1 / 2 * M.metric.form v₁ (upAt β v₁ *ᵥ c) (upAt β v₁ *ᵥ c') +
        1 / 2 * M.metric.form v₂ (upAt β v₂ *ᵥ c) (upAt β v₂ *ᵥ c')
  acts : ∀ v₁ v₂ v', Above v₁ v₂ v' → ∀ c,
    M'.metric.normOver v' ((mulMat β (θ₁ k)).map v' *ᵥ c) = |v₁ (θ₁ k)| * M'.metric.normOver v' c
  shift : ∀ Y ≤ M'.carrierModule, Y ≠ ⊥ → M'.metric.submoduleSlope (imageUnder (mulMat β (θ₁ k)) Y) =
    M'.metric.submoduleSlope Y - log 2 / 2 ^ (k + 1)
  /-- (c) -/
  slope : M.carrierModule ≠ ⊥ → M'.slopeOfLattice = M.slopeOfLattice - log 2 / (2 * 2 ^ (k + 1))
  /-- (d) -/
  line : ∀ l : M'.Saturated, moduleRank l.1 = 1 →
    moduleRank (M.intersection (upSpan β l.span)) = 1 ∧ M'.metric.degree l.1 ≤
      M.metric.degree (M.intersection (upSpan β l.span))
  /-- (e) -/
  form : ∀ F' : Matrix κ κ (EN k), F'.IsSymm → M'.HasIntegralValues F' → IsLift β M M' F' (liftForm β (θ₁ k) F')

/-- What Lemma 23.2 says of the saturated submodule `Y` of `Res M` and the space `Z` over `E`, which is `E Y` if
`rk Y ≤ 2` and `Y_E' ∩ θ₁ Y_E'` if `rk Y = 3`; the line is `ℓ = M ∩ Z`. -/
structure IsLineFor (Y : M'.Saturated) (Z : Submodule (EN (k + 1)) (ι → EN (k + 1))) : Prop where
  low : moduleRank Y.1 ≤ 2 → Z = upSpan β Y.span
  three : moduleRank Y.1 = 3 → ∀ x, x ∈ Z ↔ β.equivFun x ∈ thetaInf β (θ₁ k) Y.span
  dim : finrank (EN (k + 1)) Z = 1
  line : moduleRank (M.intersection Z) = 1
  deg : M'.metric.submoduleSlope Y.1 ≤ M.metric.degree (M.intersection Z)

end Tower

namespace Text

variable {F : Type} [Field F] {δ : ℕ}

/-- The Hilbert function of the projective variety with the affine cone `X`. The forms of degree `m`, restricted to `X`,
are the functionals on the span of the tensors `y ⊗ ⋯ ⊗ y`, `y ∈ X`. -/
@[expose] noncomputable def hilbert {ι : Type} (X : Set (ι → F)) (m : ℕ) : ℕ :=
  finrank F (Submodule.span F ((fun y (A : Fin m → ι) => ∏ i, y (A i)) '' X))

variable (F δ) in
/-- The cone over the variety of complete flags `W_0 ⊂ W_1 ⊂ ⋯` in `F^δ`, embedded by `⨂_(g < δ) ∧^g W_g`. -/
@[expose] def flagCone : Set (Word δ (Fin.val : Fin δ → ℕ) → F) := {y | IsFlagTensor Fin.val y}

end Text

/-- Every execution that returns an output has made a call on a query with `P`, whatever the oracles answer. -/
@[expose] def Alg.Calls {S : Interface} {α : Type} (t : Alg S α) (P : S.Query → Prop) : Prop :=
  ∀ a, ¬t.Out (fun q _ => ¬P q) a

/-- The call is made to the sampling oracle, on an instance whose dimension satisfies `p`. -/
@[expose] def Text.OfDim (p : ℕ → Prop) : SamplingAndCoins.Query → Prop := Sum.elim (fun I => p I.D) ⊥

end QL
