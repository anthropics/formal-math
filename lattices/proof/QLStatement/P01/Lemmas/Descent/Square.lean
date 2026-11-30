/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Weyl
public import QLStatement.P01.Lemmas.Descent.Filtered
public import QLStatement.P01.Three.Maps

/-! TRUSTED; no machine here. Section 21 of paper 1: notions for the theorems on tensor squares that carry the mark
`PAPER`. There `0 < g < δ`, `V_m = V (m • ω δ g)`, and `V_(2m) ⊆ V_m ⊗ V_m` is `Vsq (m • ω δ g)`; forms and
functionals are written in the coordinates `x_Q`. -/

public section

/-- Definition 21.10, (21.2): `ε_α ≃ epsBound` for all `α` in `𝒜_m`. -/
@[expose] def QL.IsEps (δ g m : ℕ) (ε : QL.Shape δ → ℝ) : Prop :=
  ∀ α ∈ QL.Aset δ g m, QL.Near (ε α) (QL.epsBound δ g m α)

namespace QL.Square

open Matrix NumberField Shape

variable {δ g m : ℕ} {F : Type} [Field F]

/-- Definition 21.3: `σ_α = R_α* 𝗉_ν(α)`, with coordinates in `F`. -/
@[expose] noncomputable def Alpha.sigma {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) (F : Type) [Field F] :
    Tab (m • ω δ g) × Tab (m • ω δ g) → F := sigmaOf F α.R

/-- Theorem 21.2 (a): the component `X ∘ R* / Π` of a form `X`. -/
@[expose] noncomputable def ssComp {ν μ : Shape δ} (R : Matrix (Tab μ) (Tab ν × Tab ν) ℚ) :
    Matrix (SST ν) (SST ν) F →ₗ[F] SST μ → F where
  toFun X := (homInner R R : F)⁻¹ • (fun p => X p.1 p.2) ᵥ* (ssAdj R).map Rat.cast
  map_add' X X' := by rw [← smul_add, ← add_vecMul]; rfl
  map_smul' c X := by rw [RingHom.id_apply, smul_comm c, ← smul_vecMul c]; rfl

open scoped MatrixOrder in
/-- Convention 21.12: `‖X‖_v = min {x : ± X ≤ x T_v}`, for a symmetric form `X` and `T = T_v`. -/
@[expose] noncomputable def formNorm {ι : Type} [Fintype ι] (T X : Matrix ι ι ℝ) : ℝ :=
  sInf {x : ℝ | X ≤ x • T ∧ -X ≤ x • T}

/-- Convention 21.12: `pr_* X = ∑_(|α| < e_*) [X]_α ∘ R_α`. -/
@[expose] noncomputable def projLow (F : Type) [Field F] (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) :
    Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) F →ₗ[F] Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) F :=
  ∑ α : AlphaEven hg m with α.1.size < eStar (tg δ g), formOf (ssR F α.1.R) ∘ₗ ssComp α.1.R

variable [WeylFacts] {E : Type} [Field E] [NumberField E] (U : LatData E (Fin δ))

/-- Lemma 21.9: every `ϖ_α` is an `𝓞`-linear projection of `B = L_ν ⊗ L_ν` onto `B_(≤ α)`. -/
structure IsProj {ν : Shape δ} {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ}
    (R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ) (ϖ : 𝒜 → Matrix (SST ν × SST ν) (SST ν × SST ν) E) : Prop where
  maps : ∀ α, ∀ x ∈ tensorSpan (U.weyl ν).lat.carrierModule (U.weyl ν).lat.carrierModule,
    ϖ α *ᵥ x ∈ tensorSpan (U.weyl ν).lat.carrierModule (U.weyl ν).lat.carrierModule ⊓
      (ssFil E R α).restrictScalars (𝓞 E)
  fix : ∀ α, ∀ x ∈ tensorSpan (U.weyl ν).lat.carrierModule (U.weyl ν).lat.carrierModule ⊓
    (ssFil E R α).restrictScalars (𝓞 E), ϖ α *ᵥ x = x

end QL.Square
