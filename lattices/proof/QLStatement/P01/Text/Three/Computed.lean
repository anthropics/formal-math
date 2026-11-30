/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Round

/-! TRUSTED. The algorithm of Lemma D.1 of paper 1, part by part, as texts. They call the procedures of
`Text/Three/Maps`, as Approx does, and return what the lemma lists. -/

public section

namespace QL

open Matrix Shape Square Weyl
open scoped Kronecker

variable {S : Interface} {δ g m : ℕ}

/-- A shape `μ` with a form on `V_μ`. -/
abbrev ShapeForm (δ : ℕ) (R : Type) : Type := Σ μ : Shape δ, Matrix (SST μ) (SST μ) R

/-- The restriction of `F_1 ⊗ ⋯ ⊗ F_r` to `V_(μ_1 + ⋯ + μ_r)`. -/
@[expose] noncomputable def formProd {R : Type} [CommRing R] : (F : List (ShapeForm δ R)) →
    Matrix (SST (F.map (·.1)).sum) (SST (F.map (·.1)).sum) R
  | [] => 1
  | a :: F => ((ssAdd a.1 _).map Int.cast)ᵀ * (a.2 ⊗ₖ formProd F) * (ssAdd a.1 _).map Int.cast

namespace Maps

/-- What (a) lists for one `α`: the shape `λ`, `ε_α²`, the matrices of `R_α`, `F ↦ [F]_α`, `ϖ_α`; `ι_α` and `ϑ_α`. -/
structure Entry (E : Type) [Field E] (ν lam : Shape δ) where
  shape : Shape δ
  epsSq : ℚ
  R : Matrix (SST lam) (SST ν × SST ν) ℚ
  /-- the matrix of `F ↦ [F]_α` -/
  C : Matrix (SST ν × SST ν) (SST lam) ℚ
  ϖ : Matrix (SST ν × SST ν) (SST ν × SST ν) ℤ
  /-- `ι_α` and `ϑ_α` -/
  maps : ToForms E ν lam × ToForms E ν lam

noncomputable instance {k : ℕ} {ν lam : Shape δ} : Enc (Entry (EN k) ν lam) :=
  ⟨fun e => enc (enc (e.shape, e.epsSq), enc (e.R, e.C, e.ϖ), enc e.maps)⟩

variable (k : ℕ)

/-- D.1 (a). -/
@[expose] noncomputable def partA (ν : Shape δ) : Alg S (∀ α : Path ν ν, Entry (EN k) ν α.shape) := do
  let d ← pathsText ν
  let e ← Alg.step [104, 1, 1, 7] epsRootSq
  let f ← mapsText (← d.overText k id)
  return fun α => ⟨α.shape, e α, d.R α, d.C α, d.ϖ α, f α⟩

/-- D.1 (b) (i) and (ii) without `ι_0`: the entries for `𝒜_m`, the `ε_α`; `ι_α`, `ϑ_α`, `F ↦ [F]_α` for `𝒜_m⁺`;
`pr_*`. -/
@[expose] noncomputable def partB [DegreeFacts] [Part3.Apps] (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) : Alg S
    ((∀ α : Alpha hg m, Entry (EN k) (m • ω δ g) α.nu) × (Alpha hg m → ℚ) ×
      (∀ α : AlphaEven hg m, Piece (EN k) (m • ω δ g) α.1.nu) ×
      Matrix (SST (m • ω δ g) × SST (m • ω δ g)) (SST (m • ω δ g) × SST (m • ω δ g)) ℚ) := do
  let d ← alphaText hg m
  let o ← d.overText k id
  let f ← mapsText o
  let p ← d.piecesText fun α => o α.1
  let e ← Alg.step [104, 1, 3, 12] fun α => p.1 α ^ 2
  return (fun α => ⟨α.nu, e α, d.R α, d.C α, d.ϖ α, f α⟩, p)

variable {k}

/-- D.1 (c), first part. -/
@[expose] noncomputable def factorsText (F : List (ShapeForm δ (EN k))) :
    Alg S (Matrix (SST (F.map (·.1)).sum) (SST (F.map (·.1)).sum) (EN k)) := do
  let G ← flagText fun _ : Unit => (F.map (·.1)).sum
  return (← formText G fun _ γ γ' => (F.map fun a => ssVal a.1 γ ⬝ᵥ a.2 *ᵥ ssVal a.1 γ').prod) ()

/-- D.1 (c), second part. -/
@[expose] noncomputable def powersText (ν : Shape δ) (H : Matrix (Fin δ) (Fin δ) (EN k)) :
    Alg S (Matrix (SST ν) (SST ν) (EN k)) := do
  return (← restrictText (← flagText fun _ : Unit => ν) H) ()

variable (U : LatData (EN k) (Fin δ))

/-- D.1 (b) for `m = 2 j`: `ι_0` and `ψ_0`. -/
@[expose] noncomputable def partEven (hg : g ∈ Set.Ioo 0 δ) (j : ℕ) :
    Alg S (ToForms (EN k) (j • ω δ g) ((2 * j) • ω δ g) × (SST ((2 * j) • ω δ g) → EN k)) := do
  let F ← flagText fun _ : Unit => (2 * j) • ω δ g
  let F' ← flagText fun _ : Unit => j • ω δ g
  evenText U hg (F ()) (F' ())

/-- D.1 (d): `W = U ∩ {x | x ∧ ξ = 0}`, written as in Definition C.2. -/
@[expose] noncomputable def submoduleText [QCoord (EN k)] (hg : g ≤ δ) (y : SST (m • ω δ g) → EN k) :
    Alg S (List (List ℤ)) := do
  Alg.step [104, 1, 4, 8] (U.written (← underText hg y))

end Maps

end QL
