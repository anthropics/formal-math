/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Extension
public import QLStatement.P01.Lemmas.Lines

/-! TRUSTED; no machine here. Paper 1, Section 25: notions for the remarks, the example and the claims of the text. -/

public section

/-! ## The hexagonal lattice -/

namespace QL.Hex

open Matrix NumberField Shape Filter Asymptotics Real

/-- The Gram matrix of `h`. -/
@[expose] noncomputable def gram : Matrix (Fin 2) (Fin 2) ℝ := (2 / √3) • !![1, 1 / 2; 1 / 2, 1]

/-- Example 25.3: the value of `h` at `x b_1 + y b_2`. -/
theorem form_gram (x y : ℝ) : ![x, y] ⬝ᵥ gram *ᵥ ![x, y] = 2 / √3 * (x ^ 2 + x * y + y ^ 2) := by
  simp [gram, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem posDef_gram : gram.PosDef := by
  refine .of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> simp [gram]) fun x hx => ?_
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
  have : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    simp [h.1, h.2] at hx
  rw [star_trivial, form_gram]
  refine mul_pos (by positivity) ?_
  rcases this with h | h <;> nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b, sq_pos_of_ne_zero h]

/-- The lattice `U = ℤ b_1 ⊕ ℤ b_2` with the metric `h`. -/
@[expose] noncomputable def lat : HermitianLattice ℚ (Fin 2) := .free (.ofReal (fun _ => gram) fun _ => posDef_gram)

variable {R : Type} [CommRing R] {E : Type} [Field E]

/-- The tensor `x ⊗ y` in `𝒯_(2 ω_1) = U ⊗ U`. -/
@[expose] def tens (x y : Fin 2 → R) : Tab (2 • ω 2 1) → R :=
  tensorOfFamily fun i => wedge fun _ => if i.1 = 0 then x else y

/-- The vectors `b_1 ⊗ b_1`, `b_1 ⊗ b_2 + b_2 ⊗ b_1`, `b_2 ⊗ b_2`. -/
@[expose] def basis (R : Type) [CommRing R] : Fin 3 → Tab (2 • ω 2 1) → R :=
  ![tens ![1, 0] ![1, 0], tens ![1, 0] ![0, 1] + tens ![0, 1] ![1, 0], tens ![0, 1] ![0, 1]]

/-- The functional `χ`, as a vector for the standard product: it is 1 at `b_a ⊗ b_a` and `1/2` at `b_a ⊗ b_b`,
`a ≠ b`. -/
@[expose] def chi (E : Type) [Field E] : Tab (2 • ω 2 1) → E := fun A => if A.wt 0 = 1 then 1 / 2 else 1

/-- `χ(W ⊗ W) = 0`. -/
@[expose] def Isotropic {U : HermitianLattice E (Fin 2) ℂ} (W : U.Saturated) : Prop :=
  ∀ x ∈ W.1, ∀ y ∈ W.1, chi E ⬝ᵥ tens x y = 0

/-- `U'` is `U ⊗ 𝓞'`, with the metric `h` at all places. -/
structure IsExtension [NumberField E] (U' : HermitianLattice E (Fin 2) ℂ) : Prop where
  mod : U'.carrierModule = extendMod E lat.carrierModule
  gram : ∀ w, U'.metric.gram w = gram.map (↑)

/-- What Example 25.3 says of the lines of `U' = U ⊗ 𝓞'`. -/
structure Lines [NumberField E] (U' : HermitianLattice E (Fin 2) ℂ) : Prop extends IsExtension U' where
  le : ∀ W : U'.Saturated, moduleRank W.1 = 1 → U'.metric.degree W.1 ≤ -(1 / 4) * log (4 / 3)
  product : ∀ W : U'.Saturated, moduleRank W.1 = 1 → ¬Isotropic W → 2 * U'.metric.degree W.1 ≤ log (√3 / 2)
  two : {W : U'.Saturated | moduleRank W.1 = 1 ∧ Isotropic W}.encard ≤ 2
  isotropic : ∀ W : U'.Saturated, moduleRank W.1 = 1 → Isotropic W → U'.metric.degree W.1 = -(1 / 4) * log 3

end QL.Hex

/-! ## Related work on maximal slopes -/

namespace QL

open NumberField Matrix

variable {δ a b : ℕ} {R E : Type} [CommRing R] [Field E] {ι : Type} [Fintype ι]

/-- The exterior product `x ∧ y` of `x ∈ ∧^a` and `y ∈ ∧^b`, in `∧^N` for `N = a + b`. -/
@[expose] def wedgeMul (N : ℕ) (x : IndexSubset δ a → R) (y : IndexSubset δ b → R) : IndexSubset δ N → R :=
  (wedgeMat δ a b N).map Int.cast *ᵥ tensorOfTwo x y

/-- `Y ⊆ ∧² E^δ` is totally isotropic for the exterior product `∧² × ∧² → ∧⁴`. -/
@[expose] def TotIsotropic (Y : Submodule (𝓞 E) (IndexSubset δ 2 → E)) : Prop := ∀ x ∈ Y, ∀ y ∈ Y, wedgeMul 4 x y = 0

/-- `X ∧ H`, the image of `X ⊗ H` in `∧² E^δ`. -/
@[expose] def wedgePair (X H : Submodule (𝓞 E) (Fin δ → E)) : Submodule (𝓞 E) (IndexSubset δ 2 → E) :=
  Submodule.span (𝓞 E) {z | ∃ x ∈ X, ∃ y ∈ H, z = wedge ![x, y]}

variable (R ι) in
/-- The projection `e_(w_1) ⊗ ⋯ ⊗ e_(w_m) ↦ e_(w_1) ⋯ e_(w_m)` of the tensor power onto the symmetric power. -/
@[expose] def symMat [DecidableEq ι] (m : ℕ) : Matrix (Sym ι m) (Fin m → ι) R :=
  of fun s w => if Finset.univ.val.map w = s.1 then 1 else 0

theorem symMat_surjective [DecidableEq ι] (m : ℕ) : Function.Surjective (symMat R ι m).mulVec := fun y => by
  have onto (s : Sym ι m) : ∃ w : Fin m → ι, Finset.univ.val.map w = s.1 := by
    obtain ⟨⟨l⟩, rfl⟩ := s
    exact ⟨l.get, (Fin.univ_val_map _).trans (congrArg _ (List.ofFn_get l))⟩
  choose g hg using onto
  refine ⟨∑ s, y s • Pi.single (g s) 1, funext fun s => ?_⟩
  simp [mulVec_sum, mulVec_smul, symMat, hg, -Fin.univ_val_map]

open MvPolynomial

/-- The form `∑_w f_w x_(w_1) ⋯ x_(w_m)`. -/
@[expose] noncomputable def tensForm {m : ℕ} (f : (Fin m → ι) → E) : MvPolynomial ι E :=
  ∑ w, C (f w) * ∏ i, X (w i)

/-- The Plücker relations `∑ ± x_(L ∪ S) x_(T ∪ M)`, where a set `Z` of more than `g` indices is divided into `S` and
`T` in all ways. -/
@[expose] def pluckerRelations (E : Type) [Field E] (δ g : ℕ) : Set (MvPolynomial (IndexSubset δ g) E) :=
  {q | ∃ (s t : ℕ) (L Z M : Finset (Fin δ)), g < Z.card ∧
    q = ∑ S : IndexSubset δ s, ∑ T : IndexSubset δ t, ∑ W : IndexSubset δ g,
    ∑ W' : IndexSubset δ g, (shuffle S.1 T.1 Z * (shuffle L S.1 W.1 * shuffle T.1 M W'.1)) • (X W * X W')}

/-- The ideal that is generated by the forms that vanish at all decomposable vectors. -/
@[expose] noncomputable def plucker (E : Type) [Field E] (δ g : ℕ) : Ideal (MvPolynomial (IndexSubset δ g) E) :=
  .span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ x : Fin g → Fin δ → E, aeval (wedge x) p = 0}

end QL

namespace QL.HermitianLattice

open NumberField Module Matrix Real Finset Filter Topology Asymptotics Shape

section
variable {E 𝕜 ι : Type} [Field E] [RCLike 𝕜] [Fintype ι] {δ : ℕ}

/-- The metric of `M` is a form over `E` with integral values on `M`. -/
@[expose] def Integral (M : HermitianLattice E ι) : Prop := ∃ ψ, M.metric.Over ψ ∧ M.HasIntegralValues ψ

/-- `M`, of full rank, is integral, and every `𝓞`-valued functional on `M` is the product with a vector of `M`. -/
@[expose] def Unimodular (M : HermitianLattice E ι) : Prop :=
  M.Full ∧ ∃ ψ, M.metric.Over ψ ∧ M.HasIntegralValues ψ ∧ ∀ u ∈ dualModule M.carrierModule, ∃ x ∈ M.carrierModule,
    u = ψ *ᵥ x

variable [NumberField E]

/-- The symmetric power `Sym^m U` with the quotient metric. -/
@[expose] noncomputable def symPow [ProductFacts] [DecidableEq ι] (U : HermitianLattice E ι ℂ) (m : ℕ) :
    HermitianLattice E (Sym ι m) ℂ :=
  (HermitianLattice.pi fun _ : Fin m => U).pushForward (symMat E ι m) (symMat_surjective m)

variable [DegreeFacts] [AllPlaces E 𝕜] (U : HermitianLattice E (Fin δ) 𝕜)

/-- The stronger assertion of Remark 25.18, third item, for `L = L_ν(U)`: the lines have degree at most `p_U(ν)`, and
`μ_max(L) ≤ p_U(ν) + (log rk L) / 2`. Whether this bound for `μ_max` always holds is the second of the two open
questions of Remark 25.20, which asserts nothing. -/
@[expose] def Stronger {ν : Shape δ} (L : HermitianLattice E (Tab ν) 𝕜) : Prop :=
  (∀ Y : L.Saturated, QL.moduleRank Y.1 = 1 → L.metric.degree Y.1 ≤ ν.eval U.polygon) ∧
    L.muMax ≤ (ν.eval U.polygon + log L.rank / 2 : ℝ)

end

end QL.HermitianLattice

/-! ## Other bounds for lines -/

namespace QL.HermitianLattice

open NumberField Finset Real

variable {E : Type} [Field E] {δ : ℕ}

/-- The part of `A = ∧^c U` in the span of the `u_1 ∧ ⋯ ∧ u_c` with `u_r ∈ X_k(r)` and `∑ x_k(r) ∈ T`. The filtration
that `ρ` induces on `A` consists of these submodules for `T = [t, ∞)`. -/
@[expose] noncomputable def wedgeTerm {c : ℕ} (A : HermitianLattice E (IndexSubset δ c) ℂ) (φ : E →+* ℂ) (ρ : WFlag δ)
    (T : Set ℝ) : A.Saturated :=
  A.saturatedCut (Submodule.span E {y | ∃ (k : Fin c → ℕ) (u : Fin c → Fin δ → E),
    (∀ r, k r ∈ Icc 1 ρ.len ∧ u r ∈ ratPart φ (ρ.X (k r))) ∧ ∑ r, ρ.x (k r) ∈ T ∧ y = QL.wedge u})

variable [NumberField E]

/-- `Γ_(k+1) = (U ∩ X_(k+1)) / (U ∩ X_k)`. -/
@[expose] noncomputable def flagQuot (U : HermitianLattice E (Fin δ) ℂ) (φ : E →+* ℂ) (ρ : WFlag δ) (k : ℕ) :
    HermitianLattice E (Fin (Module.finrank E ((Fin δ → E) ⧸ (U.flagTerm φ ρ k).span))) ℂ :=
  U.subquotient (U.flagTerm φ ρ k) (U.flagTerm φ ρ (k + 1))

/-- The quotient of weight `t` of the filtration that `ρ` induces on `∧^c U`. -/
@[expose] noncomputable def wedgeQuot [ProductFacts] (U : HermitianLattice E (Fin δ) ℂ) (φ : E →+* ℂ) (ρ : WFlag δ)
    (c : ℕ) (t : ℝ) :
    HermitianLattice E (Fin (Module.finrank E ((IndexSubset δ c → E) ⧸ ((U.wedge c).wedgeTerm φ ρ (Set.Ioi t)).span)))
    ℂ :=
  (U.wedge c).subquotient ((U.wedge c).wedgeTerm φ ρ (Set.Ioi t)) ((U.wedge c).wedgeTerm φ ρ (Set.Ici t))

variable [DegreeFacts]

/-- `ρ` refines `ξ` by the canonical filtrations `Y` of the `Γ_k`, and the number `s x_k + μ(G)` is assigned to each
successive quotient `G` of the canonical filtration of `Γ_k`. -/
structure Refines [AllPlaces E ℂ] (U : HermitianLattice E (Fin δ) ℂ) (φ : E →+* ℂ) (ξ : WFlag δ) (s : ℝ) (ρ : WFlag δ) :
    Prop where
  defined : ∀ j, DefinedOver φ (ρ.X j)
  step : ∀ j < ρ.len, ∃ k < ξ.len, ∃ Y p, (U.flagQuot φ ξ k).IsSlopeChain Y p ∧ ∃ i < p,
    U.flagTerm φ ξ k ≤ U.flagTerm φ ρ j ∧ U.flagTerm φ ρ (j + 1) ≤ U.flagTerm φ ξ (k + 1) ∧
    imageUnder (quotientMatrix (U.flagTerm φ ξ k).span) (U.flagTerm φ ρ j).1 = (Y i).1 ∧
    imageUnder (quotientMatrix (U.flagTerm φ ξ k).span) (U.flagTerm φ ρ (j + 1)).1 = (Y (i + 1)).1 ∧
    ρ.x (j + 1) = s * ξ.x (k + 1) + ((U.flagQuot φ ξ k).subquotient (Y i) (Y (i + 1))).slopeOfLattice

end QL.HermitianLattice
