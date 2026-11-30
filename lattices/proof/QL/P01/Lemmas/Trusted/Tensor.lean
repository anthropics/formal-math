/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.WeylLattice.Text
import QL.P01.Weyl.Irreducible
import QL.P01.Weyl.Product
import QL.P01.Weyl.Dim

/-! # The statements of Section 20 as they are printed

Each theorem joins the steps of `QL/P01/Weyl` and `QL/P01/WeylLattice` that carry the same label. The vector `γ 𝗉_ν` is
`(tabRep ν).mat γ *ᵥ hw ν 𝔽`; the relation `A ⊏ B` is `A.key < B.key` (`Word.key_lt_iff`). -/

public section

namespace QL.Tensor

open Matrix NumberField

variable {δ : ℕ}

/-! ## Representations (Section 20.1) -/

/-- PAPER. After Definition 20.1: the `e_A` form a basis of `𝒯_ν` that is orthonormal for the standard inner product,
the one that the standard inner product of `ℂ^δ` induces. -/
theorem orthonormal_basis (ν : Shape δ) :
    let e (A : Tab ν) : Tab ν → ℂ := fun B => (Word.filling A).vec B
    LinearIndependent ℂ e ∧ Submodule.span ℂ (Set.range e) = ⊤ ∧ wordMat ν.len (1 : Matrix (Fin δ) (Fin δ) ℂ) = 1 ∧
      ∀ A B, star (e B) ⬝ᵥ e A = if A = B then 1 else 0 := by
  intro e
  have basis : e = Pi.basisFun ℂ (Tab ν) := by
    ext A B
    simp [e, Word.vec_filling_eq, Pi.single_apply]
  refine ⟨basis ▸ (Pi.basisFun ..).linearIndependent, basis ▸ (Pi.basisFun ..).span_eq, wordMat_one, fun A B => ?_⟩
  simp [basis, Pi.single_apply]

/-- PAPER. (20.1): `𝒯_ν[ν]` is spanned by `𝗉_ν`, and all other weights of `𝒯_ν` are smaller than `ν`. -/
theorem weights {F : Type*} [Field F] (ν : Shape δ) : (tabRep ν).weightSpace F ν = F ∙ hw ν F ∧
    ∀ σ ≠ ⇑ν, (tabRep ν).weightSpace F σ ≠ ⊥ → Dom σ ν := by
  refine ⟨le_antisymm (fun x hx => Submodule.mem_span_singleton.2 ⟨_, (eq_smul_hw hx).symm⟩)
    ((Submodule.span_singleton_le_iff_mem ..).2 isHighest_hw.mem), fun σ _ h => ?_⟩
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨A, hA⟩ := Function.ne_iff.1 h0
  obtain rfl : A.wt = σ := by_contra fun e => hA (hx A e)
  exact Tab.dom_wt A

/-- PAPER. Fact 20.2 (Irreducibility); the highest weight vector is `𝗉_ν`. -/
theorem irreducibility (F : IntermediateField ℚ ℂ) (ν : Shape δ) :
    V ν F = extQ F (V ν ℚ) ∧ (tabRep ν).IrreducibleOn (V ν F) ∧ (hw ν F ∈ V ν F ∧ (tabRep ν).IsHighest ν (hw ν F)) ∧
      ∀ Γ, DenseInLower Γ → Submodule.span F ((fun γ => (tabRep ν).mat γ *ᵥ hw ν F) '' Γ) = V ν F :=
  ⟨extQ_VW.symm, irreducibleOn_V ν, ⟨hw_mem_V, isHighest_hw⟩, fun Γ h => by
    simpa only [mat_wordRep, ← wordVal_eq_mulVec_hw] using span_wordVal_of_dense (ν := ν) h⟩

/-- PAPER. Fact 20.2 (Isotypic components), for tensor representations `X` and `Y`. The five clauses: orthogonal
complements; adjoints; the orthogonal sum; images of isotypic components; scalars. The `λ`-isotypic component is a sum
of copies of `V_λ` by its definition, and a map is a matrix (`exists_isEquivariant`). -/
theorem isotypic_components (F : IntermediateField ℚ ℂ) {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] {σ : J → Type} {σ' : J' → Type} [∀ k, Fintype (σ k)] [∀ k, DecidableEq (σ k)] [∀ k, Fintype (σ' k)]
    [∀ k, DecidableEq (σ' k)] {μ : ∀ k, σ k → Shape δ} {μ' : ∀ k, σ' k → Shape δ} {X Y} (hX : IsTensorRep μ X)
    (_hY : IsTensorRep μ' Y) :
    (∀ W ≤ extQ F X, (tensorRep μ).Invariant W → ∃ W', (tensorRep μ).Invariant W' ∧
      ∀ x, x ∈ W' ↔ x ∈ extQ F X ∧ ∀ w ∈ W, star (F.val ∘ w) ⬝ᵥ F.val ∘ x = 0) ∧
    (∀ A : Matrix _ _ F, IsEquivariant (tensorRep μ) (tensorRep μ') A →
      IsEquivariant (tensorRep μ') (tensorRep μ) (A.map F.val)ᴴ) ∧
    (⨆ lam, isotypic (tensorRep μ) (extQ F X) lam = extQ F X ∧ ∀ lam lam', lam ≠ lam' →
      ∀ x ∈ isotypic (tensorRep μ) (extQ F X) lam, ∀ y ∈ isotypic (tensorRep μ) (extQ F X) lam',
        star (F.val ∘ y) ⬝ᵥ F.val ∘ x = 0) ∧
    (∀ A : Matrix _ _ F, IsEquivariant (tensorRep μ) (tensorRep μ') A → (∀ x ∈ extQ F X, A *ᵥ x ∈ extQ F Y) → ∀ lam,
      ∀ x ∈ isotypic (tensorRep μ) (extQ F X) lam, A *ᵥ x ∈ isotypic (tensorRep μ') (extQ F Y) lam) ∧
    ∀ (lam : Shape δ) (f : V lam F →ₗ[F] V lam F), (∀ γ, IsUnit γ → ∀ x y : V lam F, y.1 = (tabRep lam).mat γ *ᵥ x.1 →
      (f y).1 = (tabRep lam).mat γ *ᵥ (f x).1) → ∃ z : F, f = z • LinearMap.id := by
  let φ : F →+* ℂ := F.val
  refine ⟨fun W _ hW => ?_, fun _ hA => hA.adjoint φ, ⟨iSup_isotypic hX, fun _ _ hne _ hx _ hy =>
    isotypic_orthogonal φ hne hx hy⟩, fun _ hA h _ x hx => hA.map_isotypic_le h ⟨x, hx, rfl⟩,
    fun _ f hf => exists_eq_smul_of_equivariant f fun γ hγ x => hf γ hγ x _ rfl⟩
  let perp : Submodule F _ :=
    { carrier := {x | ∀ w ∈ W, star (φ ∘ w) ⬝ᵥ φ ∘ x = 0}
      add_mem' := fun {x y} hx hy w hw => by
        rw [show φ ∘ (x + y) = φ ∘ x + φ ∘ y from funext fun _ => map_add .., dotProduct_add, hx w hw, hy w hw,
          add_zero]
      zero_mem' := fun _ _ => Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ φ.map_zero
      smul_mem' := fun z x hx w hw => by
        rw [show φ ∘ (z • x) = φ z • φ ∘ x from funext fun _ => map_mul .., dotProduct_smul, hx w hw, smul_zero] }
  exact ⟨extQ F X ⊓ perp, hX.polynomial.1.inf fun _ hγ _ => hW.orthogonal φ hγ, fun _ => Iff.rfl⟩

/-- PAPER. Fact 20.2 (Unitary group): `U(δ)` preserves the standard Hermitian inner products and acts irreducibly on
`V_ν(ℂ)`. -/
theorem unitary_group (ν : Shape δ) :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rep δ ι), ∀ κ ∈ unitaryGroup (Fin δ) ℂ, ∀ x y,
      star (ρ.mat κ *ᵥ y) ⬝ᵥ ρ.mat κ *ᵥ x = star y ⬝ᵥ x) ∧
    (∀ κ ∈ unitaryGroup (Fin δ) ℂ, ∀ x ∈ V ν ℂ, (tabRep ν).mat κ *ᵥ x ∈ V ν ℂ) ∧ V ν ℂ ≠ ⊥ ∧
      ∀ W ≤ V ν ℂ, (∀ κ ∈ unitaryGroup (Fin δ) ℂ, ∀ x ∈ W, (tabRep ν).mat κ *ᵥ x ∈ W) → W = ⊥ ∨ W = V ν ℂ := by
  refine ⟨fun ρ κ hκ x y => ?_, fun κ _ x => (irreducibleOn_V ν).invariant.mulVec_mem κ, (irreducibleOn_V ν).ne_bot,
    fun W hW h => eq_bot_or_eq_V_of_unitary hW (by simpa only [mat_wordRep] using h)⟩
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 (ρ.mat_mem_unitaryGroup hκ), one_mulVec]

/-- PAPER. After Fact 20.2: `𝒯_ν` is the orthogonal sum of `V_ν` and of `λ`-isotypic components with `λ < ν`. -/
theorem orthogonal_sum (F : IntermediateField ℚ ℂ) (ν : Shape δ) :
    let component : Shape δ → Submodule F (Tab ν → F) := isotypic (tabRep ν) ⊤
    V ν F ⊔ ⨆ lam < ν, component lam = ⊤ ∧ V ν F = component ν ∧
      ∀ lam lam', lam ≠ lam' → ∀ x ∈ component lam, ∀ y ∈ component lam', star (F.val ∘ y) ⬝ᵥ F.val ∘ x = 0 :=
  ⟨(isotypic_tabRep ν).2, (isotypic_tabRep ν).1.symm,
    fun _ _ hne _ hx _ hy => isotypic_orthogonal (F.val : F →+* ℂ) hne hx hy⟩

/-- PAPER. Remark 20.3 (Independence of the place), first three sentences. The columns of `γ_v` are a basis that is
orthonormal for `h_v` (there is one: `exists_frame`); the metric that `h_v` induces on the space of `ρ` has the Gram
matrix `ρ.mat (h.gram v)`. Two norms are the same if they have the same upper bounds `c`. -/
theorem independence {E 𝕜 ι κ : Type} [Field E] [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : Metric E (Fin δ) 𝕜) (v : Place E 𝕜) {γ : Matrix (Fin δ) (Fin δ) 𝕜} (hγ : γᴴ * h.gram v * γ = 1) (ρ : Rep δ ι)
    (ρ' : Rep δ κ) :
    (∀ A : Matrix κ ι 𝕜, IsEquivariant ρ ρ' A → A * ρ.mat γ = ρ'.mat γ * A) ∧
    (∀ x y, star (ρ.mat γ *ᵥ y) ⬝ᵥ ρ.mat (h.gram v) *ᵥ ρ.mat γ *ᵥ x = star y ⬝ᵥ x) ∧
    (∀ X Y : Submodule 𝕜 (ι → 𝕜), ρ.Invariant X → ρ.Invariant Y →
      ((∀ x ∈ X, ∀ y ∈ Y, star y ⬝ᵥ x = 0) ↔ ∀ x ∈ X, ∀ y ∈ Y, star y ⬝ᵥ ρ.mat (h.gram v) *ᵥ x = 0)) ∧
    ∀ (X : Submodule 𝕜 (ι → 𝕜)) (A : Matrix κ ι 𝕜), ρ.Invariant X → IsEquivariant ρ ρ' A → ∀ c : ℝ,
      (∀ x ∈ X, √(RCLike.re (star (A *ᵥ x) ⬝ᵥ A *ᵥ x)) ≤ c * √(RCLike.re (star x ⬝ᵥ x))) ↔
        ∀ x ∈ X, √(RCLike.re (star (A *ᵥ x) ⬝ᵥ ρ'.mat (h.gram v) *ᵥ A *ᵥ x)) ≤
          c * √(RCLike.re (star x ⬝ᵥ ρ.mat (h.gram v) *ᵥ x)) :=
  ⟨fun _ hA => hA γ (isUnit_of_frame hγ), ρ.form_mat_mulVec hγ,
    fun _ _ hX hY => (hX.orthogonal_iff hY (h.posDef v)).symm,
    fun _ _ hX hA c => (hA.forall_form_iff hX (h.posDef v) fun a b => √(RCLike.re a) ≤ c * √(RCLike.re b)).symm⟩

/-- PAPER. Remark 20.3, last sentence: at a real place, in a basis that is orthonormal for `h_v` (the columns of `g`, so
that `𝒯_ν(g) y` has the coordinates `y`), the unit flag vectors are the `z γ 𝗉_ν` with `γ ∈ U(δ)` and `|z| = 1`. -/
theorem unitFlags {E : Type} [Field E] (h : Metric E (Fin δ)) (v : Place E) {g : Matrix (Fin δ) (Fin δ) ℝ}
    (hg : gᵀ * h.gram v * g = 1) (ν : Shape δ) (p : Tab ν → ℂ) : IsUnitFlag ν.len (h.gram v) p ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ γ ∈ unitaryGroup (Fin δ) ℂ,
        p = (tabRep ν).mat (g.map (↑)) *ᵥ (z • (tabRep ν).mat γ *ᵥ hw ν ℂ) := by
  simp only [isUnitFlag_iff (g := g) hg, wordVal_eq_mulVec_hw, mat_wordRep, wordMat_mul, mulVec_smul, mulVec_mulVec]
  rfl

/-! ## Weak Weyl filtrations (Section 20.2) -/

/-- PAPER. After Definition 20.4: the projection `pr_ν` is a natural transformation over `ℚ` (a shape fixes the rank
`δ`); it need not preserve the lattices (`exists_not_mapsTo_pr`). -/
theorem natural_pr (ν : Shape δ) (γ : Matrix (Fin δ) (Fin δ) ℚ) : pr ν * wordMat ν.len γ = wordMat ν.len γ * pr ν := by
  simpa only [mat_wordRep] using (isEquivariant_pr ν).mul_mat γ

/-- PAPER. In Definition 20.5: the index set is finite; this follows from (Decomposition). -/
theorem finite_of_isWeylFil {ι τ 𝒜 : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [LinearOrder 𝒜]
    {d : τ → ℕ} {ρ : Rep δ ι} {e : Word δ d ≃ ι} {X : Submodule ℚ (ι → ℚ)} {lam : 𝒜 → Shape δ}
    {R : ∀ α, Matrix (Tab (lam α)) ι ℚ} {π : ∀ α, Matrix (Tab (lam α)) ι ℤ} (h : IsWeylFil ρ e X lam R π) :
    Finite 𝒜 := by
  choose x hx using fun α => (h.existsUnique (Pi.single α (hw _ ℚ)) fun β => by
    obtain rfl | hβ := eq_or_ne β α
    · simpa using hw_mem_V
    · simp [hβ]).exists
  refine (LinearIndependent.of_pairwise_dual_eq_zero_one x (fun α => .proj (top _) ∘ₗ (R α).mulVecLin)
    (fun α β hne => ?_) fun α => ?_).finite
  · simp [(hx β).2 α, hne]
  · simp [(hx α).2 α, hw]

/-- PAPER. After (20.3), last sentence: `‖R_α‖` for the standard inner products is also the norm at every place, for the
metrics that `h` induces. The lattice `B` is `𝒯(U) ∩ X(E)`, with the basis of `𝒯` indexed through `e`. -/
theorem mapNorm_eq {E 𝕜 ι τ 𝒜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype τ]
    [DecidableEq τ] [LinearOrder 𝒜] {d : τ → ℕ} {ρ : Rep δ ι} {e : Word δ d ≃ ι} {X : Submodule ℚ (ι → ℚ)}
    {lam : 𝒜 → Shape δ} {R : ∀ α, Matrix (Tab (lam α)) ι ℚ} {π : ∀ α, Matrix (Tab (lam α)) ι ℤ}
    (h : IsWeylFil ρ e X lam R π) (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] {B : HermitianLattice E ι 𝕜}
    (mod : ∀ x, x ∈ B.carrierModule ↔ x ∘ e ∈ (U.word d).carrierModule ∧ x ∈ extQ E X)
    (metric : ∀ v, (B.metric.gram v).submatrix e e = (U.word d).metric.gram v) (α : 𝒜) (v : Place E 𝕜) :
    B.operatorNorm ((R α).map Rat.cast) (weylLattice (lam α) U).metric v = stdNorm X (R α) := by
  have cut : B.carrierModule = ((U.word d).reindex e).intersection (extQ E X) :=
    Submodule.ext fun x => (mod x).trans (and_congr_left' (HermitianLattice.mem_reindex _).symm)
  have span : B.span = extQ E X := by
    rw [HermitianLattice.span, cut, HermitianLattice.span_intersection, HermitianLattice.Full.span_eq, top_inf_eq]
  rw [weylLattice_h, ← Metric.rep_wordRep]
  refine HermitianLattice.mapNorm_eq_stdNorm (Metric.ext (funext fun w => ?_)) h.invariant span (h.hom α).1 v
  calc B.metric.gram w = ((U.word d).metric.gram w).submatrix e.symm e.symm := by simp [← metric]
    _ = _ := congrArg (·.gram w) (U.metric.rep_wordRep d ▸ U.metric.reindex_rep h.reindex)

section Decomp

variable {𝒜 : Type} [LinearOrder 𝒜] {ν ν' : Shape δ} {lam : 𝒜 → Shape δ}
  {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℚ} {π : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℤ}

/-- PAPER. In Proposition 20.6: the index set is finite; this follows from `R_α ≠ 0` and (i). -/
theorem finite_of_decompHyp (h : DecompHyp ν ν' lam R π) : Finite 𝒜 :=
  Set.finite_univ_iff.1 <| (Submodule.finite_ne_bot_of_iSupIndep (h.iSupIndep_piece (F := ℚ))).subset fun α _ e =>
    (irreducibleOn_V (F := ℚ) (lam α)).ne_bot (by rw [← h.map_piece α, e, Submodule.map_bot])

/-- PAPER. Proposition 20.6, item (b): `X` is the orthogonal sum of the spaces `I_α`, and `X_(≤ α)` is the direct sum of
the `I_α'` with `α' ≤ α`. -/
theorem decomp_sum [Fintype 𝒜] (h : DecompHyp ν ν' lam R π) :
    (⨆ α, piece ℚ R α = VV ν ν' ℚ ∧ ∀ α α', α ≠ α' → ∀ x ∈ piece ℚ R α, ∀ y ∈ piece ℚ R α', x ⬝ᵥ y = 0) ∧
      iSupIndep (piece ℚ R) ∧ ∀ α, filLE (VV ν ν' ℚ) R α = ⨆ α' ≤ α, piece ℚ R α' :=
  ⟨⟨h.iSup_piece, fun _ _ hne _ hx _ hy => h.orthogonal hne hx hy⟩, h.iSupIndep_piece, h.filLE_eq⟩

/-- PAPER. Proposition 20.6 (c); `U` is the lattice of Section 20.1. -/
theorem decomp_norm (h : DecompHyp ν ν' lam R π) {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜]
    (U : HermitianLattice E (Fin δ) 𝕜) (α : 𝒜) :
    0 < pieceNorm R α ∧
    (∀ x ∈ piece ℚ R α, √((R α *ᵥ x) ⬝ᵥ R α *ᵥ x : ℚ) = √(pieceNorm R α) * √(x ⬝ᵥ x : ℚ)) ∧
    (∀ α' ≠ α, ∀ x ∈ piece ℚ R α', R α *ᵥ x = 0) ∧
    ∀ v : Place E 𝕜, let T := (U.metric.word ν.len).kron (U.metric.word ν'.len)
      (∀ α' ≠ α, ∀ x ∈ piece 𝕜 R α, ∀ y ∈ piece 𝕜 R α', T.form v x y = 0) ∧ ∀ x ∈ piece 𝕜 R α,
        (U.metric.word (lam α).len).normOver v ((R α).map Rat.cast *ᵥ x) = √(pieceNorm R α) * T.normOver v x := by
  refine ⟨h.pieceNorm_pos α, fun x hx => ?_, fun _ hne _ hx => h.mulVec_eq_zero hne.symm hx,
    fun v => ⟨fun _ hne _ hx _ hy => ?_, fun _ => h.normR_mulVec U.metric v⟩⟩
  · rw [← Real.sqrt_mul (Rat.cast_pos.2 (h.pieceNorm_pos α)).le, ← Rat.cast_mul]
    exact congrArg (fun q : ℚ => √q) (h.mulVec_dotProduct_mulVec x hx)
  · rw [← U.metric.rep_wordRep, ← U.metric.rep_wordRep, ← U.metric.rep_kron]
    exact h.form_eq_zero (U.metric.posDef v) hne.symm hx hy

end Decomp

/-! ## Semistandard tableaux (Section 20.3) -/

/-- PAPER. After Definition 20.7: on the column-increasing tableaux of a given shape and weight the relation `⊏` is a
strict total order that refines `⪯`, that is, `A ⪯ B` and `A ≠ B` imply `A ⊏ B`. -/
theorem strictTotal (ν : Shape δ) (σ : Fin δ → ℕ) :
    IsStrictTotalOrder {A : Tab ν // A.wt = σ} (fun A B => A.1.key < B.1.key) ∧
      ∀ A B : {A : Tab ν // A.wt = σ}, A.1.Prec B.1 → A ≠ B → A.1.key < B.1.key := by
  have inj {A B : {A : Tab ν // A.wt = σ}} (e : A.1.key = B.1.key) : A = B := Subtype.ext (Word.key_injective e)
  exact ⟨{ trichotomous := fun _ _ h h' => inj ((not_lt.1 h').antisymm (not_lt.1 h))
           irrefl := fun _ => lt_irrefl _
           trans := fun _ _ _ => lt_trans }, fun _ _ h hne => h.key_le.lt_of_ne (mt inj hne)⟩

/-- PAPER. Lemma 20.10, item (a): `b_Q` lies in `V_ν`, has weight `σ(Q)`, and is the sum of `e_Q` and of an integral
linear combination of tensors `e_A` with `A ≻ Q`. -/
theorem standard_tri {ν : Shape δ} (Q : SST ν) :
    (fun A => (bVec Q.1 A : ℚ)) ∈ V ν ℚ ∧ (fun A => (bVec Q.1 A : ℚ)) ∈ (tabRep ν).weightSpace ℚ Q.1.wt ∧
      ∃ z : Tab ν → ℤ, bVec Q.1 = Pi.single Q.1 1 + ∑ A ∈ {A | Q.1.Prec A ∧ A ≠ Q.1}.toFinite.toFinset,
        z A • Pi.single A 1 := by
  refine ⟨bVec_mem_VW Q.1, fun A hA => Int.cast_eq_zero.2 (by_contra fun h => hA (wt_eq_of_bVec_ne_zero h)),
    bVec Q.1, funext fun A => ?_⟩
  obtain rfl | hne := eq_or_ne A Q.1
  · simp +contextual [bVec_self Q.2, Finset.sum_apply, Pi.single_apply]
  · by_cases h0 : bVec Q.1 A = 0
    · simp [Finset.sum_apply, Pi.single_apply, hne, h0]
    · simp [Finset.sum_apply, Pi.single_apply, hne, prec_of_bVec_ne_zero Q.2 h0]

/-- PAPER. Lemma 20.10, item (b). The `e_a` are the standard basis vectors, so that `U = ⨁ 𝔞_a e_a` is
`HermitianLattice.ofIdeals 𝔞 h`; for another pseudo-basis see `IsPseudoBasis.weylLattice`. -/
theorem standard_coord {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] (ν : Shape δ) {𝔞 : Fin δ → FractionalIdealOf E}
    (h𝔞 : ∀ a, 𝔞 a ≠ 0) (h : Metric E (Fin δ) 𝕜) :
    ((LinearIndependent ℚ fun (Q : SST ν) A => (bVec Q.1 A : ℚ)) ∧
      Submodule.span ℚ (Set.range fun (Q : SST ν) A => (bVec Q.1 A : ℚ)) = V ν ℚ) ∧
    (IsPseudoBasis (weylLattice ν (.ofIdeals 𝔞 h)).carrierModule (fun Q : SST ν => idealPow 𝔞 Q.1.wt)
      fun Q A => (bVec Q.1 A : E)) ∧
    ∀ x ∈ V ν E, (∀ y ∈ V ν E, (∀ Q : SST ν, x Q.1 = y Q.1) → x = y) ∧
      (x ∈ (weylLattice ν (.ofIdeals 𝔞 h)).carrierModule ↔ ∀ Q : SST ν, x Q.1 ∈ idealPow 𝔞 Q.1.wt) :=
  ⟨⟨linearIndependent_bVec, span_bVec⟩, isPseudoBasis_bVec h𝔞,
    fun _ hx => ⟨fun _ => SsCoord.eq_of_coord_eq hx, mem_weylLattice_ofIdeals h𝔞 hx⟩⟩

/-! ## Pieri maps (Section 20.4) -/

/-- PAPER. In Definition 20.11: the `a ∈ S` with `μ_a = i - 1` are the first `s_i` of the indices `h_i + 1, …, h_(i-1)`,
where `h_0 = δ`; in particular `μ'` has the column lengths `h_i + s_i`. Indices run from 0, and `j = i - 1`. -/
theorem pieri_indices {c : ℕ} {μ μ' : Shape δ} {S : IndexSubset δ c} (h : ⇑μ' = ⇑μ + indicatorVector S.1)
    (j : Fin (μ.cols + 1)) :
    (∀ a, a ∈ S.1 ∧ μ a = j ↔ μ.colLen j ≤ a ∧ a.1 < μ.colLen j + pieriLen μ S.1 j) ∧
      (μ.colLen j + pieriLen μ S.1 j ≤ if j.1 = 0 then δ else μ.colLen (j - 1)) ∧
      μ'.colLen j = μ.colLen j + pieriLen μ S.1 j ∧ μ'.cols ≤ μ.cols + 1 :=
  ⟨(mem_pieri_iff h j).1, (mem_pieri_iff h j).2, colLen_eq_add_pieriLen h j, cols_le_of_eq_add_eps h⟩

/-- PAPER. In Definition 20.11: `W_(μ,S)` is an equivariant map from `V_μ ⊗ ∧^c` to `V_μ'` with
`W_(μ,S)(𝗉_μ ⊗ e_S) = 𝗉_μ'`. -/
theorem pieri_normalized {c : ℕ} {μ μ' : Shape δ} {S : IndexSubset δ c} (h : ⇑μ' = ⇑μ + indicatorVector S.1) :
    pieriW μ μ' S ∈ HomTo (colPairRep μ c) (VCol μ c ℚ) μ' ∧
      pieriW μ μ' S *ᵥ tensorOfTwo (hw μ ℚ) (Pi.single S 1) = hw μ' ℚ := ⟨pieriW_mem h, pieriW_mulVec_hw h⟩

/-- PAPER. Lemma 20.12, item (a): `π_(μ,S)(𝗉_μ ⊗ e_S) = 𝗉_μ'`, for a suitable sign of `π_(μ,S)`. -/
theorem pieri_sign {c : ℕ} {μ μ' : Shape δ} {S : IndexSubset δ c} (h : ⇑μ' = ⇑μ + indicatorVector S.1) :
    (pieriMap μ μ' S = pieriRaw μ μ' S ∨ pieriMap μ μ' S = -pieriRaw μ μ' S) ∧
      pieriMap μ μ' S *ᵥ tensorOfTwo (hw μ ℤ) (Pi.single S 1) = hw μ' ℤ :=
  ⟨(pieriRaw_top h).imp (fun e => by rw [pieriMap, e, one_smul]) fun e => by rw [pieriMap, e, neg_one_smul],
    pieriMap_mulVec_hw h⟩

/-! ## The filtration of a tensor product (Section 20.5) -/

/-- PAPER. In Definition 20.14, third item: `A A'* = ⟨A, A'⟩ 1` defines an inner product on `𝓜_λ`. -/
theorem inner_product (ν ν' lam : Shape δ) :
    (∀ A ∈ PairHom ν ν' lam, ∀ A' ∈ PairHom ν ν' lam, A * A'ᵀ = homInner A A' • pr lam) ∧
      ∃ B : LinearMap.BilinForm ℚ (PairHom ν ν' lam), (∀ A A', B A A' = homInner A.1 A'.1) ∧ B.IsSymm ∧
        ∀ A ≠ 0, 0 < B A A := by
  let row : PairHom ν ν' lam →ₗ[ℚ] _ → ℚ := LinearMap.proj (top lam) ∘ₗ (PairHom ν ν' lam).subtype
  exact ⟨fun _ hA _ => HomTo.mul_transpose hA, (dotProductBilin ℚ ℚ).compl₁₂ row row, fun _ _ => rfl,
    ⟨fun _ _ => dotProduct_comm _ _⟩, fun A h0 => HomTo.homInner_self_pos A.2 fun e => h0 (Subtype.ext e)⟩

section Paths

variable {ν ν' : Shape δ}

/-- PAPER. Lemma 20.15, item (a): the `R̃_P'` with `λ(P') = λ` form a basis of `𝓜_λ`, and those with `P' ⊏ P` form a
basis of `𝓜_(⊏P)`. -/
theorem pathmaps_basis (_h : ν' ≠ 0) (α : Path ν ν') :
    let R (β : Path ν ν') := pathTilde ν α.shape β.tab
    let all := {β : Path ν ν' | β.shape = α.shape}
    let below := {β ∈ all | β.tab.key < α.tab.key}
    (LinearIndepOn ℚ R all ∧ Submodule.span ℚ (R '' all) = PairHom ν ν' α.shape) ∧
      LinearIndepOn ℚ R below ∧ Submodule.span ℚ (R '' below) = homBelow ν α.shape α.tab :=
  have indep := linearIndependent_pathTilde ν ν' α.shape
  ⟨⟨indep, span_pathTilde ..⟩, LinearIndepOn.mono indep fun _ => And.left, span_pathTilde_below α⟩

/-- PAPER. Lemma 20.15, item (b): `R_α` is the only `A ∈ 𝓜_λ` that is orthogonal to `𝓜_(⊏P)` and has `τ_A(b_P) = 1` and
`τ_A(b_Q) = 0` for all semistandard `Q ⊐ P` of weight `λ - ν`. -/
theorem pathmaps_unique (_h : ν' ≠ 0) (α : Path ν ν') :
    {A ∈ PairHom ν ν' α.shape | (∀ B ∈ homBelow ν α.shape α.tab, homInner A B = 0) ∧ tauB A α.tab = 1 ∧
      ∀ Q : SST ν', ⇑ν + Q.1.wt = α.shape → α.tab.key < Q.1.key → tauB A Q.1 = 0} = {α.R} :=
  Set.ext fun _ => (α.eq_R_iff.trans (and_congr_right' (and_congr_right' (and_congr_right'
    ⟨fun h (Q : SST ν') hw => h Q.1 Q.2 (add_left_cancel hw),
      fun h Q hQ hw => h ⟨Q, hQ⟩ (congrArg (⇑ν + ·) hw)⟩)))).symm

/-- PAPER. Lemma 20.15, item (c): `⟨R_α, R_α⟩ ≤ Π(P)`. -/
theorem pathmaps_norm (_h : ν' ≠ 0) (α : Path ν ν') : homInner α.R α.R ≤ ν.pathNorm α.tab := α.homInner_R_le

/-- PAPER. Theorem 20.16, first sentence: the triples of Definition 20.14 satisfy the hypotheses of Proposition 20.6,
and hence form a weak Weyl filtration of `V_ν ⊗ V_ν'`. -/
theorem product (ν : Shape δ) (_h : ν' ≠ 0) : DecompHyp ν ν' Path.shape Path.R Path.π ∧
    IsWeylFil (pairRep ν ν') (Word.sumEquiv ν.len ν'.len) (VV ν ν' ℚ) Path.shape Path.R Path.π :=
  ⟨decompHyp_path ν ν', isWeylFil_path ν ν'⟩

/-- PAPER. Theorem 20.16, item (a), Shapes. -/
theorem product_shapes (ν : Shape δ) (_h : ν' ≠ 0) :
    (∀ α : Path ν ν', α.shape ≤ ν + ν' ∧ α.shape.cols ≤ ν.cols + ν'.cols) ∧ Fintype.card (Path ν ν') ≤ dimV ν' :=
  ⟨fun α => ⟨α.shape_le, α.cols_shape_le⟩, Path.card_le ν ν'⟩

/-- PAPER. Theorem 20.16, item (b), Norms: `‖R_α‖² = Π_α ≤ Π(α)` and `‖R_α‖² ≤ 𝖽(ν)`. -/
theorem product_norms (_h : ν' ≠ 0) (α : Path ν ν') : stdNorm (VV ν ν' ℚ) α.R ^ 2 = pieceNorm Path.R α ∧
    pieceNorm Path.R α ≤ ν.pathNorm α.tab ∧ stdNorm (VV ν ν' ℚ) α.R ^ 2 ≤ ν.ddProd :=
  have norm_sq : stdNorm (VV ν ν' ℚ) α.R ^ 2 = pieceNorm Path.R α :=
    (congrArg (· ^ 2) ((decompHyp_path ν ν').stdNorm_eq α)).trans
      (Real.sq_sqrt (Rat.cast_pos.2 ((decompHyp_path ν ν').pieceNorm_pos α)).le)
  ⟨norm_sq, α.pieceNorm_le, norm_sq.trans_le (mod_cast α.pieceNorm_le_ddProd)⟩

/-- PAPER. Section 20, first sentence: for a fixed `δ` the number `𝖽(ν)` is bounded by a polynomial in the number `ν_1`
of columns. -/
theorem ddProd_le_polynomial (δ : ℕ) : ∃ p : Polynomial ℤ, ∀ ν : Shape δ, ν.ddProd ≤ p.eval (ν.cols : ℤ) :=
  ⟨(.X + .C (δ - 1 : ℤ)) ^ (δ * (δ - 1) / 2), fun ν => by simpa [add_sub_assoc] using ν.ddProd_le⟩

end Paths

end QL.Tensor
