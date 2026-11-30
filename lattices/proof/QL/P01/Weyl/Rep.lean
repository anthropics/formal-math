/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Filtration
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Tensor.Family
public import QL.LinAlg.Field.Proj
import Mathlib.Algebra.MvPolynomial.Funext
import QL.LinAlg.Tensor.Shuffle

/-! # Polynomial representations of `GL_δ` in coordinates, over `ℤ`, over `ℚ` and over fields

A `Rep δ ι` is a space with an orthonormal basis of weight vectors, indexed by `ι`, on which matrices over any
commutative ring act by matrices whose entries are integer polynomials. The tensor products of exterior powers are of
this kind. -/

public section

namespace QL

/-! ## Representations (Definition 20.1, Definition 20.4, Fact 20.2) -/

section Rep

open Matrix MvPolynomial

open scoped Kronecker

variable {δ : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] {F : Type*} [Field F]
  {ι κ ι' κ' τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι']
  [Fintype κ'] [DecidableEq κ'] [Fintype τ] [DecidableEq τ]

theorem genMat_map_eval₂Hom (f : R →+* R') (γ : Matrix (Fin δ) (Fin δ) R') :
    (genMat δ R).map (eval₂Hom f fun p => γ p.1 p.2) = γ := mvPolynomialX_map_eval₂ f γ

section Ev

variable {p q : ℕ}

/-- The value of a polynomial at a matrix. -/
@[expose] def ev (u : Matrix (Fin p) (Fin q) R) : MvPolynomial (Fin p × Fin q) R →+* R := eval fun x => u x.1 x.2

@[simp] theorem ev_C (u : Matrix (Fin p) (Fin q) R) (c : R) : ev u (C c) = c := eval_C _

theorem map_ev (u : Matrix (Fin p) (Fin q) R) : (mvPolynomialX _ _ R).map (ev u) = u := mvPolynomialX_map_eval₂ _ u

theorem funext_ev [Infinite F] {P Q : MvPolynomial (Fin p × Fin q) F} (h : ∀ u, ev u P = ev u Q) : P = Q :=
  MvPolynomial.funext fun x => h (of fun i j => x (i, j))

end Ev

theorem isUnit_genMat_map_eval {z : Fin δ × Fin δ → F} (h : eval z (genMat δ F).det ≠ 0) :
    IsUnit ((genMat δ F).map (eval z)) := by
  rw [RingHom.map_det] at h
  exact (isUnit_iff_isUnit_det _).2 h.isUnit

/-- Two polynomials that agree at all points where a polynomial `Q ≠ 0` does not vanish are equal. -/
theorem eq_of_eval_eq_of_ne_zero [Infinite F] {σ : Type*} {P P' Q : MvPolynomial σ F} (hQ : Q ≠ 0)
    (h : ∀ z, eval z Q ≠ 0 → eval z P = eval z P') : P = P' :=
  mul_right_cancel₀ hQ <| MvPolynomial.funext fun z => by
    rw [map_mul, map_mul]
    by_cases hz : eval z Q = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [h z hz]

omit [DecidableEq ι] in
/-- If `W` contains the vectors of the values of the `P i` at the points of `S`, then also the vector of the `L (P i)`,
for a linear form `L` that annihilates the polynomials that vanish on `S`. -/
theorem linear_mem_of_forall_eval_mem {σ : Type*} (W : Submodule F (ι → F)) (P : ι → MvPolynomial σ F)
    {S : Set (σ → F)} (h : ∀ z ∈ S, (fun i => eval z (P i)) ∈ W) {L : MvPolynomial σ F →ₗ[F] F}
    (hL : ∀ Q, (∀ z ∈ S, eval z Q = 0) → L Q = 0) : (fun i => L (P i)) ∈ W := by
  classical
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun φ hφ => ?_
  have e (L : MvPolynomial σ F →ₗ[F] F) :
      φ (fun i => L (P i)) = L (∑ i, φ (fun j => if i = j then 1 else 0) • P i) := by
    rw [φ.pi_apply_eq_sum_univ]
    simp [mul_comm]
  refine (e L).trans (hL _ fun z hz => ?_)
  exact (e (aeval z).toLinearMap).symm.trans ((Submodule.mem_dualAnnihilator φ).1 hφ _ (h z hz))

/-- If `W` contains the vectors of the values of the `P i` at all points where a polynomial `Q ≠ 0` does not vanish,
then also the vector of the `L (P i)`, for every linear form `L`. -/
theorem linear_mem_of_eval_mem {ι : Type} [Fintype ι] [Infinite F] {σ : Type*} (W : Submodule F (ι → F))
    (P : ι → MvPolynomial σ F) {Q : MvPolynomial σ F} (hQ : Q ≠ 0) (h : ∀ z, eval z Q ≠ 0 → (fun i => eval z (P i)) ∈ W)
    (L : MvPolynomial σ F →ₗ[F] F) : (fun i => L (P i)) ∈ W :=
  linear_mem_of_forall_eval_mem W P (S := {z | eval z Q ≠ 0}) h fun P' hP' => by
    rw [eq_of_eval_eq_of_ne_zero (P' := 0) hQ hP', map_zero]

omit [DecidableEq ι] in
/-- If the vectors of the values of polynomials `P i` lie in `W` at all points where a polynomial `Q ≠ 0` does not
vanish, then the vectors of their coefficients lie in `W`. -/
theorem coeff_mem_of_eval_mem [Infinite F] {σ : Type*} (W : Submodule F (ι → F)) (P : ι → MvPolynomial σ F)
    {Q : MvPolynomial σ F} (hQ : Q ≠ 0) (h : ∀ z, eval z Q ≠ 0 → (fun i => eval z (P i)) ∈ W) (m : σ →₀ ℕ) :
    (fun i => (P i).coeff m) ∈ W := linear_mem_of_eval_mem W P hQ h (lcoeff F m)

private theorem prod_X_ne_zero : (∏ a, X a : MvPolynomial (Fin δ) F) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => X_ne_zero a

private theorem ne_zero_of_eval_prod_X {z : Fin δ → F} (h : eval z (∏ a, X a) ≠ 0) (a : Fin δ) : z a ≠ 0 := by
  rw [map_prod, Finset.prod_ne_zero_iff] at h
  simpa using h a

private theorem eval_monomial_symm (z : Fin δ → F) (σ : Fin δ → ℕ) (c : F) :
    eval z (monomial (Finsupp.equivFunOnFinite.symm σ) c) = c * ∏ a, z a ^ σ a := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

/-- Different weights are different characters of the torus. -/
theorem eq_of_prod_pow_eq [Infinite F] {σ σ' : Fin δ → ℕ}
    (h : ∀ z : Fin δ → F, (∀ a, z a ≠ 0) → ∏ a, z a ^ σ a = ∏ a, z a ^ σ' a) : σ = σ' :=
  Finsupp.equivFunOnFinite.symm.injective <| monomial_left_injective (one_ne_zero' F) <|
    eq_of_eval_eq_of_ne_zero prod_X_ne_zero fun z hz => by
      simp only [eval_monomial_symm, h z (ne_zero_of_eval_prod_X hz)]

namespace Rep

variable (ρ : Rep δ ι) (ρ' : Rep δ κ)

theorem mat_conjTranspose [StarRing R] (γ : Matrix (Fin δ) (Fin δ) R) : ρ.mat γᴴ = (ρ.mat γ)ᴴ := by
  rw [show γᴴ = γᵀ.map (starRingEnd R) from rfl, mat_map, mat_transpose]
  rfl

theorem isUnit_mat {γ : Matrix (Fin δ) (Fin δ) R} (h : IsUnit γ) : IsUnit (ρ.mat γ) :=
  let ⟨B, hB⟩ := h.exists_right_inv
  .of_mul_eq_one (ρ.mat B) (by rw [← mat_mul, hB, mat_one])

theorem mat_kron (γ : Matrix (Fin δ) (Fin δ) R) : (ρ.kron ρ').mat γ = ρ.mat γ ⊗ₖ ρ'.mat γ := kron_map ρ ρ' γ

/-- PAPER. Definition 20.1: weights are taken with respect to the torus of diagonal matrices. -/
theorem mem_weightSpace_iff [Infinite F] {σ : Fin δ → ℕ} {x : ι → F} : x ∈ ρ.weightSpace F σ ↔
    ∀ z : Fin δ → F, (∀ a, z a ≠ 0) → ρ.mat (diagonal z) *ᵥ x = (∏ a, z a ^ σ a) • x := by
  simp only [mat_diagonal, funext_iff, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_eq_mul_right_iff]
  refine ⟨fun h z _ i => ?_, fun h i hi => by_contra fun h0 => hi ?_⟩
  · exact (em (ρ.wt i = σ)).imp (fun e => by rw [e]) (h i)
  · exact eq_of_prod_pow_eq fun z hz => (h z hz i).resolve_right h0

variable {ρ ρ'}

theorem Reindex.mat {e : ι ≃ κ} (h : ρ.Reindex ρ' e) (γ : Matrix (Fin δ) (Fin δ) R) (i j : ι) :
    ρ'.mat γ (e i) (e j) = ρ.mat γ i j := congrArg (evalAt γ) (h.coef i j)

theorem Reindex.mat_eq {e : ι ≃ κ} (h : ρ.Reindex ρ' e) (γ : Matrix (Fin δ) (Fin δ) R) :
    ρ.mat γ = (ρ'.mat γ).submatrix e e := Matrix.ext fun i j => (h.mat γ i j).symm

theorem Reindex.refl (ρ : Rep δ ι) : ρ.Reindex ρ (Equiv.refl ι) := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem Reindex.symm {e : ι ≃ κ} (h : ρ.Reindex ρ' e) : ρ'.Reindex ρ e.symm :=
  ⟨fun i j => by simp [← h.coef], fun i => by simp [← h.wt]⟩

theorem Reindex.trans {ρ'' : Rep δ τ} {e : ι ≃ κ} {e' : κ ≃ τ} (h : ρ.Reindex ρ' e) (h' : ρ'.Reindex ρ'' e') :
    ρ.Reindex ρ'' (e.trans e') :=
  ⟨fun i j => (h'.coef _ _).trans (h.coef i j), fun i => (h'.wt _).trans (h.wt i)⟩

theorem Reindex.kron {ρ₁ : Rep δ ι'} {ρ₁' : Rep δ κ'} {e : ι ≃ κ} {e' : ι' ≃ κ'} (h : ρ.Reindex ρ' e)
    (h' : ρ₁.Reindex ρ₁' e') : (ρ.kron ρ₁).Reindex (ρ'.kron ρ₁') (e.prodCongr e') :=
  ⟨fun i j => congrArg₂ (· * ·) (h.coef i.1 j.1) (h'.coef i.2 j.2), fun i => congrArg₂ (· + ·) (h.wt i.1) (h'.wt i.2)⟩

theorem reindex_prodAssoc (ρ : Rep δ ι) (ρ' : Rep δ κ) (ρ'' : Rep δ τ) :
    ((ρ.kron ρ').kron ρ'').Reindex (ρ.kron (ρ'.kron ρ'')) (Equiv.prodAssoc ι κ τ) :=
  ⟨fun _ _ => (mul_assoc _ _ _).symm, fun _ => (add_assoc _ _ _).symm⟩

theorem reindex_prodComm (ρ : Rep δ ι) (ρ' : Rep δ κ) : (ρ.kron ρ').Reindex (ρ'.kron ρ) (Equiv.prodComm ι κ) :=
  ⟨fun _ _ => mul_comm _ _, fun _ => add_comm _ _⟩

/-- The coordinates of `γ x` are polynomials in the entries of `γ`. -/
theorem ev_mulVec (ρ : Rep δ ι) (γ : Matrix (Fin δ) (Fin δ) R) (x : ι → R) :
    (fun i => ev γ ((ρ.mat (genMat δ R) *ᵥ fun j => C (x j)) i)) = ρ.mat γ *ᵥ x := by
  conv_rhs => rw [← map_ev γ]
  ext i
  simp [mat_map, mulVec, dotProduct]

/-- If `W` contains `γ' x` for all `γ' ∈ Γ`, then also `γ x` for every `γ` in the Zariski closure of `Γ`. -/
theorem mulVec_mem_of_dense {W : Submodule F (ι → F)} {x : ι → F} {Γ : Set (Matrix (Fin δ) (Fin δ) F)}
    (h : ∀ γ' ∈ Γ, ρ.mat γ' *ᵥ x ∈ W) {γ : Matrix (Fin δ) (Fin δ) F}
    (hγ : ∀ Q, (∀ γ' ∈ Γ, ev γ' Q = 0) → ev γ Q = 0) : ρ.mat γ *ᵥ x ∈ W := by
  rw [← ev_mulVec]
  exact linear_mem_of_forall_eval_mem W _ (S := Function.uncurry '' Γ)
    (Set.forall_mem_image.2 fun γ' hγ' => Set.mem_of_eq_of_mem (ρ.ev_mulVec γ' x) (h γ' hγ'))
    (L := (aeval (Function.uncurry γ)).toLinearMap) fun Q hQ => hγ Q (Set.forall_mem_image.1 hQ)

/-- If `W` contains `γ x` for all `γ` at which a polynomial `Q ≠ 0` does not vanish, then for all `γ`. -/
theorem mulVec_mem_of_ev_ne_zero [Infinite F] {W : Submodule F (ι → F)} {x : ι → F}
    {Q : MvPolynomial (Fin δ × Fin δ) F} (hQ : Q ≠ 0) (h : ∀ γ, ev γ Q ≠ 0 → ρ.mat γ *ᵥ x ∈ W)
    (γ : Matrix (Fin δ) (Fin δ) F) : ρ.mat γ *ᵥ x ∈ W :=
  mulVec_mem_of_dense (Γ := {γ | ev γ Q ≠ 0}) h fun P hP => by
    rw [eq_of_eval_eq_of_ne_zero (P := P) (P' := 0) hQ fun z => hP (of z.curry), map_zero]

/-- A subspace that the invertible matrices preserve is preserved by all matrices. -/
theorem Invariant.mulVec_mem [Infinite F] {W : Submodule F (ι → F)} (h : ρ.Invariant W)
    (γ : Matrix (Fin δ) (Fin δ) F) {x : ι → F} (hx : x ∈ W) : ρ.mat γ *ᵥ x ∈ W :=
  mulVec_mem_of_ev_ne_zero (det_mvPolynomialX_ne_zero _ _)
    (fun γ hγ => h γ (map_ev γ ▸ isUnit_genMat_map_eval hγ) x hx) γ

/-- A subrepresentation contains the weight components of its vectors. -/
theorem Invariant.part_mem [Infinite F] {W : Submodule F (ι → F)} (h : ρ.Invariant W) {x : ι → F} (hx : x ∈ W)
    (σ : Fin δ → ℕ) : ρ.part σ x ∈ W := by
  have h' := coeff_mem_of_eval_mem W (fun i => monomial (Finsupp.equivFunOnFinite.symm (ρ.wt i)) (x i))
    prod_X_ne_zero (fun z _ => ?_) (Finsupp.equivFunOnFinite.symm σ)
  · simp only [coeff_monomial, EmbeddingLike.apply_eq_iff_eq] at h'
    exact h'
  · convert h.mulVec_mem (diagonal z) hx using 2 with i
    rw [eval_monomial_symm, mat_diagonal, mulVec_diagonal, mul_comm]

theorem Invariant.tensorSpan {X : Submodule F (ι → F)} {Y : Submodule F (κ → F)} (hX : ρ.Invariant X)
    (hY : ρ'.Invariant Y) : (ρ.kron ρ').Invariant (tensorSpan X Y) := fun γ hγ _ hz => by
  rw [mat_kron]
  exact kronecker_mulVec_mem (hX γ hγ) (hY γ hγ) hz

theorem Invariant.iSup {α : Sort*} {W : α → Submodule F (ι → F)} (h : ∀ a, ρ.Invariant (W a)) :
    ρ.Invariant (⨆ a, W a) := fun γ hγ _ hx =>
  (iSup_le fun a x hx => Submodule.mem_iSup_of_mem a (h a γ hγ x hx) :
    ⨆ a, W a ≤ (⨆ a, W a).comap (ρ.mat γ).mulVecLin) hx

theorem Invariant.inf {W W' : Submodule F (ι → F)} (h : ρ.Invariant W) (h' : ρ.Invariant W') :
    ρ.Invariant (W ⊓ W') := fun γ hγ x hx => ⟨h γ hγ x hx.1, h' γ hγ x hx.2⟩

theorem Invariant.iInf {α : Sort*} {W : α → Submodule F (ι → F)} (h : ∀ a, ρ.Invariant (W a)) :
    ρ.Invariant (⨅ a, W a) := fun γ hγ x hx =>
  (Submodule.mem_iInf _).2 fun a => h a γ hγ x ((Submodule.mem_iInf _).1 hx a)

theorem invariant_top : ρ.Invariant (⊤ : Submodule F (ι → F)) := fun _ _ _ _ => trivial

end Rep

section Families

variable {J : Type} [Fintype J] [DecidableEq J] {σ : J → Type} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]

theorem Rep.mat_pi (ρ : ∀ j, Rep δ (σ j)) {R : Type*} [CommRing R] (γ : Matrix (Fin δ) (Fin δ) R) :
    (Rep.pi ρ).mat γ = tensorMatrixOfFamily fun j => (ρ j).mat γ := tensorMatrixOfFamily_map ..

theorem Rep.Invariant.pi {ρ : ∀ j, Rep δ (σ j)} {X : ∀ j, Submodule F (σ j → F)}
    (h : ∀ j, (ρ j).Invariant (X j)) : (Rep.pi ρ).Invariant (tensorSpanOfFamily X) :=
  fun γ hγ _ hz => Rep.mat_pi ρ γ ▸ tensorMatrixOfFamily_mulVec_mem (fun j => h j γ hγ) hz

theorem Rep.mat_sigma (ρ : ∀ j, Rep δ (σ j)) (γ : Matrix (Fin δ) (Fin δ) R) :
    (Rep.sigma ρ).mat γ = blockDiagonal' fun j => (ρ j).mat γ := Rep.sigma_map ρ γ

end Families

theorem mat_colRep {c : ℕ} (γ : Matrix (Fin δ) (Fin δ) R) : (colRep δ c).mat γ = compound c γ := by
  rw [Rep.mat, colRep, ← compound_map, genMat_map_evalAt]

/-- The image of a set of indices under an order embedding. -/
@[expose] def IndexSubset.map {n c : ℕ} (f : Fin n ↪o Fin δ) (S : IndexSubset n c) : IndexSubset δ c :=
  ⟨S.1.map f.toEmbedding, (Finset.card_map _).trans S.2⟩

open Set.powersetCard in
theorem IndexSubset.emb_map {n c : ℕ} (f : Fin n ↪o Fin δ) (S : IndexSubset n c) :
    (S.map f).increasingList = S.increasingList.trans f := by
  refine (Equiv.symm_apply_eq _).2 (Subtype.ext (Finset.ext fun x => ?_))
  rw [mem_coe_iff (s := ofFinEmbEquiv _), mem_ofFinEmbEquiv_iff_mem_range]
  refine Finset.mem_map.trans ⟨fun ⟨y, hy, e⟩ => ?_, fun ⟨r, e⟩ => ⟨_, S.increasingList_mem r, e⟩⟩
  obtain ⟨r, rfl⟩ := S.exists_increasingList_eq hy
  exact ⟨r, e⟩

/-! ## Equivariant maps

An equivariant map is a matrix over a field that commutes with the action of `GL_δ`. -/
variable {ρ : Rep δ ι} {ρ' : Rep δ κ} {ρ'' : Rep δ τ} {ρ₁ : Rep δ ι'} {ρ₁' : Rep δ κ'}

namespace IsEquivariant

variable {A B : Matrix κ ι F}

/-- An equivariant matrix commutes with all matrices over every extension ring. -/
theorem map_mul_mat [Infinite F] (h : IsEquivariant ρ ρ' A) (f : F →+* R) (γ : Matrix (Fin δ) (Fin δ) R) :
    A.map f * ρ.mat γ = ρ'.mat γ * A.map f := by
  have e : A.map C * ρ.mat (genMat δ F) = ρ'.mat (genMat δ F) * A.map C := by
    refine Matrix.ext fun j i => eq_of_eval_eq_of_ne_zero (det_mvPolynomialX_ne_zero _ _) fun z hz => ?_
    have h' := congrFun (congrFun (h _ (isUnit_genMat_map_eval hz)) j) i
    simpa [Rep.mat_map, mul_apply] using h'
  have e' := congrArg (·.map (eval₂Hom f fun p => γ p.1 p.2)) e
  simp only [Matrix.map_mul, ← Rep.mat_map, genMat_map_eval₂Hom] at e'
  simpa [Matrix.map_map, Function.comp_def] using e'

theorem mul_mat [Infinite F] (h : IsEquivariant ρ ρ' A) (γ : Matrix (Fin δ) (Fin δ) F) :
    A * ρ.mat γ = ρ'.mat γ * A := h.map_mul_mat (RingHom.id F) γ

theorem map [Infinite F] {F' : Type*} [Field F'] (h : IsEquivariant ρ ρ' A) (f : F →+* F') :
    IsEquivariant ρ ρ' (A.map f) := fun γ _ => h.map_mul_mat f γ

theorem mulVec_mat [Infinite F] (h : IsEquivariant ρ ρ' A) (γ : Matrix (Fin δ) (Fin δ) F) (x : ι → F) :
    A *ᵥ ρ.mat γ *ᵥ x = ρ'.mat γ *ᵥ A *ᵥ x := by
  rw [mulVec_mulVec, mulVec_mulVec, h.mul_mat]

/-- Fact 20.2 (Isotypic components): adjoints of equivariant maps are equivariant. -/
theorem transpose (h : IsEquivariant ρ ρ' A) : IsEquivariant ρ' ρ Aᵀ := fun γ hγ => by
  simpa [Rep.mat_transpose] using (congrArg Matrix.transpose (h γᵀ ((isUnit_transpose γ).2 hγ))).symm

theorem conjTranspose [StarRing F] (h : IsEquivariant ρ ρ' A) : IsEquivariant ρ' ρ Aᴴ := fun γ hγ => by
  simpa [Rep.mat_conjTranspose] using (congrArg Matrix.conjTranspose (h γᴴ ((isUnit_conjTranspose γ).2 hγ))).symm

theorem mul {B : Matrix τ κ F} (h' : IsEquivariant ρ' ρ'' B) (h : IsEquivariant ρ ρ' A) :
    IsEquivariant ρ ρ'' (B * A) := fun γ hγ => by
  rw [Matrix.mul_assoc, h γ hγ, ← Matrix.mul_assoc, h' γ hγ, Matrix.mul_assoc]

theorem kronecker {B : Matrix κ' ι' F} (h : IsEquivariant ρ ρ' A) (h' : IsEquivariant ρ₁ ρ₁' B) :
    IsEquivariant (ρ.kron ρ₁) (ρ'.kron ρ₁') (A ⊗ₖ B) := fun γ hγ => by
  rw [Rep.mat_kron, Rep.mat_kron, ← mul_kronecker_mul, ← mul_kronecker_mul, h γ hγ, h' γ hγ]

theorem one : IsEquivariant ρ ρ (1 : Matrix ι ι F) := fun _ _ => by rw [Matrix.one_mul, Matrix.mul_one]

theorem sub (h : IsEquivariant ρ ρ' A) (h' : IsEquivariant ρ ρ' B) : IsEquivariant ρ ρ' (A - B) := fun γ hγ => by
  rw [Matrix.sub_mul, Matrix.mul_sub, h γ hγ, h' γ hγ]

theorem submatrix (h : IsEquivariant ρ ρ' A) {e : ι' ≃ ι} {e' : κ' ≃ κ} (he : ρ₁.Reindex ρ e)
    (he' : ρ₁'.Reindex ρ' e') : IsEquivariant ρ₁ ρ₁' (A.submatrix e' e) := fun γ hγ => by
  rw [he.mat_eq, he'.mat_eq, submatrix_mul_equiv, submatrix_mul_equiv, h γ hγ]

/-- An equivariant matrix keeps weights. -/
theorem wt_eq [Infinite F] (h : IsEquivariant ρ ρ' A) {j : κ} {i : ι} (h0 : A j i ≠ 0) : ρ'.wt j = ρ.wt i := by
  refine eq_of_prod_pow_eq (F := F) fun z _ => mul_right_cancel₀ h0 ?_
  have h' := congrFun (congrFun (h.mul_mat (diagonal z)) j) i
  rwa [Rep.mat_diagonal, Rep.mat_diagonal, mul_diagonal, diagonal_mul, mul_comm, eq_comm] at h'

theorem mulVec_mem_weightSpace [Infinite F] (h : IsEquivariant ρ ρ' A) {σ : Fin δ → ℕ} {x : ι → F}
    (hx : x ∈ ρ.weightSpace F σ) : A *ᵥ x ∈ ρ'.weightSpace F σ := fun _ hj =>
  Finset.sum_eq_zero fun i _ => mul_eq_zero.2 <| or_iff_not_imp_left.2 fun h0 => hx i (h.wt_eq h0 ▸ hj)

theorem isHighest [Infinite F] (h : IsEquivariant ρ ρ' A) {σ : Fin δ → ℕ} {x : ι → F} (hx : ρ.IsHighest σ x)
    (h0 : A *ᵥ x ≠ 0) : ρ'.IsHighest σ (A *ᵥ x) :=
  ⟨h0, h.mulVec_mem_weightSpace hx.mem, fun n hn => by rw [← h.mulVec_mat, hx.fix n hn]⟩

theorem invariant_map (h : IsEquivariant ρ ρ' A) {X : Submodule F (ι → F)} (hX : ρ.Invariant X) :
    ρ'.Invariant (X.map A.mulVecLin) := by
  rintro γ hγ _ ⟨x, hx, rfl⟩
  exact ⟨_, hX γ hγ x hx, by simp only [mulVecLin_apply, mulVec_mulVec, h γ hγ]⟩

theorem invariant_comap (h : IsEquivariant ρ ρ' A) {Y : Submodule F (κ → F)} (hY : ρ'.Invariant Y) :
    ρ.Invariant (Y.comap A.mulVecLin) := fun γ hγ x hx => by
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, h γ hγ, ← mulVec_mulVec]
  exact hY γ hγ _ hx

theorem invariant_ker (h : IsEquivariant ρ ρ' A) : ρ.Invariant (LinearMap.ker A.mulVecLin) :=
  h.invariant_comap (Y := ⊥) fun _ _ _ hy => hy ▸ mulVec_zero _

end IsEquivariant

/-- The exterior product commutes with the maps that a matrix induces on exterior powers. -/
theorem wedgeMat_mul_kronecker {n a b c : ℕ} (γ : Matrix (Fin δ) (Fin n) R) :
    (wedgeMat δ a b c).map (Int.cast : ℤ → R) * (compound a γ ⊗ₖ compound b γ) =
      compound c γ * (wedgeMat n a b c).map (Int.cast : ℤ → R) := by
  ext W p
  simpa [mul_apply, wedgeMat, Fintype.sum_prod_type] using sum_shuffle_mul_compound γ p.1 p.2 W

theorem isEquivariant_wedgeMat (F : Type*) [Field F] (a b c : ℕ) :
    IsEquivariant ((colRep δ a).kron (colRep δ b)) (colRep δ c) ((wedgeMat δ a b c).map (Int.cast : ℤ → F)) :=
  fun _ _ => by rw [Rep.mat_kron, mat_colRep, mat_colRep, mat_colRep, wedgeMat_mul_kronecker]

end Rep

/-! ## Spaces and maps defined over `ℚ` (Section 20.2)

A subspace `X` of `ℚ^ι` has an orthogonal projection `projOf X`, a rational matrix, and an extension of scalars
`extQ F X`. A linear map from `X` to `Y` is the rational matrix that extends it by zero on the orthogonal complement
of `X`; its adjoint is the transpose. -/

section Proj

open Matrix

open scoped Kronecker

variable {δ : ℕ} {F : Type*} [Field F] {ι κ τ : Type} {X X' : Submodule ℚ (ι → ℚ)} {Y : Submodule ℚ (κ → ℚ)}
  {Z : Submodule ℚ (τ → ℚ)}

theorem map_ratCast_self (A : Matrix κ ι ℚ) : A.map (Rat.cast : ℚ → ℚ) = A := rfl

theorem map_ratCast_sum [CharZero F] {α : Type*} (s : Finset α) (A : α → Matrix κ ι ℚ) :
    (∑ a ∈ s, A a).map (Rat.cast : ℚ → F) = ∑ a ∈ s, (A a).map Rat.cast := by
  ext
  simp [Matrix.sum_apply]

theorem ratCast_mem_extQ {x : ι → ℚ} (hx : x ∈ X) : (fun i => (x i : F)) ∈ extQ F X :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem extQ_le_iff {W : Submodule F (ι → F)} : extQ F X ≤ W ↔ ∀ x ∈ X, (fun i => (x i : F)) ∈ W :=
  Submodule.span_le.trans Set.forall_mem_image

theorem extQ_mono (h : X ≤ X') : extQ F X ≤ extQ F X' :=
  extQ_le_iff.2 fun _ hx => ratCast_mem_extQ (h hx)

theorem extQ_rat (X : Submodule ℚ (ι → ℚ)) : extQ ℚ X = X :=
  le_antisymm (extQ_le_iff.2 fun _ hx => hx) fun _ hx => ratCast_mem_extQ hx

theorem extQ_span [CharZero F] (s : Set (ι → ℚ)) :
    extQ F (Submodule.span ℚ s) = Submodule.span F ((fun x i => (x i : F)) '' s) :=
  Submodule.span_eq_span (Submodule.image_span_subset_span (σ₁₂ := Rat.castHom F)
      ⟨⟨fun x i => (x i : F), fun _ _ => funext fun _ => Rat.cast_add ..⟩,
        fun _ _ => funext fun _ => Rat.cast_mul ..⟩ s)
    ((Set.image_mono Submodule.subset_span).trans Submodule.subset_span)

/-- A vector is determined by its rational components. -/
theorem eq_iff_dual [CharZero F] {x y : ι → F} : x = y ↔ ∀ φ : Module.Dual ℚ F, φ ∘ x = φ ∘ y :=
  ⟨fun h _ => h ▸ rfl, fun h => funext fun i => Module.eval_apply_injective ℚ (LinearMap.ext fun φ => congrFun (h φ) i)⟩

variable [Fintype ι]

theorem projOf_tensorSpan [Fintype κ] (X : Submodule ℚ (ι → ℚ)) (Y : Submodule ℚ (κ → ℚ)) :
    projOf (tensorSpan X Y) = projOf X ⊗ₖ projOf Y := by
  refine IsProj.projOf_eq ⟨⟨Matrix.mulVec_mem_of_col fun p => ?_, fun z hz => ?_⟩, ?_⟩
  · exact mem_tensorBy (projOf_col_mem X p.1) (projOf_col_mem Y p.2)
  · classical
    rw [mulVecLin_apply, kronecker_mulVec_congr (A' := 1) (B' := 1) (fun x hx => by rw [projOf_mulVec hx, one_mulVec])
      (fun y hy => by rw [projOf_mulVec hy, one_mulVec]) hz, one_kronecker_one, one_mulVec]
  · rw [IsSymm, ← kroneckerMap_transpose, transpose_projOf, transpose_projOf]

theorem finrank_tensorSpan [Fintype κ] (X : Submodule ℚ (ι → ℚ)) (Y : Submodule ℚ (κ → ℚ)) :
    Module.finrank ℚ (tensorSpan X Y) = Module.finrank ℚ X * Module.finrank ℚ Y := by
  have := trace_projOf (tensorSpan X Y)
  rw [projOf_tensorSpan, trace_kronecker, trace_projOf, trace_projOf] at this
  exact_mod_cast this.symm

theorem map_ratCast_mulVec_mem_extQ {A : Matrix κ ι ℚ} (h : ∀ x, A *ᵥ x ∈ Y) (x : ι → F) :
    A.map Rat.cast *ᵥ x ∈ extQ F Y := by
  classical
  exact Matrix.mulVec_mem_of_col (fun j => ratCast_mem_extQ (mulVec_single_one A j ▸ h _ : A.col j ∈ Y)) x

theorem projOf_mulVec_mem_extQ (X : Submodule ℚ (ι → ℚ)) (x : ι → F) :
    (projOf X).map Rat.cast *ᵥ x ∈ extQ F X :=
  map_ratCast_mulVec_mem_extQ (projOf_mulVec_mem X) x

theorem transpose_projOf_map (X : Submodule ℚ (ι → ℚ)) :
    ((projOf X).map (Rat.cast : ℚ → F))ᵀ = (projOf X).map Rat.cast := by
  rw [← transpose_map, transpose_projOf]

theorem projOf_eq_submatrix [Fintype κ] {e : ι ≃ κ} (h : ∀ x, x ∈ X ↔ x ∘ e.symm ∈ Y) :
    projOf X = (projOf Y).submatrix e e := by
  refine IsProj.projOf_eq ⟨⟨fun x => ?_, fun x hx => ?_⟩, (isProj_projOf Y).symm.submatrix e⟩
  · rw [mulVecLin_apply, submatrix_mulVec_equiv, h, Function.comp_assoc, e.self_comp_symm]
    exact projOf_mulVec_mem ..
  · rw [mulVecLin_apply, submatrix_mulVec_equiv, projOf_mulVec ((h x).1 hx), Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]

variable [CharZero F]

theorem mem_extQ_iff {x : ι → F} : x ∈ extQ F X ↔ (projOf X).map Rat.cast *ᵥ x = x := by
  refine ⟨fun hx => ?_, fun h => h ▸ map_ratCast_mulVec_mem_extQ (projOf_mulVec_mem X) x⟩
  refine extQ_le_iff (W := LinearMap.eqLocus (mulVecLin _) LinearMap.id) |>.2 (fun y hy => ?_) hx
  exact (castVec_mulVec (Rat.castHom F) _ y).symm.trans (by rw [projOf_mulVec hy]; rfl)

/-- A vector of `X(F)` that is orthogonal to `X(F)` vanishes. -/
theorem eq_zero_of_extQ {y : ι → F} (hy : y ∈ extQ F X) (h : ∀ x ∈ extQ F X, x ⬝ᵥ y = 0) : y = 0 := by
  refine dotProduct_eq_zero _ fun z => ?_
  rw [← mem_extQ_iff.1 hy, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_projOf_map]
  exact h _ (projOf_mulVec_mem_extQ X z)

theorem extQ_top : extQ F (⊤ : Submodule ℚ (ι → ℚ)) = ⊤ := by
  classical
  exact eq_top_iff.2 fun x _ => mem_extQ_iff.2 (by simp [projOf_top])

/-- A rational matrix commutes with an additive map that is applied to all coordinates. -/
theorem comp_ratCast_mulVec {K Φ : Type*} [Field K] [CharZero K] [FunLike Φ F K] [AddMonoidHomClass Φ F K] (φ : Φ)
    (A : Matrix κ ι ℚ) (x : ι → F) : φ ∘ (A.map Rat.cast *ᵥ x) = A.map Rat.cast *ᵥ φ ∘ x := by
  ext
  simp [mulVec, dotProduct, ← Rat.smul_def, map_rat_smul]

theorem mulVec_eq_zero_iff_dual {A : Matrix κ ι ℚ} {x : ι → F} :
    A.map Rat.cast *ᵥ x = 0 ↔ ∀ φ : Module.Dual ℚ F, A *ᵥ φ ∘ x = 0 := by
  simp only [eq_iff_dual (F := F) (y := 0), comp_ratCast_mulVec, map_ratCast_self, Pi.comp_zero, map_zero,
    Function.const_zero]

/-- A vector lies in `X(F)` if and only if all its rational components lie in `X`. -/
theorem mem_extQ_iff_dual {x : ι → F} : x ∈ extQ F X ↔ ∀ φ : Module.Dual ℚ F, φ ∘ x ∈ X := by
  simp only [mem_extQ_iff, mem_iff_projOf, eq_iff_dual (y := x), comp_ratCast_mulVec, map_ratCast_self]

theorem finrank_extQ (X : Submodule ℚ (ι → ℚ)) : Module.finrank F (extQ F X) = Module.finrank ℚ X := by
  have := Matrix.trace_eq_finrank ⟨projOf_mulVec_mem_extQ (F := F) X, fun _ => mem_extQ_iff.1⟩
  rw [← Rat.coe_castHom, ← AddMonoidHom.map_trace, trace_projOf, map_natCast] at this
  exact_mod_cast this.symm

theorem extQ_ker (A : Matrix κ ι ℚ) :
    extQ F (LinearMap.ker A.mulVecLin) = LinearMap.ker (A.map (Rat.cast : ℚ → F)).mulVecLin :=
  Submodule.ext fun _ => mem_extQ_iff_dual.trans mulVec_eq_zero_iff_dual.symm

theorem extQ_inf (X X' : Submodule ℚ (ι → ℚ)) : extQ F (X ⊓ X') = extQ F X ⊓ extQ F X' := by
  ext
  simp only [mem_extQ_iff_dual, Submodule.mem_inf, forall_and]

theorem extQ_map (A : Matrix κ ι ℚ) (X : Submodule ℚ (ι → ℚ)) :
    extQ F (X.map A.mulVecLin) = (extQ F X).map (A.map (Rat.cast : ℚ → F)).mulVecLin := by
  rw [extQ, extQ, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => castVec_mulVec (Rat.castHom F) A x)

theorem extQ_eq_range (X : Submodule ℚ (ι → ℚ)) :
    extQ F X = LinearMap.range ((projOf X).map (Rat.cast : ℚ → F)).mulVecLin :=
  le_antisymm (fun x hx => ⟨x, mem_extQ_iff.1 hx⟩) fun _ ⟨x, e⟩ => e ▸ projOf_mulVec_mem_extQ X x

theorem extQ_tensorSpan [Fintype κ] (X : Submodule ℚ (ι → ℚ)) (Y : Submodule ℚ (κ → ℚ)) :
    extQ F (tensorSpan X Y) = tensorSpan (extQ F X) (extQ F Y) := by
  simp only [extQ_eq_range, projOf_tensorSpan, tensorSpan_range]
  congr 2
  ext
  simp

theorem extQ_tensorSpanOfFamily {J : Type} [Fintype J] {σ : J → Type} (X : ∀ j, Submodule ℚ (σ j → ℚ)) :
    extQ F (tensorSpanOfFamily X) = tensorSpanOfFamily fun j => extQ F (X j) := by
  have e (x : ∀ j, σ j → ℚ) : (fun a => ((tensorOfFamily x a : ℚ) : F)) = tensorOfFamily fun j i => (x j i : F) :=
    comp_tensorOfFamily (Rat.castHom F) x
  refine le_antisymm ((extQ_span _).trans_le (Submodule.span_mono ?_))
    (multiSpan_le.2 fun _ => tensorOfFamily_mem_of_span fun y hy => ?_)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, fun i => ratCast_mem_extQ (hx i), e x⟩
  · choose x hx h using hy
    exact funext h ▸ e x ▸ ratCast_mem_extQ (mem_multiSpan hx)

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] {ρ : Rep δ ι} {ρ' : Rep δ κ}
  {ρ'' : Rep δ τ}

/-- Fact 20.2 (Isotypic components): the orthogonal complement of a subrepresentation is a subrepresentation; that is,
the projection onto the latter is equivariant. -/
theorem Rep.Invariant.isEquivariant_projOf (h : ρ.Invariant X) : IsEquivariant ρ ρ (projOf X) := by
  have key (γ : Matrix (Fin δ) (Fin δ) ℚ) (hγ : IsUnit γ) :
      projOf X * (ρ.mat γ * projOf X) = ρ.mat γ * projOf X :=
    projOf_mul_eq_iff.2 fun x => mulVec_mulVec x (ρ.mat γ) _ ▸ h γ hγ _ (projOf_mulVec_mem X x)
  intro γ hγ
  have := congrArg transpose (key γᵀ ((isUnit_transpose γ).2 hγ))
  simp only [transpose_mul, ρ.mat_transpose, transpose_transpose, transpose_projOf] at this
  rw [← this, Matrix.mul_assoc, key γ hγ]

theorem IsEquivariant.map_ratCast {A : Matrix κ ι ℚ} (h : IsEquivariant ρ ρ' A) :
    IsEquivariant ρ ρ' (A.map (Rat.cast : ℚ → F)) := h.map (Rat.castHom F)

theorem Rep.Invariant.extQ (h : ρ.Invariant X) : ρ.Invariant (extQ F X) := fun γ hγ x hx => by
  rw [mem_extQ_iff] at hx ⊢
  rw [mulVec_mulVec, h.isEquivariant_projOf.map_ratCast γ hγ, ← mulVec_mulVec, hx]

theorem Hom.transpose {A : Matrix κ ι ℚ} (h : A ∈ Hom ρ ρ' X Y) : Aᵀ ∈ Hom ρ' ρ Y X :=
  ⟨h.1.transpose, by rw [← transpose_projOf, ← transpose_mul, h.2.2],
    by rw [← transpose_projOf, ← transpose_mul, h.2.1]⟩

theorem Hom.mul {A : Matrix κ ι ℚ} {B : Matrix τ κ ℚ} {Y' : Submodule ℚ (κ → ℚ)} (h' : B ∈ Hom ρ' ρ'' Y' Z)
    (h : A ∈ Hom ρ ρ' X Y) : B * A ∈ Hom ρ ρ'' X Z :=
  ⟨h'.1.mul h.1, by rw [Matrix.mul_assoc, h.2.1], by rw [← Matrix.mul_assoc, h'.2.2]⟩

/-- The restriction to `X` of an equivariant map, followed by the projection onto `Y`. -/
theorem Hom.proj {A : Matrix κ ι ℚ} (h : IsEquivariant ρ ρ' A) (hX : ρ.Invariant X) (hY : ρ'.Invariant Y) :
    projOf Y * A * projOf X ∈ Hom ρ ρ' X Y :=
  ⟨(hY.isEquivariant_projOf.mul h).mul hX.isEquivariant_projOf, by rw [Matrix.mul_assoc, projOf_mul_self],
    by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projOf_mul_self]⟩

/-- An equivariant map, carried along identifications of the bases. -/
theorem Hom.submatrix {ι' κ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] {ρ₁ : Rep δ ι'}
    {ρ₁' : Rep δ κ'} {X₁ : Submodule ℚ (ι' → ℚ)} {Y₁ : Submodule ℚ (κ' → ℚ)} {A : Matrix κ ι ℚ} (h : A ∈ Hom ρ ρ' X Y)
    {e : ι' ≃ ι} {e' : κ' ≃ κ} (he : ρ₁.Reindex ρ e) (he' : ρ₁'.Reindex ρ' e')
    (hX : projOf X₁ = (projOf X).submatrix e e) (hY : projOf Y₁ = (projOf Y).submatrix e' e') :
    A.submatrix e' e ∈ Hom ρ₁ ρ₁' X₁ Y₁ :=
  ⟨h.1.submatrix he he', by rw [hX, submatrix_mul_equiv, h.2.1], by rw [hY, submatrix_mul_equiv, h.2.2]⟩

theorem Hom.mulVec_mem {F : Type*} [Field F] {A : Matrix κ ι ℚ} (h : A ∈ Hom ρ ρ' X Y) (x : ι → F) :
    A.map Rat.cast *ᵥ x ∈ extQ F Y :=
  map_ratCast_mulVec_mem_extQ (projOf_mul_eq_iff.1 h.2.2) x

/-- PAPER. With Fact 20.2 and Lemma 25.9 (a): every linear map on a tensor representation `X(𝔽)` that commutes with
`GL_δ(𝔽)` is given by an equivariant matrix, which vanishes on the orthogonal complement. -/
theorem exists_isEquivariant (hX : ρ.Invariant X) (f : extQ F X →ₗ[F] κ → F)
    (hf : ∀ γ (hγ : IsUnit γ) (x : extQ F X), f ⟨ρ.mat γ *ᵥ x, hX.extQ γ hγ x x.2⟩ = ρ'.mat γ *ᵥ f x) :
    ∃ A, IsEquivariant ρ ρ' A ∧ A * (projOf X).map Rat.cast = A ∧ ∀ x : extQ F X, A *ᵥ x = f x := by
  let A := LinearMap.toMatrix' (f ∘ₗ ((projOf X).map Rat.cast).mulVecLin.codRestrict _ (projOf_mulVec_mem_extQ X))
  have hA (z) : A *ᵥ z = f ⟨_, projOf_mulVec_mem_extQ X z⟩ := LinearMap.toMatrix'_mulVec ..
  have hx (x : extQ F X) : A *ᵥ x = f x := by simp only [hA, mem_extQ_iff.1 x.2]
  refine ⟨A, fun γ hγ => ext_iff_mulVec.2 fun z => ?_, ext_iff_mulVec.2 fun z => ?_, hx⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hA z, ← hf γ hγ, hA]
    exact congrArg f (Subtype.ext (hX.isEquivariant_projOf.map_ratCast.mulVec_mat γ z))
  · rw [← mulVec_mulVec, hA z, ← hx]

/-- PAPER. Definition 20.5, Definition 20.14: `Hom` is the space of equivariant maps; every linear map from `X` to `Y`
that commutes with `GL_δ(ℚ)` is given by exactly one element. -/
theorem Hom.existsUnique (hX : ρ.Invariant X) (f : X →ₗ[ℚ] Y)
    (hf : ∀ γ (hγ : IsUnit γ) (x : X), (f ⟨ρ.mat γ *ᵥ x, hX γ hγ x x.2⟩ : κ → ℚ) = ρ'.mat γ *ᵥ f x) :
    ∃! A, A ∈ Hom ρ ρ' X Y ∧ ∀ x : X, A *ᵥ x = f x := by
  obtain ⟨A, hA, hP, e⟩ := exists_isEquivariant (ρ' := ρ') hX
    (Y.subtype ∘ₗ f ∘ₗ (LinearEquiv.ofEq _ _ (extQ_rat X)).toLinearMap) fun γ hγ x => hf γ hγ ⟨x, (extQ_rat X).le x.2⟩
  have hx (x : X) : A *ᵥ x = f x := e ⟨x, (extQ_rat X).ge x.2⟩
  have hY (z) : A *ᵥ z ∈ Y := by
    rw [← hP, ← mulVec_mulVec]
    exact hx ⟨_, projOf_mulVec_mem X z⟩ ▸ (f _).2
  refine ⟨A, ⟨⟨hA, hP, projOf_mul_eq_iff.2 hY⟩, hx⟩, fun B hB => ?_⟩
  rw [← hB.1.2.1, ← hP]
  exact mul_projOf_eq_iff.2 fun x h => (hB.2 ⟨x, h⟩).trans (hx ⟨x, h⟩).symm

end Proj

end QL
