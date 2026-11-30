/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Lines
import QL.P01.Weyl.Irreducible
public import QL.P01.WeylLattice.Integral
import QL.P01.Lemmas.Trusted.Tensor
import QL.P01.Weyl.Product
import QL.P01.Weyl.Dim
import QL.P01.Shape.Dominance
import QL.LinAlg.Tensor.Family
import QL.LinAlg.Tensor.Two

/-! # Filtrations of tensor powers (Section 25.3) -/

public section

namespace QL

open Matrix

open scoped Kronecker

section Norm

variable {δ : ℕ} {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The first factor split off: `ρ^(⊗ (j+1)) = ρ ⊗ ρ^(⊗ j)`. -/
theorem Rep.reindex_pow_succ [DecidableEq ι] (ρ : Rep δ ι) (j : ℕ) :
    (ρ.pow (j + 1)).Reindex (ρ.kron (ρ.pow j)) (Fin.consEquiv fun _ => ι).symm :=
  ⟨fun a b => (Fin.prod_univ_succ fun i => ρ.coef (a i) (b i)).symm,
    fun a => (Fin.sum_univ_succ fun i => ρ.wt (a i)).symm⟩

theorem Rep.reindex_pow_one [DecidableEq ι] (ρ : Rep δ ι) : (ρ.pow 1).Reindex ρ (Equiv.funUnique (Fin 1) ι) :=
  ⟨fun a b => (Fin.prod_univ_one fun i => ρ.coef (a i) (b i)).symm,
    fun a => (Fin.sum_univ_one fun i => ρ.wt (a i)).symm⟩

theorem NormSqLe.mul {A : Matrix τ κ ℚ} {B : Matrix κ ι ℚ} {c d : ℝ} (hA : NormSqLe A c) (hB : NormSqLe B d)
    (hc : 0 ≤ c) : NormSqLe (A * B) (c * d) := fun x => by
  rw [← Rat.coe_castHom, Matrix.map_mul, ← mulVec_mulVec, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB x) hc)

theorem NormSqLe.one_kronecker [DecidableEq τ] {A : Matrix κ ι ℚ} {c : ℝ} (hA : NormSqLe A c) :
    NormSqLe ((1 : Matrix τ τ ℚ) ⊗ₖ A) c := fun x => by
  rw [← Rat.coe_castHom, Matrix.one_kronecker_map, dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := hA fun i => x (a, i)
  rwa [← Matrix.one_kronecker_mulVec] at h

theorem NormSqLe.submatrix {A : Matrix κ ι ℚ} {c : ℝ} (hA : NormSqLe A c) (e : τ ≃ ι) :
    NormSqLe (A.submatrix id e) c := fun x => by
  have h := hA (x ∘ e.symm)
  rw [comp_equiv_dotProduct_comp_equiv] at h
  rwa [← submatrix_map, submatrix_mulVec_equiv]

theorem normSqLe_projOf (X : Submodule ℚ (ι → ℚ)) : NormSqLe (projOf X) 1 := fun x => by
  have e : (projOf X).map Rat.cast *ᵥ x ⬝ᵥ (projOf X).map Rat.cast *ᵥ x = x ⬝ᵥ (projOf X).map Rat.cast *ᵥ x := by
    conv_rhs => rw [← projOf_mul_self, ← Rat.coe_castHom, Matrix.map_mul, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, ← transpose_map, transpose_projOf, Rat.coe_castHom]
  generalize (projOf X).map Rat.cast *ᵥ x = y at e ⊢
  have h0 : 0 ≤ (x - y) ⬝ᵥ (x - y) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x] at h0
  linarith

/-- A map that vanishes on the orthogonal complement of `X` has the norm of its restriction to `X`. -/
theorem normSqLe_of_stdNorm [DecidableEq ι] [DecidableEq κ] {X : Submodule ℚ (ι → ℚ)} {A : Matrix κ ι ℚ} {c : ℝ}
    (factors : A * projOf X = A) (h : stdNorm X A ^ 2 ≤ c) : NormSqLe A c := fun x => by
  have on_X := (stdNorm_le_iff (stdNorm_nonneg X A)).1 le_rfl _ (projOf_mulVec_mem_extQ X x)
  rw [mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, factors] at on_X
  calc _ ≤ stdNorm X A ^ 2 * _ := on_X
    _ ≤ stdNorm X A ^ 2 * (1 * x ⬝ᵥ x) := by gcongr; exact normSqLe_projOf X x
    _ ≤ c * x ⬝ᵥ x := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right h (dotProduct_self_star_nonneg x)

end Norm

variable {δ : ℕ} {ι 𝒦 : Type} [Fintype ι] [DecidableEq ι] [Fintype 𝒦] [LinearOrder 𝒦] {ρ : Rep δ ι}
  {X : Submodule ℚ (ι → ℚ)} {lam : 𝒦 → Shape δ} {R : ∀ κ, Matrix (Tab (lam κ)) ι ℚ}
  {π : ∀ κ, Matrix (Tab (lam κ)) ι ℤ} {τ : Type} [Fintype τ] [DecidableEq τ] {d : τ → ℕ} {e : Word δ d ≃ ι}

private theorem one_kronecker_mulVec_mem {ν μ : Shape δ} {A : Matrix (Tab μ) ι ℚ} (hA : A ∈ HomTo ρ X μ)
    {z : Tab ν × ι → ℚ} (hz : z ∈ tensorSpan (V ν ℚ) X) : ((1 : Matrix (Tab ν) (Tab ν) ℚ) ⊗ₖ A) *ᵥ z ∈ VV ν μ ℚ :=
  kronecker_mulVec_mem (fun y hy => (one_mulVec y).symm ▸ hy) (fun x _ => projOf_mul_eq_iff.1 hA.2.2 x) hz

omit [Fintype 𝒦] in
/-- Step 1 of the proof of Lemma 25.5 (a): the first isomorphism `V_ν ⊗ X → ⨁_κ V_ν ⊗ V_λ(κ)`. -/
private theorem IsWeylFil.existsUnique_one_kronecker (h : IsWeylFil ρ e X lam R π) (ν : Shape δ)
    (z : ∀ κ, Tab ν × Tab (lam κ) → ℚ) (hz : ∀ κ, z κ ∈ VV ν (lam κ) ℚ) :
    ∃! x, x ∈ tensorSpan (V ν ℚ) X ∧ ∀ κ, ((1 : Matrix (Tab ν) (Tab ν) ℚ) ⊗ₖ R κ) *ᵥ x = z κ := by
  refine existsUnique_of_exists_of_unique ?_ fun x x' hx hx' => funext fun p => ?_
  · choose x _ rows using fun a => (h.existsUnique _ fun κ => row_mem_of_mem_tensorSpan (hz κ) a).exists
    refine ⟨_, projOf_mulVec_mem _ fun p => x p.1 p.2, fun κ => ?_⟩
    have image : ((1 : Matrix _ _ ℚ) ⊗ₖ R κ) *ᵥ (fun p => x p.1 p.2) = z κ := funext fun p =>
      congrFun ((Matrix.one_kronecker_mulVec (R κ) (fun p => x p.1 p.2) p.1).trans (rows p.1 κ)) p.2
    have commutes : (1 : Matrix _ _ ℚ) ⊗ₖ R κ * projOf (tensorSpan (V ν ℚ) X) =
        projOf (VV ν (lam κ) ℚ) * (1 : Matrix _ _ ℚ) ⊗ₖ R κ := by
      rw [projOf_VV, projOf_tensorSpan, ← pr, ← mul_kronecker_mul, ← mul_kronecker_mul, (h.hom κ).2.1]
      simp only [Matrix.one_mul, Matrix.mul_one, pr, (h.hom κ).2.2]
    rw [mulVec_mulVec, commutes, ← mulVec_mulVec, image, projOf_mulVec (hz κ)]
  · have row {y} (hy : y ∈ tensorSpan (V ν ℚ) X ∧ ∀ κ, ((1 : Matrix _ _ ℚ) ⊗ₖ R κ) *ᵥ y = z κ) :
        (fun i => y (p.1, i)) ∈ X ∧ ∀ κ, (R κ *ᵥ fun i => y (p.1, i)) = fun i => z κ (p.1, i) :=
      ⟨row_mem_of_mem_tensorSpan hy.1 p.1, fun κ => by rw [← Matrix.one_kronecker_mulVec, hy.2]⟩
    exact congrFun ((h.existsUnique _ fun κ => row_mem_of_mem_tensorSpan (hz κ) p.1).unique (row hx) (row hx')) p.2

omit [Fintype 𝒦] in
/-- PAPER. Lemma 25.5 (a): compositions of weak Weyl filtrations, in the lexicographic order. In Step 2 of the proof the
rows `x(a, ·)` stand for the vectors `x_i` of `x = ∑ y_i ⊗ x_i`. -/
theorem IsWeylFil.compose (h : IsWeylFil ρ e X lam R π) (ν : Shape δ) {𝒜 : 𝒦 → Type}
    [∀ κ, Fintype (𝒜 κ)] [∀ κ, LinearOrder (𝒜 κ)] {lam' : ∀ κ, 𝒜 κ → Shape δ}
    {R' : ∀ κ α, Matrix (Tab (lam' κ α)) (Tab ν × Tab (lam κ)) ℚ}
    {π' : ∀ κ α, Matrix (Tab (lam' κ α)) (Tab ν × Tab (lam κ)) ℤ}
    (h' : ∀ κ, IsWeylFil (pairRep ν (lam κ)) (Word.sumEquiv _ _) (VV ν (lam κ) ℚ) (lam' κ) (R' κ) (π' κ)) :
    IsWeylFil ((tabRep ν).kron ρ) ((Word.sumEquiv ν.len d).trans ((Equiv.refl _).prodCongr e)) (tensorSpan (V ν ℚ) X)
      (fun p : Σₗ κ, 𝒜 κ => lam' p.1 p.2) (fun p => R' p.1 p.2 * (1 : Matrix (Tab ν) (Tab ν) ℚ) ⊗ₖ R p.1)
      (fun p => π' p.1 p.2 * (1 : Matrix (Tab ν) (Tab ν) ℤ) ⊗ₖ π p.1) := by
  have hom (κ α) : R' κ α * (1 : Matrix (Tab ν) (Tab ν) ℚ) ⊗ₖ R κ ∈
      HomTo ((tabRep ν).kron ρ) (tensorSpan (V ν ℚ) X) (lam' κ α) := by
    refine ⟨((h' κ).hom α).1.mul (.kronecker .one (h.hom κ).1), ?_, by rw [← Matrix.mul_assoc, ((h' κ).hom α).2.2]⟩
    rw [← ((h' κ).hom α).2.1, projOf_VV, projOf_tensorSpan, ← pr]
    simp only [Matrix.mul_assoc, ← mul_kronecker_mul, (h.hom κ).2.1, Matrix.mul_one, pr_mul_self]
  have zero {x} (hx : x ∈ tensorSpan (V ν ℚ) X) {κ} (h0 : ∀ α, (R' κ α * (1 : Matrix _ _ ℚ) ⊗ₖ R κ) *ᵥ x = 0) (a) :
      (R κ *ᵥ fun i => x (a, i)) = 0 := by
    rw [← Matrix.one_kronecker_mulVec, (h' κ).eq_zero (F := ℚ) ((extQ_rat _).ge (one_kronecker_mulVec_mem (h.hom κ) hx))
      fun α => (mulVec_mulVec ..).trans (h0 α)]
    rfl
  refine ⟨reindex_sumEquiv.trans ((Rep.Reindex.refl _).kron h.reindex), invariant_VW.tensorSpan h.invariant,
    fun p => hom p.1 p.2, fun p => ?elementary, fun y hy => ?decomposition, fun ⟨κ, α⟩ x hx => ?integrality⟩
  case elementary =>
    have product := ((h' p.1).elementary p.2).mul (.tensor .one (h.elementary p.1))
    rwa [tensorWord, submatrix_mul_equiv] at product
  case decomposition =>
    choose z hz second using fun κ => (h' κ).existsUnique (fun α => y ⟨κ, α⟩) fun α => hy ⟨κ, α⟩
    refine (existsUnique_congr fun x => and_congr_right fun hx =>
      ⟨fun first ⟨κ, α⟩ => ?composed, fun both κ => ?split⟩).1 (h.existsUnique_one_kronecker ν z fun κ => (hz κ).1)
    case composed => rw [← mulVec_mulVec, first, (hz κ).2]
    case split => exact second κ _ ⟨one_kronecker_mulVec_mem (h.hom κ) hx, fun α =>
      (mulVec_mulVec ..).trans (both ⟨κ, α⟩)⟩
  case integrality =>
    obtain ⟨hx, h0⟩ := mem_filLE.1 hx
    have row_mem (a) : (fun i => x (a, i)) ∈ filLE X R κ := mem_filLE.2
      ⟨row_mem_of_mem_tensorSpan hx a, fun κ' hκ => zero hx (fun α' => h0 ⟨κ', α'⟩ (.left _ _ hκ)) a⟩
    have agree : ((1 : Matrix (Tab ν) (Tab ν) ℚ) ⊗ₖ (π κ).map Int.cast) *ᵥ x = ((1 : Matrix _ _ ℚ) ⊗ₖ R κ) *ᵥ x :=
      funext fun p => congrFun ((Matrix.one_kronecker_mulVec _ _ p.1).trans <|
        (h.agree κ _ (row_mem p.1)).trans (Matrix.one_kronecker_mulVec ..).symm) p.2
    have image_mem : ((1 : Matrix _ _ ℚ) ⊗ₖ R κ) *ᵥ x ∈ filLE (VV ν (lam κ) ℚ) (R' κ) α := mem_filLE.2
      ⟨one_kronecker_mulVec_mem (h.hom κ) hx, fun α' hα => (mulVec_mulVec ..).trans (h0 ⟨κ, α'⟩ (.right _ _ hα))⟩
    change Matrix.map _ (Int.castRingHom ℚ) *ᵥ x = _
    rw [Matrix.map_mul, Matrix.one_kronecker_map, ← mulVec_mulVec, ← mulVec_mulVec]
    exact (congrArg _ agree).trans ((h' κ).agree α _ image_mem)

/-- PAPER. Lemma 25.5 (b); the fields `𝔽 ⊇ ℚ` are those of characteristic zero. -/
theorem IsWeylFil.exists_of_minimal {F : Type*} [Field F] [CharZero F] (h : IsWeylFil ρ e X lam R π) {x : ι → F}
    (hx : x ∈ extQ F X) {μ : Shape δ} (h0 : isoPart ρ X μ x ≠ 0) (hmin : ∀ μ' < μ, isoPart ρ X μ' x = 0) :
    ∃ κ, lam κ = μ ∧ (π κ).map Int.cast *ᵥ x = (R κ).map Rat.cast *ᵥ x ∧ (R κ).map Rat.cast *ᵥ x ≠ 0 := by
  have hμ : isoPart ρ X μ x ∈ extQ F X := isotypic_le (isoPart_mem h.invariant x)
  obtain ⟨κ, hκ, last⟩ := Set.exists_max_image {κ | (R κ).map Rat.cast *ᵥ isoPart ρ X μ x ≠ 0} id (Set.toFinite _)
    (not_forall.1 (mt (h.eq_zero hμ) h0))
  have agree : (π κ).map Int.cast *ᵥ isoPart ρ X μ x = (R κ).map Rat.cast *ᵥ isoPart ρ X μ x :=
    h.agree_ext κ (mem_filLE.2 ⟨hμ, fun κ' hκ' => by_contra fun hne => (last κ' hne).not_gt hκ'⟩)
  obtain rfl : lam κ = μ := by_contra fun hne => hκ (HomTo.mulVec_isoPart_of_ne (h.hom κ) hne x)
  have R_eq : (R κ).map Rat.cast *ᵥ isoPart ρ X (lam κ) x = (R κ).map Rat.cast *ᵥ x :=
    HomTo.mulVec_isoPart (h.hom κ) x
  have others {μ'} (hne : μ' ≠ lam κ) : (π κ).map Int.cast *ᵥ isoPart ρ X μ' x = 0 := by
    by_cases hle : μ' ≤ lam κ
    · rw [hmin μ' (hle.lt_of_ne hne), mulVec_zero]
    · exact ((h.isEquivariant F κ).map_isotypic_le (W' := ⊤) fun _ _ => trivial).trans_eq
        (isotypic_tabRep_eq_bot hle) ⟨_, isoPart_mem h.invariant x, rfl⟩
  have π_eq : (π κ).map Int.cast *ᵥ x = (π κ).map Int.cast *ᵥ isoPart ρ X (lam κ) x := by
    obtain ⟨s, hs, decomposition⟩ := exists_sum_isoPart (F := F) h.invariant
    conv_lhs => rw [← decomposition x hx, mulVec_sum]
    refine Finset.sum_eq_single _ (fun _ _ => others) fun hκs => absurd ?_ hκ
    rw [(Submodule.eq_bot_iff _).1 (hs _ hκs) _ (h.hom κ), Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
  exact ⟨κ, rfl, π_eq.trans (agree.trans R_eq), R_eq ▸ hκ⟩

omit [Fintype 𝒦] in
/-- A weak Weyl filtration, carried along a permutation `g` of the factors. -/
private theorem IsWeylFil.permute {ι' τ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype τ'] [DecidableEq τ']
    {ρ' : Rep δ ι'} {X' : Submodule ℚ (ι' → ℚ)} {d' : τ' → ℕ} {e' : Word δ d' ≃ ι'} (h : IsWeylFil ρ e X lam R π)
    {f : ι' ≃ ι} (hf : ρ'.Reindex ρ f) (he : (wordRep δ d').Reindex ρ' e') (hi : ρ'.Invariant X')
    (hX : ∀ y, y ∈ X' ↔ y ∘ f.symm ∈ X) (g : τ ≃ τ') (hd : ∀ i, d' (g i) = d i)
    (hg : ∀ B i, (e.symm (f (e' B)) i).1 = (B (g i)).1) :
    IsWeylFil ρ' e' X' lam (fun κ => (R κ).submatrix id f) fun κ => (π κ).submatrix id f := by
  refine ⟨he, hi, fun κ => Hom.submatrix (h.hom κ) hf (.refl _) (projOf_eq_submatrix hX) rfl, fun κ => ?_,
    fun y hy => ?_, fun κ y hy => ?_⟩
  · refine (h.elementary κ).of_bijective g.bijective Function.bijective_id hd (fun _ => rfl) fun A B => ?_
    exact congrArg (π κ A) (e.symm_apply_eq.1 (Word.ext (hg B)))
  · simp only [hX, submatrix_mulVec_equiv, Function.comp_id]
    exact (f.arrowCongr' (Equiv.refl ℚ)).existsUnique_congr_right.2 (h.existsUnique y hy)
  · simp only [mem_filLE, hX, ← submatrix_map, submatrix_mulVec_equiv, Function.comp_id] at hy ⊢
    exact h.agree κ _ (mem_filLE.2 hy)

/-- Proof of Corollary 25.6, `j = 1`: the single triple `(ν, 1, 1)`; the identity of `V_ν` is the projection `pr ν`. -/
private theorem isWeylFil_single (ν : Shape δ) :
    IsWeylFil (tabRep ν) (.refl _) (V ν ℚ) (fun _ : Unit => ν) (fun _ => pr ν) fun _ => 1 where
  reindex := .refl _
  invariant := invariant_VW
  hom _ := ⟨isEquivariant_pr ν, pr_mul_self ν, pr_mul_self ν⟩
  elementary _ := .one
  existsUnique y hy :=
    ⟨y (), ⟨hy (), fun _ => projOf_mulVec (hy ())⟩, fun x hx => (projOf_mulVec hx.1).symm.trans (hx.2 ())⟩
  agree _ x hx := by rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, pr, projOf_mulVec hx.1]

/-- Proof of Corollary 25.6: a shape `λ ≤ j ν` is not zero if `ν ≠ 0` and `j ≥ 1`. -/
theorem ne_zero_of_le_smul {ν μ : Shape δ} (hν : ν ≠ 0) {j : ℕ} (hj : 1 ≤ j) (h : μ ≤ j • ν) : μ ≠ 0 := by
  rintro rfl
  have := Dom.sum_eq h
  simp only [Shape.coe_zero, Shape.coe_smul, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_const_zero,
    ← Finset.mul_sum] at this
  exact hν (Shape.size_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (by omega)))

/-- PAPER. Corollary 25.6. -/
theorem exists_isWeylFil_pow {ν : Shape δ} (hν : ν ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∃ (𝒜 : Type) (_ : Fintype 𝒜) (_ : LinearOrder 𝒜) (lam : 𝒜 → Shape δ)
      (R : ∀ α, Matrix (Tab (lam α)) (Fin j → Tab ν) ℚ) (π : ∀ α, Matrix (Tab (lam α)) (Fin j → Tab ν) ℤ),
      IsWeylFil ((tabRep ν).pow j) (Word.sigmaEquiv fun _ : Fin j => ν.len) (tensorPowerSpan (V ν ℚ) j) lam R π ∧
        ∀ α, lam α ≤ j • ν ∧ NormSqLe (R α) ((ν.ddProd : ℝ) ^ (j - 1)) := by
  have he (j) : (wordRep δ _).Reindex ((tabRep ν).pow j) (Word.sigmaEquiv fun _ : Fin j => ν.len) :=
    reindex_sigmaEquiv fun _ : Fin j => ν.len
  induction j, hj using Nat.le_induction with
  | base =>
    exact ⟨_, inferInstance, _, _, _, _, (isWeylFil_single ν).permute (Rep.reindex_pow_one _) (he 1)
      (.pi fun _ => invariant_VW) (fun _ => mem_tensorSpanOfFamily_unique) (Equiv.uniqueSigma fun _ : Fin 1 => _).symm
      (fun _ => rfl) fun _ _ => rfl,
      fun _ => ⟨(one_nsmul ν).ge, pow_zero (ν.ddProd : ℝ) ▸ (normSqLe_projOf _).submatrix _⟩⟩
  | succ j hj ih =>
    obtain ⟨𝒦, _, _, lam, R, π, h, hb⟩ := ih
    let g : Fin ν.cols ⊕ (Σ _ : Fin j, Fin ν.cols) ≃ Σ _ : Fin (j + 1), Fin ν.cols :=
      ⟨Sum.elim (⟨0, ·⟩) fun p => ⟨p.1.succ, p.2⟩, fun p => Fin.cases (.inl p.2) (fun k => .inr ⟨k, p.2⟩) p.1,
        by rintro (_ | _) <;> rfl, fun ⟨k, _⟩ => by cases k using Fin.cases <;> rfl⟩
    have ne_zero (κ) : lam κ ≠ 0 := ne_zero_of_le_smul hν hj (hb κ).1
    have pair (κ) := (Tensor.product ν (ne_zero κ)).2
    refine ⟨_, inferInstance, _, _, _, _, (h.compose ν pair).permute
      (Rep.reindex_pow_succ _ j) (he _) (.pi fun _ => invariant_VW) (fun _ => mem_tensorSpanOfFamily_succ) g
      (by rintro (_ | _) <;> rfl) (by rintro _ (_ | _) <;> rfl), fun ⟨κ, α⟩ => ⟨?shape, .submatrix ?norm _⟩⟩
    case shape =>
      calc α.shape ≤ ν + lam κ := ((Tensor.product_shapes ν (ne_zero κ)).1 α).1
        _ ≤ ν + j • ν := (Dom.refl _).add (hb κ).1
        _ = (j + 1) • ν := (succ_nsmul' ν j).symm
    case norm =>
      have first_factor : NormSqLe α.R ν.ddProd :=
        normSqLe_of_stdNorm ((pair κ).hom α).2.1 (Tensor.product_norms (ne_zero κ) α).2.2
      rw [show j + 1 - 1 = j - 1 + 1 by omega, pow_succ']
      exact first_factor.mul (hb κ).2.one_kronecker (Int.cast_nonneg_iff.2 ν.ddProd_pos.le)

end QL
