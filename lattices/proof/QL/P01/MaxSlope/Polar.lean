/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MaxSlope.Weight
import Mathlib.Algebra.MvPolynomial.Funext
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Irreducible
public import QL.P01.Weyl.Word
import QL.P01.Weyl.Tab
import QL.P01.Absolute.Ideal
import QL.LinAlg.Tensor.Family

/-! # From invariant polynomials to isotypic components (proof of Proposition 25.14 (b))

A tensor representation `X(ℂ)`, such as `V_ν`, is a rational representation in a basis (`Polar.subrep`). A vector `v` of
`X(ℂ)` has the coordinates `coordMat X *ᵥ v`, and a functional `χ` on `X(ℂ)` has the value `χ ⬝ᵥ coordMat X *ᵥ v` at
`v`. -/

public section

namespace QL.Polar

open Matrix hiding inv_zpow'

variable {δ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rep δ ι} {X : Submodule ℚ (ι → ℚ)}

/-! ## Subrepresentations in a basis; Step 1 -/

/-- The indices of a basis of `X(ℂ)`. -/
abbrev BasisIndex {ι : Type} (X : Submodule ℚ (ι → ℚ)) : Type := Fin (Module.finrank ℂ (extQ ℂ X))

/-- The matrix whose columns are a basis of `X(ℂ)`. -/
noncomputable abbrev basisMat (X : Submodule ℚ (ι → ℚ)) : Matrix ι (BasisIndex X) ℂ := subMat (extQ ℂ X)

/-- The coordinates in this basis, of the projection of a vector onto `X(ℂ)`. -/
noncomputable def coordMat (X : Submodule ℚ (ι → ℚ)) : Matrix (BasisIndex X) ι ℂ :=
  LinearMap.toMatrix' ((Module.finBasis ℂ (extQ ℂ X)).equivFun.toLinearMap ∘ₗ
    ((projOf X).map Rat.cast).mulVecLin.codRestrict _ (projOf_mulVec_mem_extQ X))

theorem basisMat_mul_coordMat : basisMat X * coordMat X = (projOf X).map Rat.cast := ext_iff_mulVec.2 fun x => by
  simp [← mulVec_mulVec, subMat, coordMat]
  rfl

theorem basisMat_mulVec_coordMat {v : ι → ℂ} (hv : v ∈ extQ ℂ X) : basisMat X *ᵥ coordMat X *ᵥ v = v := by
  rw [mulVec_mulVec, basisMat_mul_coordMat, mem_extQ_iff.1 hv]

theorem coordMat_mul_basisMat : coordMat X * basisMat X = 1 := ext_iff_mulVec.2 fun c => subMat_injective _ <| by
  rw [← mulVec_mulVec, one_mulVec, basisMat_mulVec_coordMat (v := basisMat X *ᵥ c) ((range_subMat _).le ⟨c, rfl⟩)]

private theorem coordMat_mul_mat (hX : ρ.Invariant X) (γ : Matrix (Fin δ) (Fin δ) ℂ) :
    coordMat X * ρ.mat γ * basisMat X * coordMat X = coordMat X * ρ.mat γ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, basisMat_mul_coordMat, ← hX.isEquivariant_projOf.map_ratCast.mul_mat,
    ← basisMat_mul_coordMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, coordMat_mul_basisMat, Matrix.one_mul]

/-- The representation of `GL_δ(ℂ)` on `X(ℂ)`, in a basis. -/
noncomputable def subrep (hX : ρ.Invariant X) : RatRep δ (BasisIndex X) where
  act :=
    { toFun g := coordMat X * ρ.mat g.1 * basisMat X
      map_one' := by rw [Units.val_one, ρ.mat_one, Matrix.mul_one, coordMat_mul_basisMat]
      map_mul' g g' := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, coordMat_mul_mat hX, Units.val_mul, ρ.mat_mul, ← Matrix.mul_assoc] }
  regular i j := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, mul_apply, Finset.sum_mul, mul_comm (coordMat X _ _), mul_assoc]
    have := sum_mem (S := regularFun δ) fun b (_ : b ∈ Finset.univ) => sum_mem fun a (_ : a ∈ Finset.univ) =>
      Subalgebra.smul_mem _ (ρ.toRat.regular a b) (coordMat X i a * basisMat X b j)
    convert this using 2
    simp [Rep.toRat, mul_comm]

theorem subrep_mul_coordMat (hX : ρ.Invariant X) (g : GL (Fin δ) ℂ) :
    (subrep hX).act g * coordMat X = coordMat X * ρ.mat g.1 :=
  coordMat_mul_mat hX _

theorem basisMat_mul_subrep (hX : ρ.Invariant X) (g : GL (Fin δ) ℂ) :
    basisMat X * (subrep hX).act g = ρ.mat g.1 * basisMat X := by
  change basisMat X * (coordMat X * ρ.mat g.1 * basisMat X) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, basisMat_mul_coordMat, hX.isEquivariant_projOf.map_ratCast.mul_mat,
    ← basisMat_mul_coordMat, Matrix.mul_assoc, Matrix.mul_assoc, coordMat_mul_basisMat, Matrix.mul_one]

/-- `θ(t) v → 0` in `X(ℂ)` implies `θ(t) v → 0` in the ambient space. -/
theorem contracts_of_subrep (hX : ρ.Invariant X) {θ : OnePS δ} {v : ι → ℂ} (hv : v ∈ extQ ℂ X)
    (h : (subrep hX).Contracts θ (coordMat X *ᵥ v)) : ρ.toRat.Contracts θ v := by
  refine (tendsto_mulVec_zero (basisMat X) h).congr fun t => ?_
  rw [mulVec_mulVec, basisMat_mul_subrep, ← mulVec_mulVec, basisMat_mulVec_coordMat hv]
  rfl

/-- The pairing of a representation and its dual is invariant. -/
private theorem dual_dotProduct (σ : RatRep δ ι) (g : GL (Fin δ) ℂ) (χ v : ι → ℂ) :
    (σ.dual.act g *ᵥ χ) ⬝ᵥ (σ.act g *ᵥ v) = χ ⬝ᵥ v := by
  change ((σ.act _)ᵀ *ᵥ χ) ⬝ᵥ _ = _
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]

section Component

variable (ρ) (B : GL (Fin δ) ℂ) (n : Fin δ → ℤ) {θ : OnePS δ} {s : ℤ}

/-- The projection onto the span of the weight vectors `ρ(B) e_i` whose weights `σ` have `⟨σ, n⟩ = s`. -/
private noncomputable def component (s : ℤ) : Matrix ι ι ℂ :=
  ρ.mat B.1 * diagonal (fun i => if ∑ a, ρ.wt i a * n a = s then 1 else 0) * ρ.mat (B⁻¹).1

private theorem sum_component : ∑ s ∈ Finset.univ.image fun i => ∑ a, ρ.wt i a * n a, component ρ B n s = 1 := by
  have sum_diagonal : ∑ s ∈ Finset.univ.image fun i => ∑ a, ρ.wt i a * n a,
      diagonal (fun i => if ∑ a, ρ.wt i a * n a = s then (1 : ℂ) else 0) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.sum_apply, hij, one_apply]
  simp only [component, ← Finset.sum_mul, ← Finset.mul_sum, sum_diagonal]
  rw [Matrix.mul_one, ← ρ.mat_mul, B.mul_inv, ρ.mat_one]

variable {ρ B n}

private theorem conj_mul_conj (d d' : ι → ℂ) :
    ρ.mat B.1 * diagonal d * ρ.mat (B⁻¹).1 * (ρ.mat B.1 * diagonal d' * ρ.mat (B⁻¹).1) =
      ρ.mat B.1 * diagonal (d * d') * ρ.mat (B⁻¹).1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ρ.mat (B⁻¹).1), ← ρ.mat_mul, B.inv_mul, ρ.mat_one, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]
  rfl

/-- On the range of the projection `θ(t)` acts as `t^s`. -/
private theorem mat_mul_component (h : θ.DiagIn B n) (t : ℂˣ) :
    ρ.mat (θ.hom t).1 * component ρ B n s = (t : ℂ) ^ s • component ρ B n s := by
  rw [h.mat_eq, component, conj_mul_conj, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  congr 3
  ext i
  by_cases hi : ∑ a, ρ.wt i a * n a = s <;> simp [hi]

private theorem component_mul_mat (h : θ.DiagIn B n) (t : ℂˣ) :
    component ρ B n s * ρ.mat (θ.hom t).1 = (t : ℂ) ^ s • component ρ B n s := by
  rw [← mat_mul_component h, h.mat_eq, component, conj_mul_conj, conj_mul_conj, mul_comm (_ : ι → ℂ)]

private theorem minWt_le_of_component {z : ι → ℂ} (hz : component ρ B n s *ᵥ z ≠ 0) :
    ρ.minWt B (fun a => n a) z ≤ s := by
  have ne : diagonal (fun i => if ∑ a, ρ.wt i a * n a = s then (1 : ℂ) else 0) *ᵥ ρ.coords B z ≠ 0 :=
    fun h0 => hz (by simp only [component, ← mulVec_mulVec, h0, mulVec_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  rw [mulVec_diagonal] at hi
  rw [← (ite_ne_right_iff.1 (left_ne_zero_of_mul hi)).1, ← wtDot_intCast]
  exact Rep.minWt_le (right_ne_zero_of_mul hi)

end Component

/-- Proof of Proposition 25.14 (b), Step 1: `χ_s(𝗉_s') = 0` unless `s + s' = 0`. -/
private theorem dotProduct_eq_zero {σ : RatRep δ ι} {θ : OnePS δ} {χ p : ι → ℂ} {s s' : ℤ}
    (hχ : ∀ t : ℂˣ, σ.dual.act (θ.hom t) *ᵥ χ = (t : ℂ) ^ s • χ)
    (hp : ∀ t : ℂˣ, σ.act (θ.hom t) *ᵥ p = (t : ℂ) ^ s' • p) (h : s + s' ≠ 0) : χ ⬝ᵥ p = 0 := by
  refine by_contra fun h0 => h (eq_of_forall_zpow_eq fun t => ?_)
  have invariant := dual_dotProduct σ (θ.hom t) χ p
  rw [hχ, hp, smul_dotProduct, dotProduct_smul, smul_smul, ← zpow_add₀ t.ne_zero, smul_eq_mul] at invariant
  exact (mul_eq_right₀ h0).1 invariant

/-- If `θ(t)` acts on `x ≠ 0` as `t^s` and `θ(t) x → 0`, then `s > 0`. -/
private theorem pos_of_contracts {σ : RatRep δ ι} {θ : OnePS δ} {x : ι → ℂ} {s : ℤ} (h0 : x ≠ 0)
    (hx : ∀ t : ℂˣ, σ.act (θ.hom t) *ᵥ x = (t : ℂ) ^ s • x) (h : σ.Contracts θ x) : 0 < s := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  exact tendsto_zpow_mul_iff.1 (by simpa [hx] using tendsto_pi_nhds.1 h i) hi

/-- Proof of Proposition 25.14 (b), Step 1, second half: if `χ(𝗉) ≠ 0` and `θ(t) χ → 0`, then `w(𝗉, [θ]) < 0`. -/
theorem hmWeight_neg {μ : Shape δ} {X : Submodule ℚ (Tab μ → ℚ)} (hX : (tabRep μ).Invariant X) {θ : OnePS δ}
    {p : Tab μ → ℂ} (hp : p ∈ extQ ℂ X) {χ : BasisIndex X → ℂ} (h0 : χ ⬝ᵥ coordMat X *ᵥ p ≠ 0)
    (hχ : (subrep hX).dual.Contracts θ χ) : (tabRep μ).hmWeight p θ.flag < 0 := by
  obtain ⟨B, n, h⟩ := θ.exists_diagIn
  rw [h.flag_eq, (WFlag.compatible_ofBasis _ _).hmWeight_wordRep, WFlag.coord_ofBasis]
  let S := Finset.univ.image fun i => ∑ a, (tabRep μ).wt i a * n a
  let E (s : ℤ) := coordMat X * component (tabRep μ) B n s * basisMat X
  have sum_E : ∑ s ∈ S, E s = 1 := by
    simp only [E, S, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_component, Matrix.mul_one, coordMat_mul_basisMat]
  have act_mul (s) (t : ℂˣ) : (subrep hX).act (θ.hom t) * E s = (t : ℂ) ^ s • E s := by
    simp only [E, ← Matrix.mul_assoc, subrep_mul_coordMat]
    rw [Matrix.mul_assoc (coordMat X), mat_mul_component h, Matrix.mul_smul, Matrix.smul_mul]
  have mul_act (s) (t : ℂˣ) : E s * (subrep hX).act (θ.hom t) = (t : ℂ) ^ s • E s := by
    simp only [E, Matrix.mul_assoc, basisMat_mul_subrep]
    rw [← Matrix.mul_assoc (component _ B n s), component_mul_mat h, Matrix.smul_mul, Matrix.mul_smul]
  have dual_act (t) : (subrep hX).dual.act (θ.hom t) = ((subrep hX).act (θ.hom t⁻¹))ᵀ := by
    rw [map_inv]
    rfl
  let pPart (s : ℤ) := E s *ᵥ coordMat X *ᵥ p
  let χPart (s : ℤ) := (E (-s))ᵀ *ᵥ χ
  have act_p (s) (t : ℂˣ) : (subrep hX).act (θ.hom t) *ᵥ pPart s = (t : ℂ) ^ s • pPart s := by
    rw [mulVec_mulVec, act_mul, smul_mulVec]
  have act_χ (s) (t : ℂˣ) : (subrep hX).dual.act (θ.hom t) *ᵥ χPart s = (t : ℂ) ^ s • χPart s := by
    rw [dual_act, mulVec_mulVec, ← transpose_mul, mul_act, transpose_smul, smul_mulVec, Units.val_inv_eq_inv_val,
      inv_zpow', neg_neg]
  have sum_p : coordMat X *ᵥ p = ∑ s ∈ S, pPart s := by rw [← sum_mulVec, sum_E, one_mulVec]
  have sum_χ : χ = ∑ s ∈ S, χPart (-s) := by
    simp only [χPart, neg_neg, ← sum_mulVec, ← transpose_sum, sum_E, transpose_one, one_mulVec]
  rw [sum_p, sum_χ, sum_dotProduct] at h0
  obtain ⟨s, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  rw [dotProduct_sum] at h0
  obtain ⟨s', -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain rfl : s = s' := by_contra fun hs => h0 (dotProduct_eq_zero (act_χ _) (act_p _) (by omega))
  have neg_pos : 0 < -s := by
    refine pos_of_contracts (fun e => h0 (by rw [e, zero_dotProduct])) (act_χ _) ?_
    simpa only [RatRep.Contracts, χPart, dual_act, mulVec_mulVec, ← transpose_mul, act_mul, mul_act]
      using tendsto_mulVec_zero (E (- -s))ᵀ hχ
  have part_ne : component (tabRep μ) B n s *ᵥ p ≠ 0 := fun e => h0 <| by
    simp only [pPart, E, ← mulVec_mulVec, basisMat_mulVec_coordMat hp, e, mulVec_zero, dotProduct_zero]
  calc _ ≤ (s : ℝ) := minWt_le_of_component part_ne
    _ < 0 := mod_cast Int.neg_pos.1 neg_pos

/-! ## Steps 2 and 3

A polynomial that is homogeneous of degree `j` in `v` and of degree `j'` in `η` is written `η^(⊗ j') ⬝ᵥ M v^(⊗ j)` with
a matrix `M`. In characteristic 0 the symmetric power `Sym^j' Y` is the space of symmetric tensors in `Y^(⊗ j')`, the
span of the powers `v^(⊗ j')` (`Polar.symPower`); a tensor `F` is the polynomial `η ↦ F(η) = η^(⊗ j')(F)` on `Y^∨`
(`Polar.valueAt`). -/

variable {j j' : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {ρ' : Rep δ κ} {Y : Submodule ℚ (κ → ℚ)}

/-! ### Step 2 -/

/-- A monomial of degree `j` is a coordinate of the `j`-th tensor power. -/
private theorem exists_vpow_apply {ι : Type} [Fintype ι] {d : ι → ℕ} (h : ∑ i, d i = j) :
    ∃ a : Fin j → ι, ∀ v : ι → ℂ, tensorPowerVector v j a = ∏ i, v i ^ d i := by
  have e : (Σ i, Fin (d i)) ≃ Fin j := Fintype.equivFinOfCardEq (by simpa using h)
  refine ⟨fun r => (e.symm r).1, fun v => ?_⟩
  rw [tensorPowerVector, tensorOfFamily_apply, e.symm.prod_comp fun p => v p.1, Fintype.prod_sigma]
  simp

/-- The polynomial `(v, η) ↦ η^(⊗ j') ⬝ᵥ M v^(⊗ j)` on `σ ⊕ σ'^∨` is invariant. -/
@[expose] def IsInvariant (σ : RatRep δ ι) (σ' : RatRep δ κ) (M : Matrix (Fin j' → κ) (Fin j → ι) ℂ) : Prop :=
  ∀ (g : GL (Fin δ) ℂ) v η,
    tensorPowerVector (σ'.dual.act g *ᵥ η) j' ⬝ᵥ M *ᵥ tensorPowerVector (σ.act g *ᵥ v) j =
      tensorPowerVector η j' ⬝ᵥ M *ᵥ tensorPowerVector v j

open MvPolynomial in
/-- Proof of Proposition 25.14 (b), Step 2: the components of `I` that are homogeneous of degree `j` in `v` and of
degree `j'` in `η` are invariant, and one of them does not vanish at `(y, χ)`. -/
theorem exists_bihomogeneous {σ : RatRep δ ι} {σ' : RatRep δ κ} {n : ℕ} {I : MvPolynomial (ι ⊕ κ) ℂ}
    (hI : I.IsHomogeneous n) (hinv : (σ.sum σ'.dual).IsInvariant I) {y : ι → ℂ} {χ : κ → ℂ}
    (h0 : eval (Sum.elim y χ) I ≠ 0) : ∃ (j j' : ℕ) (M : Matrix (Fin j' → κ) (Fin j → ι) ℂ),
      j + j' = n ∧ tensorPowerVector χ j' ⬝ᵥ M *ᵥ tensorPowerVector y j ≠ 0 ∧ IsInvariant σ σ' M := by
  let Q (v : ι → ℂ) (η : κ → ℂ) : Polynomial ℂ := ∑ d ∈ I.support, Polynomial.monomial (∑ i, d (.inl i))
    (I.coeff d * ((∏ i, v i ^ d (.inl i)) * ∏ k, η k ^ d (.inr k)))
  have eval_Q (v η s) : (Q v η).eval s = eval (Sum.elim (s • v) η) I := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, eval_eq', Fintype.prod_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have degree_add {d} (hd : d ∈ I.support) : ∑ i, d (.inl i) + ∑ k, d (.inr k) = n := by
    rw [← Fintype.sum_sum_type, ← Finsupp.degree_eq_sum]
    exact by_contra fun h => mem_support_iff.1 hd (hI.coeff_eq_zero h)
  obtain ⟨j, hj⟩ : ∃ j, (Q y χ).coeff j ≠ 0 := by
    by_contra! h
    exact h0 (by rw [← one_smul ℂ y, ← eval_Q, Polynomial.ext (q := 0) h, Polynomial.eval_zero])
  have monomial_eq (d) (h : d ∈ I.support) : ∃ Ψ : Matrix (Fin (n - j) → κ) (Fin j → ι) ℂ, ∀ v η,
      tensorPowerVector η (n - j) ⬝ᵥ Ψ *ᵥ tensorPowerVector v j = (Polynomial.monomial (∑ i, d (.inl i))
        (I.coeff d * ((∏ i, v i ^ d (.inl i)) * ∏ k, η k ^ d (.inr k)))).coeff j := by
    simp only [Polynomial.coeff_monomial]
    split_ifs with e
    · obtain ⟨a, ha⟩ := exists_vpow_apply e
      obtain ⟨b, hb⟩ := exists_vpow_apply (d := fun k => d (.inr k)) (j := n - j) (by have := degree_add h; omega)
      refine ⟨single b a (I.coeff d), fun v η => ?_⟩
      rw [single_mulVec, ← ha, ← hb]
      simp [Function.update_apply, dotProduct, mul_comm, mul_assoc]
    · exact ⟨0, by simp⟩
  choose! Ψ hΨ using monomial_eq
  have coeff_Q (v η) : tensorPowerVector η (n - j) ⬝ᵥ (∑ d ∈ I.support, Ψ d) *ᵥ tensorPowerVector v j =
      (Q v η).coeff j := by
    rw [sum_mulVec, dotProduct_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun d h => hΨ d h v η
  refine ⟨j, n - j, _, ?_, coeff_Q y χ ▸ hj, fun g v η => ?_⟩
  · rw [Polynomial.finsetSum_coeff] at hj
    obtain ⟨d, h, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have := degree_add h
    rw [Polynomial.coeff_monomial, ite_ne_right_iff] at h'
    omega
  · rw [coeff_Q, coeff_Q]
    refine congrArg (fun p : Polynomial ℂ => p.coeff j) (Polynomial.funext fun s => ?_)
    rw [eval_Q, eval_Q, ← hinv g (Sum.elim (s • v) η), ← mulVec_smul]
    congr 2
    simp [RatRep.sum, fromBlocks_mulVec]

private theorem vpow_smul {ι : Type} (c : ℂ) (v : ι → ℂ) :
    tensorPowerVector (c • v) j = c ^ j • tensorPowerVector v j :=
  (tensorOfFamily.map_smul_univ (fun _ => c) fun _ => v).trans (by simp)

/-- The scalar matrix `t`. -/
noncomputable abbrev scalarGL (δ : ℕ) : ℂˣ →* GL (Fin δ) ℂ := Units.map (scalar (Fin δ)).toMonoidHom

/-- Proof of Proposition 25.14 (b), Step 2: a scalar matrix `t` acts on `V_ν` as `t^b`. -/
theorem subrep_scalarGL {ν : Shape δ} (t : ℂˣ) :
    (subrep (ρ := tabRep ν) (X := V ν ℚ) invariant_VW).act (scalarGL δ t) = (t : ℂ) ^ ν.size • 1 := by
  have e : (tabRep ν).mat (scalarGL δ t).1 = (t : ℂ) ^ ν.size • 1 := by
    rw [← wordMat_one, ← ν.sum_len_eq_size, ← wordMat_smul, smul_one_eq_diagonal]
    exact mat_wordRep _
  rw [← Matrix.mul_one (RatRep.act _ _), ← coordMat_mul_basisMat, ← Matrix.mul_assoc, subrep_mul_coordMat,
    e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Proof of Proposition 25.14 (b), Step 2: if a scalar matrix `t` acts as `t^b` on `σ` and as `t^b'` on `σ'`, hence as
`t^(-b')` on `σ'^∨`, then `b j = b' j'`. -/
theorem IsInvariant.mul_eq {σ : RatRep δ ι} {σ' : RatRep δ κ} {M : Matrix (Fin j' → κ) (Fin j → ι) ℂ}
    (h : IsInvariant σ σ' M) {b b' : ℕ} (hb : ∀ t : ℂˣ, σ.act (scalarGL δ t) = (t : ℂ) ^ b • 1)
    (hb' : ∀ t : ℂˣ, σ'.act (scalarGL δ t) = (t : ℂ) ^ b' • 1) {y : ι → ℂ} {χ : κ → ℂ}
    (h0 : tensorPowerVector χ j' ⬝ᵥ M *ᵥ tensorPowerVector y j ≠ 0) : b * j = b' * j' := by
  have hd (t : ℂˣ) : σ'.dual.act (scalarGL δ t) = ((t : ℂ) ^ b')⁻¹ • 1 := by
    change (σ'.act _)ᵀ = _
    rw [← map_inv, hb', transpose_smul, transpose_one, Units.val_inv_eq_inv_val, inv_pow]
  refine Nat.cast_injective (R := ℤ) (eq_of_forall_zpow_eq fun t => ?_)
  have e := h (scalarGL δ t) y χ
  rw [hd, hb, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, vpow_smul, vpow_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_smul, smul_eq_mul, mul_eq_right₀ h0, inv_pow, inv_mul_eq_one₀ (by simp), ← pow_mul,
    ← pow_mul] at e
  exact_mod_cast e.symm

/-! ### Step 3 -/

/-- `Sym^j X`, the span of the powers `v^(⊗ j)` of the vectors of `X`. -/
def symPower {ι : Type} (X : Submodule ℚ (ι → ℚ)) (j : ℕ) : Submodule ℚ ((Fin j → ι) → ℚ) :=
  Submodule.span ℚ ((tensorPowerVector · j) '' X)

/-- The value `F(η)` of `F ∈ Sym^j' Y` at `η ∈ Y^∨`. -/
noncomputable def valueAt (η : BasisIndex Y → ℂ) : ((Fin j' → κ) → ℂ) →ₗ[ℂ] ℂ :=
  dotProductBilin ℂ ℂ (tensorPowerVector ((coordMat Y)ᵀ *ᵥ η) j')

theorem invariant_symPower (hX : ρ.Invariant X) : (ρ.pow j).Invariant (symPower X j) := by
  refine fun γ hγ x hx => (Submodule.span_le (p := (symPower X j).comap ((ρ.pow j).mat γ).mulVecLin)).2 ?_ hx
  rintro _ ⟨v, hv, rfl⟩
  exact Submodule.subset_span ⟨_,
    hX γ hγ v hv, by rw [mulVecLin_apply, Rep.mat_pi, tensorMatrixOfFamily_mulVec_tensorOfFamily]⟩

omit [DecidableEq ι] in
open MvPolynomial in
private theorem vpow_mem_symPower {v : ι → ℂ} (hv : v ∈ extQ ℂ X) : tensorPowerVector v j ∈ extQ ℂ (symPower X j) := by
  have extend {A A' : Matrix (Fin j → ι) (Fin j → ι) ℚ}
      (h : ∀ z, A *ᵥ tensorPowerVector z j = A' *ᵥ tensorPowerVector z j) :
      A.map Rat.cast *ᵥ tensorPowerVector v j = A'.map Rat.cast *ᵥ tensorPowerVector v j := by
    ext a
    have generic : (A.map C *ᵥ tensorPowerVector MvPolynomial.X j) a =
        (A'.map C *ᵥ tensorPowerVector (MvPolynomial.X : ι → MvPolynomial ι ℚ) j) a :=
      MvPolynomial.funext fun z => by simpa [mulVec, dotProduct, tensorOfFamily_apply] using congrFun (h z) a
    simpa [mulVec, dotProduct, tensorOfFamily_apply] using congrArg (aeval v) generic
  have := extend (A := projOf (symPower X j) * tensorMatrixOfFamily fun _ => projOf X)
    (A' := tensorMatrixOfFamily fun _ => projOf X) fun z => by
    rw [← mulVec_mulVec, tensorMatrixOfFamily_mulVec_tensorOfFamily]
    exact projOf_mulVec (W := symPower X j) (Submodule.subset_span ⟨_, projOf_mulVec_mem X z, rfl⟩)
  rw [← Rat.coe_castHom, Matrix.map_mul, ← mulVec_mulVec, tensorMatrixOfFamily_map,
    tensorMatrixOfFamily_mulVec_tensorOfFamily, Rat.coe_castHom, mem_extQ_iff.1 hv] at this
  exact mem_extQ_iff.2 this

omit [Fintype ι] [DecidableEq ι] in
private theorem extQ_symPower_le : extQ ℂ (symPower X j) ≤ Submodule.span ℂ ((tensorPowerVector · j) '' extQ ℂ X) := by
  rw [symPower, extQ_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨fun i => v i, ratCast_mem_extQ hv, by ext; simp [tensorOfFamily_apply]⟩

private theorem extQ_symPower_le_powSpan {ι : Type} {X : Submodule ℚ (ι → ℚ)} :
    extQ ℂ (symPower X j) ≤ tensorPowerSpan (extQ ℂ X) j :=
  extQ_symPower_le.trans (Submodule.span_le.2 fun _ ⟨_, hv, e⟩ => e ▸ mem_multiSpan fun _ => hv)

omit [DecidableEq ι] [DecidableEq κ] in
/-- A bilinear form on `Sym^j' Y × Sym^j X` is determined by its values at powers. -/
private theorem proj_mul_proj_congr {M M' : Matrix (Fin j' → κ) (Fin j → ι) ℂ}
    (h : ∀ v ∈ extQ ℂ X, ∀ η ∈ extQ ℂ Y, tensorPowerVector η j' ⬝ᵥ M *ᵥ tensorPowerVector v j =
      tensorPowerVector η j' ⬝ᵥ M' *ᵥ tensorPowerVector v j) :
    (projOf (symPower Y j')).map Rat.cast * M * (projOf (symPower X j)).map Rat.cast =
      (projOf (symPower Y j')).map Rat.cast * M' * (projOf (symPower X j)).map Rat.cast := by
  have agree (x) (hx : x ∈ extQ ℂ (symPower X j)) (z) (hz : z ∈ extQ ℂ (symPower Y j')) :
      z ⬝ᵥ M *ᵥ x = z ⬝ᵥ M' *ᵥ x := by
    refine (Submodule.span_le (p := LinearMap.eqLocus (dotProductBilin ℂ ℂ z ∘ₗ M.mulVecLin)
      (dotProductBilin ℂ ℂ z ∘ₗ M'.mulVecLin))).2 ?_ (extQ_symPower_le hx)
    rintro _ ⟨v, hv, rfl⟩
    refine (Submodule.span_le (p := LinearMap.eqLocus ((dotProductBilin ℂ ℂ).flip (M *ᵥ tensorPowerVector v j))
      ((dotProductBilin ℂ ℂ).flip (M' *ᵥ tensorPowerVector v j)))).2 ?_ (extQ_symPower_le hz)
    rintro _ ⟨η, hη, rfl⟩
    exact h v hv η hη
  ext b a
  have := agree _ (ratCast_mem_extQ (projOf_col_mem _ a)) _ (ratCast_mem_extQ (projOf_col_mem _ b))
  rw [← transpose_projOf (symPower Y j'), Matrix.mul_assoc, Matrix.mul_assoc]
  exact this

private theorem basisMat_coordMat (η : BasisIndex Y → ℂ) : (basisMat Y)ᵀ *ᵥ (coordMat Y)ᵀ *ᵥ η = η := by
  rw [mulVec_mulVec, ← transpose_mul, coordMat_mul_basisMat, transpose_one, one_mulVec]

/-- The value at `η` of the projection of a tensor `F` onto `Sym^j' Y`. -/
private theorem valueAt_proj (η : BasisIndex Y → ℂ) (F : (Fin j' → κ) → ℂ) :
    valueAt η ((projOf (symPower Y j')).map Rat.cast *ᵥ F) = tensorPowerVector ((coordMat Y)ᵀ *ᵥ η) j' ⬝ᵥ F := by
  have mem : (coordMat Y)ᵀ *ᵥ η ∈ extQ ℂ Y := mem_extQ_iff.2 <| by
    rw [mulVec_mulVec, ← transpose_projOf_map, ← transpose_mul, ← basisMat_mul_coordMat, ← Matrix.mul_assoc,
      coordMat_mul_basisMat, Matrix.one_mul]
  change tensorPowerVector _ j' ⬝ᵥ _ = _
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_projOf_map, mem_extQ_iff.1 (vpow_mem_symPower mem)]

private theorem existsUnique_valueAt :
    (∀ F : (Fin j' → κ) → ℂ, ∃ P : MvPolynomial (BasisIndex Y) ℂ, P.IsHomogeneous j' ∧
      ∀ η, valueAt η F = MvPolynomial.aeval η P) ∧
    ∀ P : MvPolynomial (BasisIndex Y) ℂ, P.IsHomogeneous j' →
      ∃! F, F ∈ extQ ℂ (symPower Y j') ∧ ∀ η, valueAt η F = MvPolynomial.aeval η P := by
  have form (f : (Fin j' → BasisIndex Y) → ℂ) (η : BasisIndex Y → ℂ) :
      MvPolynomial.aeval η (tensForm f) = tensorPowerVector η j' ⬝ᵥ f := (aeval_tensForm f η).trans (dotProduct_comm ..)
  refine ⟨fun F => ⟨tensForm (tensorMatrixOfFamily (fun _ => coordMat Y) *ᵥ F), isHomogeneous_tensForm _, fun η => ?_⟩,
    fun P hP => ?_⟩
  · rw [form, dotProduct_mulVec, ← mulVec_transpose, tensorMatrixOfFamily_transpose,
      tensorMatrixOfFamily_mulVec_tensorOfFamily]
    rfl
  obtain ⟨f, rfl⟩ := exists_tensForm_eq hP
  refine existsUnique_of_exists_of_unique
    ⟨(projOf (symPower Y j')).map Rat.cast *ᵥ tensorMatrixOfFamily (fun _ => basisMat Y) *ᵥ f,
    projOf_mulVec_mem_extQ _ _, fun η => ?_⟩ fun F F' hF hF' => sub_eq_zero.1 ?_
  · rw [valueAt_proj, form, dotProduct_mulVec, ← mulVec_transpose, tensorMatrixOfFamily_transpose,
      tensorMatrixOfFamily_mulVec_tensorOfFamily,
      basisMat_coordMat]
  have powers : Submodule.span ℂ ((tensorPowerVector · j') '' extQ ℂ Y) ≤
      LinearMap.ker ((dotProductBilin ℂ ℂ).flip (F - F')) := by
    rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    have z_eq : (coordMat Y)ᵀ *ᵥ (basisMat Y)ᵀ *ᵥ z = z := by
      rw [mulVec_mulVec, ← transpose_mul, basisMat_mul_coordMat, transpose_projOf_map, mem_extQ_iff.1 hz]
    have zero : valueAt ((basisMat Y)ᵀ *ᵥ z) (F - F') = 0 := by rw [map_sub, hF.2, hF'.2, sub_self]
    rwa [valueAt, z_eq] at zero
  rw [← mem_extQ_iff.1 (sub_mem hF.1 hF'.1), ← transpose_projOf_map]
  exact funext fun a => powers (extQ_symPower_le (ratCast_mem_extQ (projOf_col_mem _ a)))

/-- PAPER. Proof of Proposition 25.14 (b), Step 3: `Sym^j' Y`, the span of the powers `v^(⊗ j')`, is the space of the
homogeneous polynomials of degree `j'` on `Y^∨`. In the coordinates `C` on `Y(ℂ)`, a tensor `F` defines the polynomial
`η ↦ η^(⊗ j')(F)`, and each one comes from exactly one `F ∈ Sym^j' Y`. -/
theorem exists_symPower_eq_polynomials {κ : Type} [Fintype κ] [DecidableEq κ] (Y : Submodule ℚ (κ → ℚ)) (j' : ℕ) :
    ∃ (n : ℕ) (C : Matrix (Fin n) κ ℂ), Set.BijOn C.mulVec (extQ ℂ Y) Set.univ ∧
      (∀ F : (Fin j' → κ) → ℂ, ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous j' ∧
        ∀ η, tensorPowerVector (Cᵀ *ᵥ η) j' ⬝ᵥ F = MvPolynomial.aeval η P) ∧
      ∀ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous j' →
        ∃! F, F ∈ extQ ℂ (.span ℚ ((tensorPowerVector · j') '' Y)) ∧ ∀ η, tensorPowerVector (Cᵀ *ᵥ η) j' ⬝ᵥ F =
          MvPolynomial.aeval η P := by
  refine ⟨_, coordMat Y, ⟨fun _ _ => trivial, fun v hv v' hv' same => ?_, fun x _ => ?_⟩, existsUnique_valueAt⟩
  · rw [← basisMat_mulVec_coordMat hv, ← basisMat_mulVec_coordMat hv', same]
  · exact ⟨basisMat Y *ᵥ x, (range_subMat _).le ⟨x, rfl⟩, by rw [mulVec_mulVec, coordMat_mul_basisMat, one_mulVec]⟩

/-- Proof of Proposition 25.14 (b), Step 3: an equivariant map `Ψ : X^(⊗ j) → Sym^j' Y` with
`I(v, η) = Ψ(v^(⊗ j))(η)`; here `Sym^j' Y` is the space of polynomials on `Y^∨` by
`exists_symPower_eq_polynomials`. -/
theorem IsInvariant.exists_isEquivariant {hX : ρ.Invariant X} {hY : ρ'.Invariant Y}
    {M : Matrix (Fin j' → BasisIndex Y) (Fin j → BasisIndex X) ℂ} (h : IsInvariant (subrep hX) (subrep hY) M) :
    ∃ Ψ : Matrix (Fin j' → κ) (Fin j → ι) ℂ, IsEquivariant (ρ.pow j) (ρ'.pow j') Ψ ∧
      (∀ x, Ψ *ᵥ x ∈ extQ ℂ (symPower Y j')) ∧
      ∀ v ∈ extQ ℂ X, ∀ η, tensorPowerVector η j' ⬝ᵥ M *ᵥ tensorPowerVector (coordMat X *ᵥ v) j =
        valueAt η (Ψ *ᵥ tensorPowerVector v j) := by
  let N := tensorMatrixOfFamily (fun _ : Fin j' => basisMat Y) * M * tensorMatrixOfFamily fun _ : Fin j => coordMat X
  have value (v η) :
      tensorPowerVector η j' ⬝ᵥ N *ᵥ tensorPowerVector v j =
        tensorPowerVector ((basisMat Y)ᵀ *ᵥ η) j' ⬝ᵥ M *ᵥ tensorPowerVector (coordMat X *ᵥ v) j := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, tensorMatrixOfFamily_mulVec_tensorOfFamily, dotProduct_mulVec,
      ← mulVec_transpose, tensorMatrixOfFamily_transpose,
      tensorMatrixOfFamily_mulVec_tensorOfFamily]
  have invariant (g : GL (Fin δ) ℂ) (v η) : tensorPowerVector η j' ⬝ᵥ (N * (ρ.pow j).mat g.1) *ᵥ tensorPowerVector v j =
      tensorPowerVector η j' ⬝ᵥ ((ρ'.pow j').mat g.1 * N) *ᵥ tensorPowerVector v j := by
    have act_left : coordMat X *ᵥ ρ.mat g.1 *ᵥ v = (subrep hX).act g *ᵥ coordMat X *ᵥ v := by
      rw [mulVec_mulVec, mulVec_mulVec, subrep_mul_coordMat]
    have act_right : (basisMat Y)ᵀ *ᵥ η = (subrep hY).dual.act g *ᵥ (basisMat Y)ᵀ *ᵥ ρ'.mat g.1ᵀ *ᵥ η := by
      change _ = ((subrep hY).act _)ᵀ *ᵥ _
      rw [ρ'.mat_transpose, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← transpose_mul, ← basisMat_mul_subrep hY]
      rw [← transpose_mul, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    calc _ = tensorPowerVector ((basisMat Y)ᵀ *ᵥ η) j' ⬝ᵥ M *ᵥ tensorPowerVector (coordMat X *ᵥ ρ.mat g.1 *ᵥ v) j := by
          rw [← mulVec_mulVec, Rep.mat_pi, tensorMatrixOfFamily_mulVec_tensorOfFamily, value]
      _ = tensorPowerVector ((basisMat Y)ᵀ *ᵥ ρ'.mat g.1ᵀ *ᵥ η) j' ⬝ᵥ M *ᵥ tensorPowerVector (coordMat X *ᵥ v) j := by
          rw [← h g (coordMat X *ᵥ v), ← act_left, ← act_right]
      _ = _ := by rw [← mulVec_mulVec _ _ N, Rep.dotProduct_mat_mulVec, Rep.mat_pi,
        tensorMatrixOfFamily_mulVec_tensorOfFamily, value]
  refine ⟨(projOf (symPower Y j')).map Rat.cast * N * (projOf (symPower X j)).map Rat.cast, fun γ hγ => ?_,
    fun x => ?_, fun v hv η => ?_⟩
  · obtain ⟨g, rfl⟩ := hγ
    have source := (invariant_symPower (j := j) hX).isEquivariant_projOf.map_ratCast (F := ℂ) _ g.isUnit
    have target := (invariant_symPower (j := j') hY).isEquivariant_projOf.map_ratCast (F := ℂ) _ g.isUnit
    calc _ = (projOf (symPower Y j')).map Rat.cast * (N * (ρ.pow j).mat g.1) * (projOf (symPower X j)).map
          Rat.cast := by
          simp only [Matrix.mul_assoc, source]
      _ = (projOf (symPower Y j')).map Rat.cast * ((ρ'.pow j').mat g.1 * N) * (projOf (symPower X j)).map Rat.cast :=
          proj_mul_proj_congr fun v _ η _ => invariant g v η
      _ = _ := by simp only [← Matrix.mul_assoc, target]
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact projOf_mulVec_mem_extQ _ _
  · rw [← mulVec_mulVec _ (_ * N), mem_extQ_iff.1 (vpow_mem_symPower hv), ← mulVec_mulVec _ _ N, valueAt_proj, value,
      basisMat_coordMat]

variable {B : GL (Fin δ) ℂ} {σ : Fin δ → ℕ} {lam μ : Shape δ}

/-- `x` is a vector of weight `σ` for the diagonal torus of the basis `B`. -/
@[expose] def IsWt (ρ : Rep δ ι) (B : GL (Fin δ) ℂ) (σ : Fin δ → ℕ) (x : ι → ℂ) : Prop :=
  ρ.coords B x ∈ ρ.weightSpace ℂ σ

private theorem IsWt.mat_mulVec {x : ι → ℂ} (h : IsWt ρ B σ x) {z : Fin δ → ℂ} (hz : ∀ a, z a ≠ 0) :
    ρ.mat (B.1 * diagonal z * (B⁻¹).1) *ᵥ x = (∏ a, z a ^ σ a) • x := by
  rw [ρ.mat_mul, ρ.mat_mul, ← mulVec_mulVec, ← mulVec_mulVec, ρ.mem_weightSpace_iff.1 h z hz, mulVec_smul,
    ρ.mat_mulVec_coords]

/-- A subrepresentation is spanned by its weight vectors. -/
private theorem le_of_isWt (B : GL (Fin δ) ℂ) {W P : Submodule ℂ (ι → ℂ)} (hW : ρ.Invariant W)
    (h : ∀ σ, ∀ x ∈ W, IsWt ρ B σ x → x ∈ P) : W ≤ P := fun x hx => by
  have sum_part : ∑ σ ∈ Finset.univ.image ρ.wt, ρ.part σ (ρ.coords B x) = ρ.coords B x := by
    ext i
    simp [Rep.part]
  rw [← ρ.mat_mulVec_coords B x, ← sum_part, mulVec_sum]
  refine sum_mem fun σ _ => h σ _ (hW _ B.isUnit _ (hW.part_mem (hW _ (B⁻¹).isUnit x hx) σ)) fun i hi => ?_
  rw [ρ.coords_mat_mulVec]
  exact ite_eq_right hi

/-- Proof of Proposition 25.14 (b), Step 3: a functional `χ` that vanishes on the weight spaces other than `Y[λ]` has
the weight `-λ`. -/
private theorem dual_mulVec_eq (hY : ρ'.Invariant Y) {χ : BasisIndex Y → ℂ} {l : Fin δ → ℕ}
    (hχ : ∀ σ ≠ l, ∀ v ∈ extQ ℂ Y, IsWt ρ' B σ v → χ ⬝ᵥ coordMat Y *ᵥ v = 0) {z : Fin δ → ℂ} (hz : ∀ a, z a ≠ 0)
    {g : GL (Fin δ) ℂ} (hg : g.1 = B.1 * diagonal z * (B⁻¹).1) :
    (subrep hY).dual.act g *ᵥ χ = (∏ a, z a ^ l a)⁻¹ • χ := by
  have eigen : extQ ℂ Y ≤ LinearMap.eqLocus (dotProductBilin ℂ ℂ χ ∘ₗ (coordMat Y * ρ'.mat g.1).mulVecLin)
      ((∏ a, z a ^ l a) • dotProductBilin ℂ ℂ χ ∘ₗ (coordMat Y).mulVecLin) := le_of_isWt B hY.extQ fun σ v hv hσ => by
    change χ ⬝ᵥ _ *ᵥ v = (∏ a, z a ^ l a) • (χ ⬝ᵥ _ *ᵥ v)
    rw [← mulVec_mulVec, hg, hσ.mat_mulVec hz, mulVec_smul, dotProduct_smul]
    by_cases e : σ = l
    · rw [e]
    · rw [hχ σ e v hv hσ, smul_zero, smul_zero]
  have inverse : (subrep hY).dual.act g⁻¹ *ᵥ χ = (∏ a, z a ^ l a) • χ := dotProduct_eq _ _ fun c => by
    have : χ ⬝ᵥ _ *ᵥ _ = (∏ a, z a ^ l a) • (χ ⬝ᵥ _ *ᵥ _) :=
      eigen (x := basisMat Y *ᵥ c) ((range_subMat _).le ⟨c, rfl⟩)
    rw [← subrep_mul_coordMat hY, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, coordMat_mul_basisMat, Matrix.mul_one,
      one_mulVec] at this
    rw [smul_dotProduct, ← this, ← dual_dotProduct _ g, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  rw [eq_inv_smul_iff₀ (Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hz a)), ← mulVec_smul, ← inverse,
    mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]

/-- Proof of Proposition 25.14 (b), Step 3: `F(χ) = 0` for weight vectors `F` of a weight other than `j' λ`. -/
private theorem valueAt_eq_zero_of_isWt (hY : ρ'.Invariant Y) {χ : BasisIndex Y → ℂ} {l : Fin δ → ℕ}
    (hχ : ∀ σ ≠ l, ∀ v ∈ extQ ℂ Y, IsWt ρ' B σ v → χ ⬝ᵥ coordMat Y *ᵥ v = 0) {F : (Fin j' → κ) → ℂ}
    (hF : IsWt (ρ'.pow j') B σ F) (hσ : σ ≠ j' • l) : valueAt χ F = 0 := by
  refine by_contra fun h0 => hσ (eq_of_prod_pow_eq (F := ℂ) fun z hz => ?_)
  obtain ⟨g, hg⟩ : IsUnit (B.1 * diagonal z * (B⁻¹).1) :=
    (B.isUnit.mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => (hz a).isUnit))).mul (B⁻¹).isUnit
  have cancel : ρ'.mat g.1ᵀ *ᵥ (coordMat Y)ᵀ *ᵥ (subrep hY).dual.act g *ᵥ χ = (coordMat Y)ᵀ *ᵥ χ := by
    change _ *ᵥ _ *ᵥ ((subrep hY).act _)ᵀ *ᵥ χ = _
    rw [ρ'.mat_transpose, mulVec_mulVec, mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← subrep_mul_coordMat hY]
    rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  have invariant : valueAt ((subrep hY).dual.act g *ᵥ χ) ((ρ'.pow j').mat g.1 *ᵥ F) = valueAt χ F := by
    change tensorPowerVector _ _ ⬝ᵥ _ = tensorPowerVector _ _ ⬝ᵥ F
    rw [Rep.dotProduct_mat_mulVec, Rep.mat_pi, tensorMatrixOfFamily_mulVec_tensorOfFamily, cancel]
  rw [dual_mulVec_eq hY hχ hz hg, hg, hF.mat_mulVec hz, map_smul] at invariant
  change _ • (tensorPowerVector _ _ ⬝ᵥ F) = _ at invariant
  rw [mulVec_smul, vpow_smul, smul_dotProduct, smul_smul] at invariant
  have factor := (mul_eq_right₀ h0).1 invariant
  rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hz a)))] at factor
  simp [factor, ← Finset.prod_pow, ← pow_mul, mul_comm]

/-- Proof of Proposition 25.14 (b), Step 3: the weights of `Sym^j' Y` are sums of `j'` weights of `Y`. -/
private theorem exists_eq_sum_wt (hY : ρ'.Invariant Y) {F : (Fin j' → κ) → ℂ} (hF : F ∈ extQ ℂ (symPower Y j'))
    (h0 : F ≠ 0) (hσ : F ∈ (ρ'.pow j').weightSpace ℂ σ) : ∃ s : Fin j' → Fin δ → ℕ,
      (∀ r, ∃ v ∈ extQ ℂ Y, v ≠ 0 ∧ v ∈ ρ'.weightSpace ℂ (s r)) ∧ σ = ∑ r, s r := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨x, hx, hxa⟩ : ∃ x : Fin j' → κ → ℂ, (∀ r, x r ∈ extQ ℂ Y) ∧ ∏ r, x r (a r) ≠ 0 := by
    by_contra! h
    refine ha ((Submodule.span_le (p := LinearMap.ker (LinearMap.proj a))).2 ?_ (extQ_symPower_le_powSpan hF))
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  refine ⟨fun r => ρ'.wt (a r),
    fun r => ⟨_, hY.extQ.part_mem (hx r) (ρ'.wt (a r)), fun e => ?_, fun _ hi => ite_eq_right hi⟩,
    by_contra fun e => ha (hσ a (Ne.symm e))⟩
  exact Finset.prod_ne_zero_iff.1 hxa r (Finset.mem_univ r) (by simpa [Rep.part] using congrFun e (a r))

/-- Proof of Proposition 25.14 (b), Step 3: the weights of `Sym^j' V_λ` are at most `j' λ`. -/
private theorem dom_of_mem_symPower {F : (Fin j' → Tab lam) → ℂ} (hF : F ∈ extQ ℂ (symPower (V lam ℚ) j')) (h0 : F ≠ 0)
    (hσ : F ∈ ((tabRep lam).pow j').weightSpace ℂ σ) : Dom σ ⇑(j' • lam) := by
  obtain ⟨s, hs, rfl⟩ := exists_eq_sum_wt invariant_VW hF h0 hσ
  have h (r) : Dom (s r) lam := by
    obtain ⟨v, -, h0, hv⟩ := hs r
    obtain ⟨A, hA⟩ := Function.ne_iff.1 h0
    exact (by_contra fun e => hA (hv A e) : (tabRep lam).wt A = s r) ▸ Tab.dom_wt A
  have := Finset.sum_induction (fun r => (s r, ⇑lam)) (fun p => Dom p.1 p.2) (fun _ _ => Dom.add) (Dom.refl _)
    fun r (_ : r ∈ Finset.univ) => h r
  simpa [Prod.fst_sum, Prod.snd_sum] using this

/-- The weights of a `μ`-isotypic component are at most `μ`. -/
private theorem dom_of_mem_isotypic {W : Submodule ℂ (ι → ℂ)} {x : ι → ℂ} (hx : x ∈ isotypic ρ W μ) {i : ι}
    (h0 : x i ≠ 0) : Dom (ρ.wt i) μ := by
  refine by_contra fun h => h0 (isotypic_le_of_isCopy (P := LinearMap.ker (LinearMap.proj (R := ℂ) i))
    (fun A hA v _ => ?_) hx)
  refine Finset.sum_eq_zero fun T _ => mul_eq_zero_of_left (by_contra fun e => h ?_) _
  exact hA.equivariant.wt_eq e ▸ Tab.dom_wt T

/-- Proof of Proposition 25.14 (b), Step 3: the weight `j' λ` occurs in the `(j' λ)`-isotypic component only. -/
private theorem eq_of_mem_isotypic {F : (Fin j' → Tab lam) → ℂ}
    (hF : F ∈ isotypic ((tabRep lam).pow j') (extQ ℂ (symPower (V lam ℚ) j')) μ) (h0 : F ≠ 0)
    (hσ : F ∈ ((tabRep lam).pow j').weightSpace ℂ ⇑(j' • lam)) : μ = j' • lam := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨G, hG, hG0, hGμ⟩ := exists_weight_mem_isotypic (Submodule.ne_bot_iff _ |>.2 ⟨F, hF, h0⟩)
  refine le_antisymm (dom_of_mem_symPower (isotypic_le hG) hG0 hGμ) ?_
  exact Shape.le_def.2 ((by_contra fun e => ha (hσ a e) : Rep.wt _ a = _) ▸ dom_of_mem_isotypic hF ha)

/-- Proof of Proposition 25.14 (b), Step 3: if `F(χ) ≠ 0`, the `(j' λ)`-isotypic component of `F` is not zero. -/
theorem isoPart_ne_zero_of_valueAt {χ : BasisIndex (V lam ℚ) → ℂ}
    (hχ : ∀ σ ≠ ⇑lam, ∀ v ∈ extQ ℂ (V lam ℚ), IsWt (tabRep lam) B σ v → χ ⬝ᵥ coordMat _ *ᵥ v = 0)
    {F : (Fin j' → Tab lam) → ℂ} (hF : F ∈ extQ ℂ (symPower (V lam ℚ) j')) (h0 : valueAt χ F ≠ 0) :
    isoPart ((tabRep lam).pow j') (symPower (V lam ℚ) j') (j' • lam) F ≠ 0 := fun e => h0 <| by
  have hS := invariant_symPower (ρ := tabRep lam) (X := V lam ℚ) (j := j') invariant_VW
  obtain ⟨s, -, hs⟩ := exists_sum_isoPart (F := ℂ) hS
  rw [← hs F hF, map_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  obtain rfl | hμ := eq_or_ne μ (j' • lam)
  · rw [e, map_zero]
  have hW : ((tabRep lam).pow j').Invariant (isotypic _ (extQ ℂ (symPower (V lam ℚ) j')) μ) := invariant_isotypic
  refine le_of_isWt B (P := LinearMap.ker (valueAt χ)) hW (fun σ G hG hσ => ?_) (isoPart_mem hS F)
  by_cases e : σ = j' • ⇑lam
  · subst e
    have zero := not_not.1 fun h0 => hμ (eq_of_mem_isotypic (hW _ (B⁻¹).isUnit G hG) h0 hσ)
    rw [← Rep.mat_mulVec_coords ((tabRep lam).pow j') B G, Rep.coords, zero, mulVec_zero]
    exact zero_mem _
  · exact valueAt_eq_zero_of_isWt invariant_VW hχ hσ e

end QL.Polar
