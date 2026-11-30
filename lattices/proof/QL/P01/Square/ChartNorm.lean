/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Tensor.Two
import QL.P01.Square.Chart
import QL.P01.Square.Cauchy
public import QL.P01.Square.Norms
public import QL.P01.Weyl.Places
import QL.Algebra.Rep.Matrix
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.RootsOfUnity.Complex
import QL.P01.Shape.Basic
import QL.P01.Weyl.Irreducible
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import QL.Algebra.Rep.Independent

/-! # Lemma 21.6 -/

public section

/-! ## Tensor products of irreducible representations, for the proof of Lemma 21.6 (b) -/

namespace QL.IsIrred

open Matrix
open scoped Kronecker

variable {G G' ι κ : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {ρ' : G' →* Matrix κ κ ℂ} {X : Submodule ℂ (ι → ℂ)}
  {Y : Submodule ℂ (κ → ℂ)} (h : IsIrred ρ X)

variable (ρ ρ') in
/-- The product of two groups acts on the tensor product. -/
@[expose] def _root_.QL.kronHom : G × G' →* Matrix (ι × κ) (ι × κ) ℂ where
  toFun γ := ρ γ.1 ⊗ₖ ρ' γ.2
  map_one' := by simp
  map_mul' _ _ := by simp [mul_kronecker_mul]

include h in
/-- The tensor product of irreducible representations of two groups is irreducible. -/
theorem kron (h' : IsIrred ρ' Y) : IsIrred (kronHom ρ ρ') (tensorSpan X Y) where
  continuous := continuous_matrix fun p q =>
    ((h.continuous.comp continuous_fst).matrix_elem p.1 q.1).mul
      ((h'.continuous.comp continuous_snd).matrix_elem p.2 q.2)
  invariant γ _ := kronecker_mulVec_mem (h.invariant γ.1) (h'.invariant γ.2)
  ne_bot e := by
    obtain ⟨x, hx, hx0⟩ := X.exists_mem_ne_zero_of_ne_bot h.ne_bot
    obtain ⟨y, hy, hy0⟩ := Y.exists_mem_ne_zero_of_ne_bot h'.ne_bot
    obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (Function.ne_iff.1 hx0) (Function.ne_iff.1 hy0)
    exact mul_ne_zero hi hj (congrFun (e.le (mem_tensorBy hx hy)) (i, j))
  irred W hW inv := or_iff_not_imp_left.2 fun h0 => hW.antisymm fun σ hσ => by
    obtain ⟨z, hz, hz0⟩ := W.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hz0
    have span {A B} (hA : A ∈ Submodule.span ℂ (Set.range ρ)) (hB : B ∈ Submodule.span ℂ (Set.range ρ')) :
        (A ⊗ₖ B) *ᵥ z ∈ W := by
      obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hA
      obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hB
      change kroneckerBilinear (R := ℂ) _ _ *ᵥ z ∈ W
      simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_mulVec, smul_mulVec]
      exact W.sum_mem fun γ' _ => W.smul_mem _ (W.sum_mem fun γ _ => W.smul_mem _ (inv (γ, γ') z hz))
    refine apply_mem_of_mem_tensorBy .id (fun x hx y hy => ?_) hσ
    obtain ⟨A, hA, eA⟩ := exists_mem_span_mulVec_eq h.invariant h.irred (M := vecMulVec x (Pi.single p.1 1))
      fun v _ => by simpa [vecMulVec_mulVec] using X.smul_mem _ hx
    obtain ⟨B, hB, eB⟩ := exists_mem_span_mulVec_eq h'.invariant h'.irred (M := vecMulVec y (Pi.single p.2 1))
      fun v _ => by simpa [vecMulVec_mulVec] using Y.smul_mem _ hy
    have e : (A ⊗ₖ B) *ᵥ z = z p • tensorOfTwo x y := (kronecker_mulVec_congr eA eB (hW hz)).trans <| funext fun q => by
      simp [mulVec, dotProduct, vecMulVec_apply, Fintype.sum_prod_type, Pi.single_apply, tensorOfTwo_apply, mul_comm]
    exact (W.smul_mem_iff hp).1 (e ▸ span hA hB)

end QL.IsIrred

/-! ## The norm and the dimension of `V_m` in the affine chart (Lemma 21.6) -/

namespace QL.Square

open Matrix Module Shape
open scoped Kronecker

section Polynomials

open Finset MvPolynomial

/-- The homogeneous polynomials of degree `e` in `t` variables have the monomials of degree `e` as a basis, of which
there are `C(t + e - 1, e)`. -/
private theorem finrank_homogeneousSubmodule (σ F : Type) [Fintype σ] [Field F] (e : ℕ) :
    finrank F (homogeneousSubmodule σ F e) = (Fintype.card σ + e - 1).choose e := by
  classical
  have : homogeneousSubmodule σ F e = restrictSupport F ((univ : Finset σ).finsuppAntidiag e : Finset (σ →₀ ℕ)) := by
    rw [homogeneousSubmodule_eq_finsupp_supported, restrictSupport]
    congr 1
    ext n
    simp [Finsupp.degree_eq_sum]
  rw [this, finrank_eq_card_basis (basisRestrictSupport F _)]
  simp [card_finsuppAntidiag_nat_eq_choose]

variable {σ ι : Type} [Fintype ι] (v : ι → MvPolynomial σ ℂ)

/-- The polynomial `⟨v, y⟩`, for a vector `v` of polynomials; it is conjugate linear in `y`. -/
@[expose] noncomputable def pairPoly : (ι → ℂ) →ₗ⋆[ℂ] MvPolynomial σ ℂ :=
  (Fintype.linearCombination ℂ v).comp (starLinearEquiv ℂ).toLinearMap

theorem eval_pairPoly (y : ι → ℂ) (x : σ → ℂ) : eval x (pairPoly v y) = inn (fun i => eval x (v i)) y := by
  simp [pairPoly, Fintype.linearCombination_apply, inn, dotProduct, mul_comm]

/-- A space that `y ↦ ⟨v, y⟩` embeds into the homogeneous polynomials of degree `e` has dimension at most the number of
monomials of degree `e`. -/
theorem finrank_le_of_isHomogeneous [Fintype σ] {Y : Submodule ℂ (ι → ℂ)} {e : ℕ}
    (hom : ∀ y ∈ Y, (pairPoly v y).IsHomogeneous e) (inj : ∀ y ∈ Y, pairPoly v y = 0 → y = 0) :
    finrank ℂ Y ≤ (Fintype.card σ + e - 1).choose e := by
  have : Module.Finite ℂ (homogeneousSubmodule σ ℂ e) := .of_fg (homogeneousSubmodule_fg ..)
  let f := ((pairPoly v).domRestrict Y).codRestrict (homogeneousSubmodule σ ℂ e) fun y => hom y y.2
  rw [← finrank_homogeneousSubmodule σ ℂ]
  exact Cardinal.toNat_le_toNat (rank_le_of_surjective_injective (starRingEnd ℂ) f.toAddMonoidHom
    star_involutive.surjective ((injective_iff_map_eq_zero f).2 fun y hy =>
      Subtype.ext (inj y y.2 (congrArg Subtype.val hy))) (map_smulₛₗ f)) (rank_lt_aleph0 ..)

end Polynomials

variable {δ g l m : ℕ}

section Words

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {n k : ℕ} {R : Type*} [CommRing R]

/-- The matrix with the columns of `a`, cut or continued by zero columns. -/
private def padCols (a : Matrix (Fin n) (Fin k) R) (k' : ℕ) : Matrix (Fin n) (Fin k') R :=
  of fun i j => extendByZero (a i) j

private theorem wordMat_padCols (a : Matrix (Fin n) (Fin k) R) {k' : ℕ} (h : ∀ i, d i ≤ k) (h' : ∀ i, d i ≤ k')
    (A : Word n d) : wordMat d (padCols a k') A (headWord h') = wordMat d a A (headWord h) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [compound_apply, compound_apply, headWord, headWord, increasingList_head, increasingList_head]
  congr 1
  ext r s
  exact extendByZero_of_lt _ (s.2.trans_le (h i))

private theorem isHomogeneous_wordMat (A : Word n d) (B : Word k d) :
    (wordMat d (mvPolynomialX _ _ ℂ) A B).IsHomogeneous (∑ i, d i) :=
  .prod _ _ _ fun i _ => isHomogeneous_det fun r s => ((A i).increasingList r, (B i).increasingList s)

/-- A matrix `u : ℂ^k → ℂ^n` maps `V(ℂ^k)` into `V(ℂ^n)`. -/
theorem wordMat_mulVec_mem_VW [DecidableEq ι] (u : Matrix (Fin n) (Fin k) ℂ) {x : Word k d → ℂ} (hx : x ∈ VW k d ℂ) :
    wordMat d u *ᵥ x ∈ VW n d ℂ := by
  rw [VW_eq_span] at hx
  refine (Submodule.span_le (p := (VW n d ℂ).comap (wordMat d u).mulVecLin)).2 ?_ hx
  rintro _ ⟨x, rfl⟩
  by_cases h : ∀ i, d i ≤ k
  · have : wordMat d u *ᵥ wordVal d x = wordVal d (padCols (u * x) n) := funext fun A => by
      rw [wordVal_apply fun i => (A i).le, wordMat_padCols _ h, wordMat_mul, mul_apply]
      exact Finset.sum_congr rfl fun B _ => by rw [wordVal_apply h]
    exact (this ▸ wordVal_mem_VW _ : wordMat d u *ᵥ wordVal d x ∈ _)
  · rw [show wordVal d x = 0 from funext fun B => (h fun i => (B i).le).elim]
    exact Submodule.zero_mem _

end Words

theorem prAt_transpose (n : ℕ) (lam : Shape δ) : (prAt n lam)ᵀ = prAt n lam := transpose_projOf_map _

theorem prAt_conjTranspose (n : ℕ) (lam : Shape δ) : (prAt n lam)ᴴ = prAt n lam := by
  refine Eq.trans ?_ (prAt_transpose n lam)
  ext
  simp [prAt]

theorem prAt_mul_self (n : ℕ) (lam : Shape δ) : prAt n lam * prAt n lam = prAt n lam := by
  rw [prAt, ← Rat.coe_castHom, ← Matrix.map_mul, projOf_mul_self]

theorem prAt_mulVec_mem (n : ℕ) (lam : Shape δ) (x : Word n lam.len → ℂ) : prAt n lam *ᵥ x ∈ VW n lam.len ℂ := by
  rw [← extQ_VW]
  exact projOf_mulVec_mem_extQ _ x

theorem prAt_mulVec {n : ℕ} {lam : Shape δ} {x : Word n lam.len → ℂ} (hx : x ∈ VW n lam.len ℂ) :
    prAt n lam *ᵥ x = x := mem_extQ_iff.1 (by rwa [extQ_VW])

private theorem Xsp_eq (lam : Shape δ) : Xsp g l lam = extQ ℂ (tensorSpan (VW l lam.len ℚ) (VW g lam.len ℚ)) := by
  rw [extQ_tensorSpan, extQ_VW, extQ_VW, Xsp]

theorem finrank_Xsp (lam : Shape δ) :
    finrank ℂ (Xsp g l lam) = finrank ℚ (VW l lam.len ℚ) * finrank ℚ (VW g lam.len ℚ) := by
  rw [Xsp_eq, finrank_extQ, finrank_tensorSpan]

theorem mem_Xsp_iff {lam : Shape δ} {Z : Word l lam.len × Word g lam.len → ℂ} :
    Z ∈ Xsp g l lam ↔ prAt l lam * Matrix.ofPairs Z * prAt g lam = Matrix.ofPairs Z := by
  rw [Xsp_eq, mem_extQ_iff, projOf_tensorSpan, ← prAt_transpose g, ← ofPairs_kronecker_mulVec,
    ofPairs.injective.eq_iff]
  exact Eq.congr_left (congrArg (· *ᵥ Z) (Matrix.ext fun _ _ => Rat.cast_mul ..))

/-- PAPER. Before Lemma 21.6: `V_λ(u)` is an element of `𝖷_λ`. -/
theorem Vmap_mem (lam : Shape δ) (u : Matrix (Fin l) (Fin g) ℂ) : Vmap lam u ∈ Xsp g l lam := by
  rw [mem_Xsp_iff, show Matrix.ofPairs (Vmap lam u) = wordMat lam.len u * prAt g lam from rfl, Matrix.mul_assoc,
    Matrix.mul_assoc,
    prAt_mul_self, ext_iff_mulVec]
  intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, prAt_mulVec (wordMat_mulVec_mem_VW u (prAt_mulVec_mem g lam x))]

theorem Vmap_smul (lam : Shape δ) (z : ℂ) (u : Matrix (Fin l) (Fin g) ℂ) :
    Vmap lam (z • u) = z ^ lam.size • Vmap lam u := by
  ext p
  simp [Vmap, wordMat_smul, sum_len_eq_size]

/-- PAPER. Before Lemma 21.6: the inner product on `𝖷_λ` is `⟨Z, Z'⟩ = Tr (Z'* Z)`. -/
theorem inn_eq_trace {ι κ : Type} [Fintype ι] [Fintype κ] (Z Z' : ι × κ → ℂ) :
    inn Z Z' = ((Matrix.ofPairs Z')ᴴ * Matrix.ofPairs Z).trace := by
  simp only [inn, dotProduct, Fintype.sum_prod_type, trace, diag, mul_apply, conjTranspose_apply, ofPairs_apply,
    Pi.star_apply, mul_comm]
  exact Finset.sum_comm

private theorem wordMat_conjTranspose (lam : Shape δ) (u : Matrix (Fin l) (Fin g) ℂ) :
    wordMat lam.len uᴴ = (wordMat lam.len u)ᴴ := by
  rw [show uᴴ = uᵀ.map (starRingEnd ℂ) from rfl, wordMat_map, wordMat_transpose]
  rfl

/-- `⟨V_λ(u), V_λ(w)⟩ = Tr V_λ(w* u)`. -/
theorem inn_Vmap (lam : Shape δ) (u w : Matrix (Fin l) (Fin g) ℂ) :
    inn (Vmap lam u) (Vmap lam w) = (wordMat lam.len (wᴴ * u) * prAt g lam).trace := by
  rw [inn_eq_trace]
  change ((wordMat lam.len w * prAt g lam)ᴴ * (wordMat lam.len u * prAt g lam)).trace = _
  rw [conjTranspose_mul, prAt_conjTranspose, Matrix.mul_assoc, trace_mul_comm, wordMat_mul, wordMat_conjTranspose]
  simp only [Matrix.mul_assoc, prAt_mul_self]

/-- `𝖷_λ` is zero if `λ` has more than `r₀` parts. -/
private theorem isEmpty_pair {lam : Shape δ} (h : lam.row (min g l) ≠ 0) : IsEmpty (Word l lam.len × Word g lam.len) :=
  ⟨fun p => (min_choice g l).elim (fun e => (isEmpty_word (e ▸ h)).elim p.2) fun e => (isEmpty_word (e ▸ h)).elim p.1⟩

/-- `⟨ξ(u)^m, ξ(w)^m⟩ = ∑ N_λ(m) ⟨V_λ(u), V_λ(w)⟩`. -/
private theorem inn_xiPow (hg : g ∈ Set.Ioo 0 (g + l)) (u w : Matrix (Fin l) (Fin g) ℂ) :
    inn (xiPow hg m u) (xiPow hg m w) =
      ∑ lam : Alpha hg m, (Ndim lam.sh m : ℂ) * inn (Vmap lam.sh u) (Vmap lam.sh w) := by
  have h : star (xiPow hg m w) = xiPow hg m (w.map (starRingEnd ℂ)) :=
    funext fun A => (xiPow_map (starRingEnd ℂ) w A).symm
  have trace (lam : Shape (g + l)) : (Matrix.ofPairs (Vmap lam (wᴴ * u))).trace = inn (Vmap lam u) (Vmap lam w) :=
    (inn_Vmap lam u w).symm
  rw [inn, h, dotProduct_comm, xiPow_dotProduct]
  refine ((dual_cauchy (Nat.le_add_right g l) (wᴴ * u) m).1.trans ?_).trans (Finset.sum_coe_sort (Aset (g + l) g m)
    fun lam => (Ndim lam m : ℂ) * inn (Vmap lam u) (Vmap lam w)).symm
  simp only [trace]
  refine finsum_eq_sum_of_support_subset _ fun lam ne => mem_Aset.2 ⟨not_lt.1 fun wide => ne ?_, by_contra fun long =>
    ne ?_⟩
  · exact mul_eq_zero_of_left (mod_cast (Ndim_eq_zero_iff lam).2 wide) _
  · have := isEmpty_pair (g := g) (l := l) (lam := lam) (by simpa using long)
    exact mul_eq_zero_of_right _ (by simp [inn])

/-- Two families of vectors with the same inner products differ by a linear map that is isometric on the span. -/
private theorem exists_isometry {U α ι : Type} {κ : α → Type} [Fintype α] [Fintype ι] [∀ a, Fintype (κ a)]
    (f : U → ι → ℂ) (f' : ∀ a, U → κ a → ℂ) (h : ∀ u w, inn (f u) (f w) = ∑ a, inn (f' a u) (f' a w)) :
    ∃ Ψ : ∀ a, Matrix (κ a) ι ℂ, (∀ a u, Ψ a *ᵥ f u = f' a u) ∧ ∀ x ∈ Submodule.span ℂ (Set.range f),
      ∀ y ∈ Submodule.span ℂ (Set.range f), inn x y = ∑ a, inn (Ψ a *ᵥ x) (Ψ a *ᵥ y) := by
  classical
  let T := Finsupp.linearCombination ℂ f
  let T' (a) := Finsupp.linearCombination ℂ (f' a)
  have hT (c c') : inn (T c) (T c') = ∑ a, inn (T' a c) (T' a c') := by
    simp only [T, T', Finsupp.linearCombination_apply, Finsupp.sum, inn_sum_left, inn_sum_right, inn_smul_left,
      inn_smul_right, h, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  have hker (a) : LinearMap.ker T ≤ LinearMap.ker (T' a) := fun c hc => by
    have := hT c c
    rw [show T c = 0 from hc] at this
    simp only [inn_self, len_zero] at this
    norm_cast at this
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 (this.symm.trans (by simp)) a
      (Finset.mem_univ a)
    simpa using this
  have hΨ (a) : ∃ Ψ : Matrix (κ a) ι ℂ, ∀ c, Ψ *ᵥ T c = T' a c :=
    have ⟨S, hS⟩ := exists_comp_eq_of_ker_le T (T' a) (hker a)
    ⟨LinearMap.toMatrix' S, fun c => (LinearMap.toMatrix'_mulVec ..).trans (hS c)⟩
  choose Ψ hΨ using hΨ
  refine ⟨Ψ, fun a u => by simpa [T, T'] using hΨ a (Finsupp.single u 1), ?_⟩
  rw [← Finsupp.range_linearCombination]
  rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
  simpa only [← hΨ] using hT c c'

/-- PAPER. Lemma 21.6 (a). The partitions `λ` with at most `r₀` parts and `λ_1 ≤ m` are the elements of `𝒜_m`. -/
theorem exists_chart_isometry (hg : g ∈ Set.Ioo 0 (g + l)) (m : ℕ) :
    ∃ Ψ : ∀ lam : Alpha hg m, Matrix (Word l lam.sh.len × Word g lam.sh.len) (Tab (m • ω (g + l) g)) ℂ,
      ∀ y ∈ V (m • ω (g + l) g) ℂ, (∀ lam, Ψ lam *ᵥ y ∈ Xsp g l lam.sh) ∧
        len y ^ 2 = ∑ lam, len (Ψ lam *ᵥ y) ^ 2 ∧
        ∀ u, inn (xiPow hg m u) y = ∑ lam, (√(Ndim lam.sh m) : ℝ) * inn (Vmap lam.sh u) (Ψ lam *ᵥ y) := by
  obtain ⟨Ψ, hΨ, h⟩ := exists_isometry (xiPow hg m)
    (fun (lam : Alpha hg m) u => ((√(Ndim lam.sh m) : ℝ) : ℂ) • Vmap lam.sh u) fun u w => by
      simp only [inn_xiPow, inn_smul_left, inn_smul_right, ← mul_assoc, RCLike.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [span_xiPow] at h
  refine ⟨Ψ, fun y hy => ⟨fun lam => ?_, ?_, fun u => ?_⟩⟩
  · rw [← span_xiPow (hg := hg)] at hy
    refine (Submodule.span_le (p := (Xsp g l lam.sh).comap (Ψ lam).mulVecLin)).2 ?_ hy
    rintro _ ⟨u, rfl⟩
    exact (hΨ lam u ▸ Submodule.smul_mem _ _ (Vmap_mem _ u) : Ψ lam *ᵥ xiPow hg m u ∈ _)
  · have := h y hy y hy
    simp only [inn_self] at this
    exact_mod_cast this
  · simp only [h _ (xiPow_mem u) y hy, hΨ, inn_smul_left]

/-! ### Part (b): the `𝖷_λ` as representations of `U(g) × U(l)` -/

section Unique

variable {n : ℕ} {lam mu : Shape δ}

local notation "U" n:max => unitaryGroup (Fin n) ℂ

private theorem len_le (h : lam.row n = 0) (i : Fin lam.cols) : lam.len i ≤ n :=
  lam.colLen_le_iff.2 (h.trans_le (Nat.zero_le _))

private theorem single_mem_VW (h : lam.row n = 0) : Pi.single (headWord (len_le h)) 1 ∈ VW n lam.len ℂ :=
  wordVal_one (R := ℂ) (len_le h) ▸ wordVal_mem_VW 1

/-- (Unitary group) of Fact 20.2 for `V_λ(ℂ^n)`, where `λ` has at most `n` parts. -/
theorem isIrredUnitary_VW (h : lam.row n = 0) : IsIrredUnitary (wordRep n lam.len).unitaryHom (VW n lam.len ℂ) where
  continuous := (Rep.continuous_mat _).comp continuous_subtype_val
  unitary κ := Rep.mat_mem_unitaryGroup _ κ.2
  invariant κ _ := invariant_VW.mulVec_mem κ.1
  ne_bot e := by simpa using congrFun (e.le (single_mem_VW h)) (headWord (len_le h))
  irred W hW inv := by
    let σ := resizeMatching h
    let e := (LinearEquiv.funCongrLeft ℂ ℂ (σ.word n)).toLinearMap
    have he (κ : Matrix (Fin n) (Fin n) ℂ) (y) : e (wordMat _ κ *ᵥ y) = (wordRep n lam.len).mat κ *ᵥ e y :=
      funext fun A => by simp [e, mat_wordRep, mulVec, dotProduct, ← (σ.word n).sum_comp, σ.wordMat_word]
    have inj := Submodule.comap_injective_of_surjective (f := e) (LinearEquiv.surjective _)
    have bot : (⊥ : Submodule ℂ _).comap e = ⊥ := LinearEquiv.ker _
    have top : (VW n lam.len ℂ).comap e = V _ ℂ := Submodule.ext fun _ => σ.comp_mem_VW
    exact (eq_bot_or_eq_V_of_unitary (top ▸ Submodule.comap_mono hW) fun κ hκ y hy =>
      Submodule.mem_comap.2 (he κ y ▸ inv ⟨κ, hκ⟩ _ hy)).imp (fun e => inj (e.trans bot.symm))
      fun e => inj (e.trans top.symm)

private theorem row_left (h : lam.row (min g l) = 0) : lam.row g = 0 := row_eq_zero_of_le h (min_le_left g l)

private theorem row_right (h : lam.row (min g l) = 0) : lam.row l = 0 := row_eq_zero_of_le h (min_le_right g l)

/-- Proof of Lemma 21.6 (b): `𝖷_λ` is an irreducible representation of `U(l) × U(g)`. The pair `(b, a)` maps `Z` to
`V_λ(b) Z V_λ(a)ᵀ = V_λ(b) Z V_λ(ā)⁻¹`. -/
private theorem isIrred_Xsp (h : lam.row (min g l) = 0) :
    IsIrred (kronHom (wordRep l lam.len).unitaryHom (wordRep g lam.len).unitaryHom) (Xsp g l lam) :=
  (isIrredUnitary_VW (row_right h)).kron (isIrredUnitary_VW (row_left h)).toIsIrred

/-- The element `𝗉_λ ⊗ 𝗉_λ` of `𝖷_λ`. -/
private noncomputable def Xtop (h : lam.row (min g l) = 0) : Xsp g l lam :=
  ⟨tensorOfTwo (Pi.single (headWord (len_le (row_right h))) 1) (Pi.single (headWord (len_le (row_left h))) 1),
    mem_tensorBy (single_mem_VW (row_right h)) (single_mem_VW (row_left h))⟩

private theorem Xtop_ne_zero (h : lam.row (min g l) = 0) : Xtop h ≠ 0 := fun e => by
  simpa [Xtop, tensorOfTwo_apply] using congrFun (congrArg Subtype.val e)
    (headWord (len_le (row_right h)), headWord (len_le (row_left h)))

/-- A character `z ↦ z^χ` of the unitary diagonal matrices determines `χ`. -/
private theorem eq_of_prod_pow_eq {χ χ' : Fin n → ℕ}
    (h : ∀ z : Fin n → ℂ, (∀ a, ‖z a‖ = 1) → ∏ a, z a ^ χ a = ∏ a, z a ^ χ' a) : χ = χ' := funext fun a => by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (χ a + χ' a + 1) := ⟨_, Complex.isPrimitiveRoot_exp _ (by omega)⟩
  refine hζ.pow_inj (by omega) (by omega) ?_
  simpa [Pi.mulSingle_apply, apply_ite] using h (Pi.mulSingle a ζ) fun b => by
    rw [Pi.mulSingle_apply]
    split_ifs
    exacts [hζ.norm'_eq_one (by omega), norm_one]

private theorem wt_headWord (h : lam.row n = 0) (a : Fin n) : (headWord (len_le h)).wt a = lam.row a := by
  rw [← resize_apply, ← wt_top, top, ← (resizeMatching h).word_headWord (len_le h)]
  exact (congrFun ((resizeMatching h).reindex.2 _) a).symm

/-- The weight `λ` of `U(l) × 1` occurs in `𝖷_λ`, and the weights of `𝖷_μ` are at most `μ`. -/
private theorem dom_of_equiv (h : lam.row (min g l) = 0) (h' : mu.row (min g l) = 0)
    (φ : (matrixRep (isIrred_Xsp h).invariant).Equiv (matrixRep (isIrred_Xsp h').invariant)) :
    Dom (headWord (len_le (row_right h))).wt (headWord (len_le (row_right h'))).wt := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (mt Subtype.ext (φ.toLinearEquiv.map_ne_zero_iff.2 (Xtop_ne_zero h)))
  rw [← eq_of_prod_pow_eq (χ := p.1.wt) (χ' := (headWord (len_le (row_right h))).wt) fun z hz => ?_]
  · exact Word.dom_wt _ p.1
  let b : U l := ⟨diagonal z, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    simp [Complex.mul_conj', hz]⟩
  have e {ν : Shape δ} (h) (Z : Xsp g l ν) (q) :
      (matrixRep (isIrred_Xsp h).invariant (b, 1) Z).1 q = (∏ a, z a ^ q.1.wt a) * Z.1 q := by
    change ((Rep.mat _ (diagonal z) ⊗ₖ Rep.mat _ 1) *ᵥ Z.1) q = _
    rw [Rep.mat_one, mat_wordRep, wordMat_diagonal, ← diagonal_one, diagonal_kronecker_diagonal, mulVec_diagonal,
      mul_one]
  have e' : matrixRep (isIrred_Xsp h).invariant (b, 1) (Xtop h) =
      (∏ a, z a ^ (headWord (len_le (row_right h))).wt a) • Xtop h :=
    Subtype.ext <| funext fun q => (e h _ q).trans <| by
      by_cases hq : q.1 = headWord (len_le (row_right h)) <;> simp [Xtop, tensorOfTwo_apply, hq]
  have := φ.toIntertwiningMap.isIntertwining _ _ (b, 1) (Xtop h)
  rw [e', map_smul] at this
  exact mul_right_cancel₀ hp ((e h' _ p).symm.trans (congrFun (congrArg Subtype.val this) p).symm)

/-- Proof of Lemma 21.6 (b): the `𝖷_λ` are pairwise non-isomorphic. -/
private theorem isEmpty_equiv (h : lam.row (min g l) = 0) (h' : mu.row (min g l) = 0) (hne : lam ≠ mu) :
    IsEmpty ((matrixRep (isIrred_Xsp h).invariant).Equiv (matrixRep (isIrred_Xsp h').invariant)) := by
  refine ⟨fun φ => hne (ext_row fun a _ => ?_)⟩
  by_cases ha : a < l
  · simpa only [wt_headWord (row_right h), wt_headWord (row_right h')] using
      congrFun ((dom_of_equiv h h' φ).antisymm (dom_of_equiv h' h φ.symm)) ⟨a, ha⟩
  · rw [row_eq_zero_of_le (row_right h) (not_lt.1 ha), row_eq_zero_of_le (row_right h') (not_lt.1 ha)]

/-- The substitution `u ↦ B u A`. -/
private noncomputable def subst (B : Matrix (Fin l) (Fin l) ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    MvPolynomial (Fin l × Fin g) ℂ →ₐ[ℂ] MvPolynomial (Fin l × Fin g) ℂ :=
  MvPolynomial.aeval fun p =>
    ((B.map MvPolynomial.C * mvPolynomialX _ (Fin g) ℂ :) * A.map MvPolynomial.C :) p.1 p.2

private theorem ev_subst (B : Matrix (Fin l) (Fin l) ℂ) (A : Matrix (Fin g) (Fin g) ℂ) (u : Matrix (Fin l) (Fin g) ℂ)
    (P : MvPolynomial (Fin l × Fin g) ℂ) : ev u (subst B A P) = ev (B * u * A) P :=
  DFunLike.congr_fun (show (ev u).comp (subst B A).toRingHom = ev (B * u * A) by
    ext <;> simp [ev, subst, mul_apply]) P

/-- The polynomials in the entries of `u` as a representation of `U(l) × U(g)`: `(b, a)` maps `P` to `u ↦ P(b⁻¹ u
ā)`. -/
private noncomputable def polyRep (g l : ℕ) : Representation ℂ (U l × U g) (MvPolynomial (Fin l × Fin g) ℂ) where
  toFun γ := (subst γ.1.1ᴴ γ.2.1ᴴᵀ).toLinearMap
  map_one' := LinearMap.ext fun P => funext_ev fun u => by simp [ev_subst]
  map_mul' _ _ := LinearMap.ext fun P => funext_ev fun u => by simp [ev_subst, Matrix.mul_assoc]

variable (g l lam) in
/-- The entries of `V_λ(u)` as polynomials in the entries of `u`. -/
private noncomputable def VmapX (p : Word l lam.len × Word g lam.len) : MvPolynomial (Fin l × Fin g) ℂ :=
  (wordMat lam.len (mvPolynomialX (Fin l) _ ℂ) * (prAt g lam).map MvPolynomial.C :) p.1 p.2

private theorem ev_pairPoly (u : Matrix (Fin l) (Fin g) ℂ) (Z) :
    ev u (pairPoly (VmapX g l lam) Z) = inn (Vmap lam u) Z := by
  refine (eval_pairPoly ..).trans (congrArg (inn · Z) (funext fun p => ?_))
  conv_rhs => rw [← map_ev u, Vmap, wordMat_map]
  simp [VmapX, mul_apply, ev]

/-- Proof of Lemma 21.6 (b): the map `Z ↦ ⟨V_λ(·), Z⟩` is equivariant. -/
private theorem pairPoly_rep (h : lam.row (min g l) = 0) (γ : U l × U g) (Z : Xsp g l lam) :
    pairPoly (VmapX g l lam) (matrixRep (isIrred_Xsp h).invariant γ Z) =
      polyRep g l γ (pairPoly (VmapX g l lam) Z) := by
  refine funext_ev fun u => .trans ?_ (ev_subst γ.1.1ᴴ γ.2.1ᴴᵀ u _).symm
  rw [ev_pairPoly, ev_pairPoly, ← star_inn, ← star_inn (x := Z.1)]
  refine congrArg star ((inn_mulVec ..).trans (congrArg _ (ofPairs.injective ?_)))
  change Matrix.ofPairs (((wordRep l lam.len).mat γ.1.1 ⊗ₖ (wordRep g lam.len).mat γ.2.1)ᴴ *ᵥ _) =
    wordMat lam.len (γ.1.1ᴴ * u * γ.2.1ᴴᵀ) * prAt g lam
  rw [conjTranspose_kronecker, ofPairs_kronecker_mulVec, ← Rep.mat_conjTranspose, ← Rep.mat_conjTranspose,
    ← Rep.mat_transpose, mat_wordRep, mat_wordRep, wordMat_mul, wordMat_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, ← prAt_mul_wordMat]
  exact congrArg _ (Matrix.mul_assoc ..)

/-- Proof of Lemma 21.6 (b): the map `Z ↦ ⟨V_λ(·), Z⟩` is not zero. -/
private theorem pairPoly_ne_zero (h : lam.row (min g l) = 0) :
    (pairPoly (VmapX g l lam)).domRestrict (Xsp g l lam) ≠ 0 := fun e => by
  have := ev_pairPoly (padCols (1 : Matrix (Fin l) (Fin l) ℂ) g) (Xtop h).1
  rw [show pairPoly _ (Xtop h).1 = 0 from LinearMap.congr_fun e (Xtop h)] at this
  have hP := prAt_mulVec (single_mem_VW (row_left h))
  rw [mulVec_single_one] at hP
  have hu := wordMat_padCols (1 : Matrix (Fin l) (Fin l) ℂ) (len_le (row_right h)) (len_le (row_left h))
    (headWord (len_le (row_right h)))
  have hP (B) := congrFun hP B
  simp only [col_apply] at hP
  simp [inn, dotProduct, Xtop, tensorOfTwo_apply, Fintype.sum_prod_type, Pi.single_apply, Vmap, mul_apply, apply_ite,
    hP, hu, wordMat_one] at this

/-- Proof of Lemma 21.6 (b): the sum of the maps `Z ↦ ⟨V_λ(·), Z⟩` is injective. -/
theorem eq_zero_of_sum_inn_Vmap (s : Finset (Shape δ)) (Z : ∀ lam : Shape δ, Word l lam.len × Word g lam.len → ℂ)
    (hZ : ∀ lam ∈ s, Z lam ∈ Xsp g l lam) (h : ∀ u, ∑ lam ∈ s, inn (Vmap lam u) (Z lam) = 0) :
    ∀ lam ∈ s, Z lam = 0 := by
  have h0 (lam : Shape δ) (hl : lam.row (min g l) ≠ 0) : Z lam = 0 := funext fun p => (isEmpty_pair hl).elim p
  let s' := {lam ∈ s | lam.row (min g l) = 0}
  have hs (lam : s') := Finset.mem_filter.1 lam.2
  have := eq_zero_of_sum_eq_zero (fun lam : s' => matrixRep (isIrred_Xsp (hs lam).2).invariant) (polyRep g l)
    (fun lam => have h := isIrred_Xsp (hs lam).2; isIrreducible_matrixRep _ h.irred h.ne_bot)
    (fun lam mu hne => isEmpty_equiv (hs lam).2 (hs mu).2 (Subtype.coe_injective.ne hne))
    (fun lam => (pairPoly (VmapX g l lam.1)).domRestrict _) (fun lam => pairPoly_rep (hs lam).2)
    (fun lam => pairPoly_ne_zero (hs lam).2) .univ (fun lam => ⟨Z lam, hZ _ (hs lam).1⟩) (funext_ev fun u => by
      simp only [map_sum, LinearMap.domRestrict_apply, ev_pairPoly, map_zero]
      rw [Finset.sum_coe_sort s' fun lam => inn (Vmap lam u) (Z lam), Finset.sum_filter_of_ne, h u]
      exact fun lam _ hne => by_contra fun hl => hne (by simp [h0 lam hl, inn]))
  exact fun lam hl => by_contra fun hne => hne <| congrArg Subtype.val <|
    this ⟨lam, Finset.mem_filter.2 ⟨hl, by_contra fun e => hne (h0 lam e)⟩⟩ (Finset.mem_univ _)

/-- PAPER. Lemma 21.6 (b). A family has finitely many members that are not zero; `𝖷_λ` is zero if `λ` has more than `r₀`
parts. -/
theorem chart_unique (P : MvPolynomial (Fin l × Fin g) ℂ) :
    {Z : ∀ lam : Shape δ, Xsp g l lam | {lam | Z lam ≠ 0}.Finite ∧
      ∀ u, MvPolynomial.eval (fun p => u p.1 p.2) P = ∑ᶠ lam, inn (Vmap lam u) (Z lam).1}.Subsingleton := by
  rintro Z ⟨finite, value⟩ Z' ⟨finite', value'⟩
  obtain ⟨s, hs⟩ := (finite.union finite').exists_finset_coe
  have sum (Y : ∀ lam : Shape δ, Xsp g l lam) (off : {lam | Y lam ≠ 0} ⊆ s) (u : Matrix (Fin l) (Fin g) ℂ) :
      ∑ᶠ lam, inn (Vmap lam u) (Y lam).1 = ∑ lam ∈ s, inn (Vmap lam u) (Y lam).1 :=
    finsum_eq_sum_of_support_subset _ fun lam ne => off fun zero => ne (by
      beta_reduce
      rw [zero, Submodule.coe_zero, inn, star_zero, dotProduct_zero])
  have difference := eq_zero_of_sum_inn_Vmap s (fun lam => (Z lam).1 - (Z' lam).1)
    (fun lam _ => sub_mem (Z lam).2 (Z' lam).2) fun u => by
      have equal := (value u).symm.trans (value' u)
      rw [sum Z (hs ▸ Set.subset_union_left), sum Z' (hs ▸ Set.subset_union_right)] at equal
      simpa only [inn, star_sub, dotProduct_sub, Finset.sum_sub_distrib, sub_eq_zero] using equal
  refine funext fun lam => by_contra fun ne => ne (Subtype.ext (sub_eq_zero.1 (difference lam (hs.ge ?_))))
  exact by_contra fun outside => ne ((not_not.1 (not_or.1 outside).1).trans (not_not.1 (not_or.1 outside).2).symm)

/-- Proof of Lemma 21.6 (c), second part. By (b), `dim 𝖷_λ` is at most the number
`C(t + e - 1, e) ≤ 𝖻_e` of monomials of degree `e` in `t` variables. -/
private theorem finrank_Xsp_le (lam : Shape δ) : finrank ℂ (Xsp g l lam) ≤ bE (g * l) lam.size := by
  refine (finrank_le_of_isHomogeneous (VmapX g l lam) (e := lam.size) (fun Z _ => ?_) fun Z hZ h0 => ?_).trans ?_
  · exact Submodule.sum_mem (MvPolynomial.homogeneousSubmodule _ ℂ _) fun p _ => Submodule.smul_mem _ _ <|
      Submodule.sum_mem _ fun B _ =>
        (lam.sum_len_eq_size ▸ isHomogeneous_wordMat p.1 B :).mul (MvPolynomial.isHomogeneous_C _ _)
  · simpa using eq_zero_of_sum_inn_Vmap {lam} (Pi.single lam Z) (by simpa) (fun u => by simp [← ev_pairPoly, h0]) lam
      (Finset.mem_singleton_self _)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact (Nat.choose_le_choose _ (Nat.sub_le ..)).trans_eq Nat.choose_symm_add.symm

end Unique

/-- PAPER. Lemma 21.6 (c). -/
theorem chart_dim {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) :
    dimV α.nu ≤ 2 ^ tg δ g * finrank ℂ (Xsp g (δ - g) α.sh) * dimV (m • ω δ g) ∧
      finrank ℂ (Xsp g (δ - g) α.sh) ≤ bE (tg δ g) α.size :=
  ⟨finrank_Xsp α.sh ▸ α.dimV_nu_le, finrank_Xsp_le _⟩

/-- Both parts of Lemma 21.6 (c) together. -/
theorem Alpha.dimV_nu_le_bE {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) :
    dimV α.nu ≤ 2 ^ tg δ g * bE (tg δ g) α.size * dimV (m • ω δ g) :=
  (chart_dim α).1.trans (by gcongr; exact (chart_dim α).2)

end QL.Square
