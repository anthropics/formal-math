/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Slopes
import QL.P01.Square.Exchange
import QL.LinAlg.Tensor.Two
import QL.P01.Weyl.Rep
public import QLStatement.P01.Three.Maps
import QL.LinAlg.Matrix.Inverse
import QL.LinAlg.Tensor.Shuffle
import QL.LinAlg.Field.RowOperations

/-! # Step 4 of the proof of Theorem 21.2, in the coordinates of `(∧^g F^δ)^(⊗ m)` -/

public section

namespace QL.Square

open Matrix

variable {F : Type} [Field F] {δ g m n a b N : ℕ}

namespace Purity

/-! ### Exterior products, contractions, the spaces `∧^g W` -/

variable {R : Type} [CommRing R]

private theorem wedgeMul_eq_sum (ξ : IndexSubset δ a → R) (ζ : IndexSubset δ b → R) (W : IndexSubset δ N) :
    wedgeMul N ξ ζ W = ∑ S : IndexSubset δ a, ∑ T : IndexSubset δ b, (shuffle S.1 T.1 W.1 : R) * (ξ S * ζ T) :=
  Fintype.sum_prod_type _

/-- A vector as an element of `∧^1`. -/
abbrev vec (x : Fin δ → R) : IndexSubset δ 1 → R := wedge fun _ => x

private theorem sum_col_one {M : Type} [AddCommMonoid M] (f : IndexSubset δ 1 → M) :
    ∑ C, f C = ∑ r, f (Set.powersetCard.ofSingleton r) :=
  (Set.powersetCard.ofSingleton.sum_comp f).symm

private theorem vec_apply (x : Fin δ → R) (r : Fin δ) : vec x (Set.powersetCard.ofSingleton r) = x r := by
  have e : IndexSubset.increasingList (Set.powersetCard.ofSingleton r) 0 = r :=
    Finset.mem_singleton.1 (IndexSubset.increasingList_mem (Set.powersetCard.ofSingleton r) 0)
  rw [vec, wedge_apply, det_fin_one, submatrix_apply, of_apply, e]

theorem wedgeMul_vec_left (x : Fin δ → R) (η : IndexSubset δ b → R) (W : IndexSubset δ N) :
    wedgeMul N (vec x) η W = ∑ r, ∑ T : IndexSubset δ b, (shuffle {r} T.1 W.1 : R) * (x r * η T) := by
  simp only [wedgeMul_eq_sum, sum_col_one, vec_apply]
  rfl

private theorem compound_mulVec_vec (γ : Matrix (Fin δ) (Fin n) R) (x : Fin n → R) :
    compound 1 γ *ᵥ vec x = vec (γ *ᵥ x) := compound_mulVec_wedge ..

theorem compound_mulVec_wedgeMul (γ : Matrix (Fin δ) (Fin n) R) (ξ : IndexSubset n a → R) (ζ : IndexSubset n b → R) :
    compound N γ *ᵥ wedgeMul N ξ ζ = wedgeMul N (compound a γ *ᵥ ξ) (compound b γ *ᵥ ζ) := by
  rw [wedgeMul, wedgeMul, ← kronecker_mulVec_tensorOfTwo, mulVec_mulVec, mulVec_mulVec, wedgeMat_mul_kronecker]

/-- The vector `∑ f(η₁) η₂`, for a functional `f` on `∧^(g-1)` and the comultiplication `∧^g → ∧^(g-1) ⊗ ∧^1`. -/
def contr (f : IndexSubset δ (g - 1) → F) (η : IndexSubset δ g → F) : Fin δ → F :=
  fun r => ∑ Q : IndexSubset δ (g - 1), f Q * ∑ S : IndexSubset δ g, (shuffle Q.1 {r} S.1 : F) * η S

/-- The comultiplication is the transpose of the exterior product. -/
private theorem contr_dotProduct (f : IndexSubset δ (g - 1) → F) (η : IndexSubset δ g → F) (x : Fin δ → F) :
    contr f η ⬝ᵥ x = wedgeMul g f (vec x) ⬝ᵥ η := by
  simp only [dotProduct, contr, wedgeMul_eq_sum, sum_col_one, vec_apply, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun r _ => ?_
  rw [show (Set.powersetCard.ofSingleton r).1 = {r} from rfl]
  ring

private theorem contr_mulVec (γ : Matrix (Fin δ) (Fin n) F) (f : IndexSubset δ (g - 1) → F) (η : IndexSubset n g → F) :
    contr f (compound g γ *ᵥ η) = γ *ᵥ contr (compound (g - 1) γᵀ *ᵥ f) η := by
  refine dotProduct_eq _ _ fun x => ?_
  rw [contr_dotProduct, dotProduct_mulVec, ← mulVec_transpose, ← compound_transpose, compound_mulVec_wedgeMul,
    compound_mulVec_vec, ← contr_dotProduct, dotProduct_mulVec, vecMul_transpose]

/-- If `W` is spanned by the columns of `γ`, then `∧^g W` is the image of `∧^g γ`. -/
private theorem wedgeSpan_span_eq_range (w : Fin n → Fin δ → F) : wedgeSpan g (Submodule.span F (Set.range w)) =
    LinearMap.range (compound g (of w)ᵀ).mulVecLin := by
  rw [← wedgeSpan_range, range_mulVecLin]
  rfl

private theorem exists_basis (W : Submodule F (Fin δ → F)) : ∃ w : Fin (Module.finrank F W) → Fin δ → F,
    LinearIndependent F w ∧ Submodule.span F (Set.range w) = W := by
  let e := Module.finBasis F W
  refine ⟨W.subtype ∘ e, e.linearIndependent.map' _ W.ker_subtype, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_subtype_top]

private theorem cast_shuffle_ne_zero {S T W : Finset (Fin δ)} (h : Disjoint S T) (hW : S ∪ T = W) :
    (shuffle S T W : F) ≠ 0 := by
  have e := congrArg (Int.cast : ℤ → F) (shuffle_mul_self h hW)
  rw [Int.cast_mul, Int.cast_one] at e
  exact left_ne_zero_of_mul_eq_one e

private theorem compound_inv_cancel {γ : Matrix (Fin δ) (Fin δ) F} (hγ : IsUnit γ) (η : IndexSubset δ g → F) :
    compound g γ *ᵥ compound g γ⁻¹ *ᵥ η = η := by
  rw [mulVec_mulVec, ← compound_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det γ).1 hγ), compound_one, one_mulVec]

private theorem inv_mulVec_col {γ : Matrix (Fin δ) (Fin δ) F} (hγ : IsUnit γ) (r : Fin δ) :
    γ⁻¹ *ᵥ γ.col r = Pi.single r 1 := by
  rw [← mulVec_single_one, inv_mulVec_cancel _ ((isUnit_iff_isUnit_det γ).1 hγ)]

/-- The vectors `∑ f(η₁) η₂` of an `η ∈ ∧^g W` lie in `W`. -/
theorem contr_mem {W : Submodule F (Fin δ → F)} {η : IndexSubset δ g → F} (h : η ∈ wedgeSpan g W)
    (f : IndexSubset δ (g - 1) → F) :
    contr f η ∈ W := by
  obtain ⟨w, -, e⟩ := exists_basis W
  rw [← e, wedgeSpan_span_eq_range] at h
  obtain ⟨ζ, rfl⟩ := h
  rw [mulVecLin_apply, contr_mulVec]
  exact e.le ((range_mulVecLin (of w)ᵀ).le ⟨_, rfl⟩)

/-- If the vectors `∑ f(η₁) η₂` lie in `W`, then `η ∈ ∧^g W`: in a basis that begins with a basis of `W`, only the
`e_S` with all `e_r ∈ W`, `r ∈ S`, occur in `η`. -/
theorem mem_of_contr_mem {W : Submodule F (Fin δ → F)} {η : IndexSubset δ g → F} (h : ∀ f, contr f η ∈ W) :
    η ∈ wedgeSpan g W := by
  obtain ⟨w, hw, e⟩ := exists_basis W
  obtain ⟨hd, γ, hγ, hc⟩ := Matrix.exists_isUnit_col hw
  have key (S : IndexSubset δ g) (hS : (compound g γ⁻¹ *ᵥ η) S ≠ 0) (r : Fin g) :
      (S.increasingList r).1 < Module.finrank F W := by
    by_contra hr
    let Q : IndexSubset δ (g - 1) :=
      ⟨S.1.erase (S.increasingList r), by simp [Finset.card_erase_of_mem (S.increasingList_mem r), S.card]⟩
    have hu : Q.1 ∪ {S.increasingList r} = S.1 := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase (S.increasingList_mem r)]
    have h1 : contr (Pi.single Q 1) (compound g γ⁻¹ *ᵥ η) (S.increasingList r) = 0 := by
      rw [contr_mulVec]
      obtain ⟨c, hc'⟩ :=
        (Submodule.mem_span_range_iff_exists_fun F).1 (e.ge (h (compound (g - 1) γ⁻¹ᵀ *ᵥ Pi.single Q 1)))
      simp only [← hc', ← hc, mulVec_sum, mulVec_smul, inv_mulVec_col hγ, Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne fun e => hr (by rw [e]; exact j.2), smul_zero]
    rw [contr, Finset.sum_eq_single Q (fun _ _ hQ => by simp [hQ]) (by simp), Pi.single_eq_same, one_mul,
      sum_shuffle_union S hu] at h1
    exact mul_ne_zero (cast_shuffle_ne_zero (by simp [Q]) hu) hS h1
  rw [← compound_inv_cancel hγ η, mulVec_eq_sum]
  refine sum_mem fun S _ => ?_
  by_cases hS : (compound g γ⁻¹ *ᵥ η) S = 0
  · simp [hS]
  have h1 : wedge (fun r => γ.col (S.increasingList r)) ∈ wedgeSpan g W := mem_multiSpan fun r =>
    e.le (Submodule.subset_span ⟨⟨_, key S hS r⟩, (hc _).symm⟩)
  rw [op_smul_eq_smul]
  exact Submodule.smul_mem _ _ (funext (wedge_col γ S) ▸ h1 :)

variable {I : Type}

/-- Proof of 21.2, Step 4: `W_E`, the smallest subspace with `η_i ∈ ∧^g W_E` for all `i` (`isLeast_support`). -/
def support (η : I → IndexSubset δ g → F) : Submodule F (Fin δ → F) := sInf {W | ∀ i, η i ∈ wedgeSpan g W}

/-- Proof of 21.2, Step 4: `W_E` is spanned by the vectors `∑ f(η_i₁) η_i₂`. -/
theorem support_eq_span (η : I → IndexSubset δ g → F) :
    support η = Submodule.span F {x | ∃ i f, x = contr f (η i)} := by
  refine le_antisymm (sInf_le fun i => mem_of_contr_mem fun f => Submodule.subset_span ⟨i, f, rfl⟩)
    (le_sInf fun W hW => Submodule.span_le.2 ?_)
  rintro _ ⟨i, f, rfl⟩
  exact contr_mem (hW i) f

/-- Proof of 21.2, Step 4: `W_E` is the smallest subspace with `η_i ∈ ∧^g W_E` for all `i`. -/
theorem isLeast_support (η : I → IndexSubset δ g → F) : IsLeast {W | ∀ i, η i ∈ wedgeSpan g W} (support η) :=
  ⟨fun i => mem_of_contr_mem fun f => (support_eq_span η).ge (Submodule.subset_span ⟨i, f, rfl⟩), fun _ => sInf_le⟩

/-- Proof of 21.2, Step 4: `f` applied to the first factor of `π_1 (η ⊗ η')` is `± (∑ f(η₁) η₂) ∧ η'`. -/
theorem mul_contr (f : IndexSubset δ (g - 1) → F) (η η' : IndexSubset δ g → F) (W : IndexSubset δ (g + 1)) :
    ∑ Q, f Q * ((piC δ g 1).map (Int.cast : ℤ → F) *ᵥ tensorOfTwo η η') (Q, W) =
      (-1) ^ (g - 1) * wedgeMul (g + 1) (vec (contr f η)) η' W := by
  simp only [mulVec, dotProduct, map_apply, piC, of_apply, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_neg,
    Int.cast_one, sum_col_one, Fintype.sum_prod_type, wedgeMul_vec_left, tensorOfTwo_apply, contr, Finset.sum_mul,
    Finset.mul_sum, one_mul]
  refine (Finset.sum_congr rfl fun _ _ => (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
    Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ => ?_))
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [show (Set.powersetCard.ofSingleton r).1 = {r} from rfl]
  ring

/-- Proof of 21.2, Step 4: if `π_1 (η_i ⊗ η_j) = 0` for all `i, j`, then `x ∧ η_j = 0` for all `x ∈ W_E`. -/
theorem mul_eq_zero_of_mem_support {η : I → IndexSubset δ g → F}
    (h : ∀ i j, (piC δ g 1).map (Int.cast : ℤ → F) *ᵥ tensorOfTwo (η i) (η j) = 0) (j : I) {x : Fin δ → F}
    (hx : x ∈ support η) : wedgeMul (g + 1) (vec x) (η j) = 0 := by
  rw [support_eq_span] at hx
  ext W
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, f, rfl⟩ := hx
    simpa [h i j] using mul_contr f (η i) (η j) W
  | zero => simp [wedgeMul_vec_left]
  | add _ _ _ _ h h' => simpa [wedgeMul_vec_left, add_mul, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) h h'
  | smul c _ _ h => simpa [wedgeMul_vec_left, Finset.mul_sum, mul_assoc, mul_left_comm c] using congrArg (c * ·) h

/-- Proof of 21.2, Step 4: if `w_r ∧ η = 0` for linearly independent `w_1, …, w_n`, then `η` is divisible by
`w_1 ∧ … ∧ w_n`. -/
theorem exists_eq_mul {w : Fin n → Fin δ → F} (hw : LinearIndependent F w) {η : IndexSubset δ g → F}
    (h : ∀ r, wedgeMul (g + 1) (vec (w r)) η = 0) : ∃ ζ : IndexSubset δ (g - n) → F, η = wedgeMul g (wedge w) ζ := by
  obtain ⟨hn, γ, hγ, hc⟩ := Matrix.exists_isUnit_col hw
  set η' := compound g γ⁻¹ *ᵥ η
  have key (S : IndexSubset δ g) (hS : ¬(head hn).1 ⊆ S.1) : η' S = 0 := by
    obtain ⟨r, hr, hrS⟩ := Finset.not_subset.1 hS
    have h1 := congrArg (compound (g + 1) γ⁻¹ *ᵥ ·) (h ⟨r, mem_head.1 hr⟩)
    simp only [compound_mulVec_wedgeMul, compound_mulVec_vec, ← hc, inv_mulVec_col hγ, mulVec_zero] at h1
    replace h1 := congrFun h1 ⟨insert r S.1, by simp [Finset.card_insert_of_notMem hrS, S.card]⟩
    rw [wedgeMul_vec_left, Finset.sum_eq_single r (fun s _ hs => by simp [Fin.ext_iff, Fin.val_ne_of_ne hs])
      (by simp), sum_shuffle_right S (by simp [Finset.sdiff_singleton_eq_erase, hrS])] at h1
    simpa [cast_shuffle_ne_zero (Finset.disjoint_singleton_left.2 hrS) (Finset.insert_eq _ _).symm] using h1
  have e : η' = wedgeMul g (Pi.single (head hn) 1) fun T : IndexSubset δ (g - n) =>
      ∑ S : IndexSubset δ g, (shuffle (head hn).1 T.1 S.1 : F) * η' S := by
    ext S
    rw [wedgeMul_eq_sum, Finset.sum_eq_single (head hn) (fun _ _ hQ => by simp [hQ]) (by simp), Pi.single_eq_same]
    by_cases hS : (head hn).1 ⊆ S.1
    · let T : IndexSubset δ (g - n) := ⟨S.1 \ (head hn).1, by simp [Finset.card_sdiff_of_subset hS]⟩
      have hu : (head hn).1 ∪ T.1 = S.1 := Finset.union_sdiff_of_subset hS
      rw [sum_shuffle_right T rfl, sum_shuffle_union S hu, one_mul, ← mul_assoc, ← Int.cast_mul,
        shuffle_mul_self Finset.disjoint_sdiff hu, Int.cast_one, one_mul]
    · rw [key S hS, Finset.sum_eq_zero fun T _ => ?_]
      rw [not_not.1 (mt shuffle_ne_zero_iff.1 fun e => hS (Finset.subset_union_left.trans e.2.subset)), Int.cast_zero,
        zero_mul]
  have e' : compound n γ *ᵥ Pi.single (head hn) 1 = wedge w := by
    rw [mulVec_single_one, ← wedge_col_castLE, funext hc]
  exact ⟨_, (compound_inv_cancel hγ η).symm.trans
    ((congrArg _ e).trans ((compound_mulVec_wedgeMul ..).trans (congrArg (wedgeMul g · _) e')))⟩

/-- Proof of 21.2, Step 4: `dim W_E ≤ g`, and `dim W_E = g` as `0 ≠ η_j ∈ ∧^g W_E`. -/
theorem finrank_support [Nonempty I] {η : I → IndexSubset δ g → F} (h0 : ∀ i, η i ≠ 0)
    (h : ∀ i j, (piC δ g 1).map (Int.cast : ℤ → F) *ᵥ tensorOfTwo (η i) (η j) = 0) :
    Module.finrank F (support η) = g := by
  obtain ⟨j⟩ := ‹Nonempty I›
  obtain ⟨w, hw, e⟩ := exists_basis (support η)
  refine le_antisymm (not_lt.1 fun hlt => h0 j ?_) (not_lt.1 fun hlt => h0 j ?_)
  · obtain ⟨ζ, hζ⟩ := exists_eq_mul hw fun r => mul_eq_zero_of_mem_support h j (e.le (Submodule.subset_span ⟨r, rfl⟩))
    exact hζ.trans
      (funext fun S => (wedgeMul_eq_sum ..).trans <| Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rw [shuffle_eq_zero_of_ne (by omega), Int.cast_zero, zero_mul])
  · obtain ⟨ζ, hζ⟩ := (wedgeSpan_span_eq_range w).le (e.symm ▸ (isLeast_support η).1 j)
    have : IsEmpty (IndexSubset (Module.finrank F (support η)) g) := ⟨fun S => hlt.not_ge S.le⟩
    rw [← hζ, Subsingleton.elim ζ 0, map_zero]

/-- For a space `W` of dimension `g`, `∧^g W` is the line that the exterior product of a basis spans. -/
theorem exists_wedgeSpan_eq {W : Submodule F (Fin δ → F)} (h : Module.finrank F W = g) :
    ∃ w : Fin g → Fin δ → F, LinearIndependent F w ∧ Submodule.span F (Set.range w) = W ∧
      wedgeSpan g W = Submodule.span F {wedge w} := by
  subst h
  obtain ⟨w, hw, e⟩ := exists_basis W
  exact ⟨w, hw, e, (congrArg _ e.symm).trans (wedgeSpan_span w)⟩

/-! ### Tensor powers of `∧^g` -/

/-- The span of the powers `ξ ⊗ … ⊗ ξ` of decomposable vectors `ξ` consists of symmetric tensors. -/
theorem comp_perm {ι : Type} [Fintype ι] {y : (ι → IndexSubset δ g) → F} (hy : y ∈ VW δ (fun _ : ι => g) F)
    (τ : Equiv.Perm ι) (A : ι → IndexSubset δ g) : y (A ∘ τ) = y A := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (.proj (A ∘ τ)) (.proj A))).2 ?_ hy
  rintro _ ⟨z, x, -, rfl⟩
  exact congrArg (z * ·) (Equiv.prod_comp τ fun i => wedge (fun r => x.col (r.castLE (A i).le)) (A i))

/-- Proof of 21.2, Step 4: `y = ∑ η_i ⊗ z_i` with `η_i ≠ 0` and linearly independent `z_i`. -/
theorem exists_eq_sum (y : (Fin (n + 1) → IndexSubset δ g) → F) :
    ∃ (I : Type) (_ : Fintype I) (η : I → IndexSubset δ g → F)
    (z : I → (Fin n → IndexSubset δ g) → F), (∀ i, η i ≠ 0) ∧ LinearIndependent F z ∧
      ∀ S B, y (Fin.cons S B) = ∑ i, η i S * z i B := by
  classical
  refine ⟨{B : Fin n → IndexSubset δ g // (fun S => y (Fin.cons S B)) ≠ 0},
    inferInstance, fun B S => y (Fin.cons S B.1),
    fun B => Pi.single B.1 1, fun B => B.2, (Pi.linearIndependent_single_one _ F).comp _ Subtype.val_injective,
    fun S B => ?_⟩
  by_cases hB : (fun S => y (Fin.cons S B)) = 0
  · exact (congrFun hB S).trans (Finset.sum_eq_zero fun B' _ =>
      mul_eq_zero_of_right _ (Pi.single_eq_of_ne (fun e : B = B'.1 => B'.2 (e ▸ hB)) _)).symm
  · rw [Finset.sum_eq_single ⟨B, hB⟩ (fun B' _ h =>
      mul_eq_zero_of_right _ (Pi.single_eq_of_ne (fun e : B = B'.1 => h (Subtype.ext e.symm)) _)) (by simp)]
    simp

/-- Proof of 21.2, Step 4: `π_1`, applied to the factors `1` and `m + 1`, vanishes at the `ξ^(2m)` with decomposable
`ξ`, hence on their span. -/
theorem piC_one_eq_zero (hg : g ≤ δ) {t : (Fin (n + 1) ⊕ Fin (n + 1) → IndexSubset δ g) → F}
    (ht : t ∈ VW δ (fun _ => g) F) (B B' : Fin n → IndexSubset δ g) : ((piC δ g 1).map (Int.cast : ℤ → F) *ᵥ
      fun p => t (Sum.elim (Fin.cons p.1 B) (Fin.cons p.2 B'))) = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (((piC δ g 1).map (Int.cast : ℤ → F)).mulVecLin ∘ₗ
    LinearMap.funLeft F F fun p : IndexSubset δ g × IndexSubset δ g => Sum.elim (Fin.cons p.1 B) (Fin.cons p.2 B')))).2
      ?_ ht
  rintro _ ⟨z, γ, -, rfl⟩
  let x (r : Fin g) := γ.col (r.castLE hg)
  have := congrArg ((z * (∏ k, wedge x (B k)) * ∏ k, wedge x (B' k)) • ·) (piC_mulVec_wedge (c := 1) one_pos x)
  simp only [smul_zero, ← mulVec_smul] at this
  refine Eq.trans (congrArg (_ *ᵥ ·) (funext fun p => ?_)) this
  simp only [x, wordVal, LinearMap.funLeft_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, tensorOfTwo_apply]
  ring

/-- Proof of 21.2, Step 4: as `π_1` vanishes at `y ⊗ y`, we have `π_1 (η_i ⊗ η_j) = 0` for all `i, j`. -/
theorem piC_one_eq_zero_of_sum [Fintype I] {y : (Fin (n + 1) → IndexSubset δ g) → F} {η : I → IndexSubset δ g → F}
    {z : I → (Fin n → IndexSubset δ g) → F} (hz : LinearIndependent F z)
    (e : ∀ S B, y (Fin.cons S B) = ∑ i, η i S * z i B)
    (h : ∀ B B', ((piC δ g 1).map (Int.cast : ℤ → F) *ᵥ fun p => y (Fin.cons p.1 B) * y (Fin.cons p.2 B')) = 0)
    (i j : I) : (piC δ g 1).map (Int.cast : ℤ → F) *ᵥ tensorOfTwo (η i) (η j) = 0 := by
  ext q
  refine Fintype.linearIndependent_iff.1 hz
    (fun j => ((piC δ g 1).map (Int.cast : ℤ → F) *ᵥ tensorOfTwo (η i) (η j)) q) (funext fun B' => ?_) j
  refine Fintype.linearIndependent_iff.1 hz (fun i => (∑ j,
    ((piC δ g 1).map (Int.cast : ℤ → F) *ᵥ tensorOfTwo (η i) (η j)) q • z j) B') (funext fun B => ?_) i
  refine Eq.trans ?_ (congrFun (h B B') q)
  simp only [e, mulVec, dotProduct, tensorOfTwo_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Proof of 21.2, Step 4: a symmetric tensor in `X ⊗ (∧^g)^(⊗ (m-1))` lies in `X` with respect to every factor. -/
theorem update_mem {X : Submodule F (IndexSubset δ g → F)} {y : (Fin (n + 1) → IndexSubset δ g) → F}
    (hs : ∀ (τ : Equiv.Perm (Fin (n + 1))) A, y (A ∘ τ) = y A) (h : ∀ B, (fun S => y (Fin.cons S B)) ∈ X)
    (A : Fin (n + 1) → IndexSubset δ g) (k : Fin (n + 1)) : (fun S => y (Function.update A k S)) ∈ X := by
  convert h (Fin.tail (A ∘ Equiv.swap 0 k)) using 2 with S
  rw [← hs (Equiv.swap 0 k), Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right,
    ← Fin.update_cons_zero (x := (A ∘ Equiv.swap 0 k) 0), Fin.cons_self_tail]

/-- A tensor that lies in the line `F w` with respect to every factor lies in `(F w)^(⊗ m) = F w^m`. -/
theorem exists_eq_pow {w : IndexSubset δ g → F} (hw : w ≠ 0) {y : (Fin m → IndexSubset δ g) → F}
    (h : ∀ A k, (fun S => y (Function.update A k S)) ∈ Submodule.span F {w}) : ∃ z, ∀ A, y A = z * ∏ i, w (A i) := by
  obtain ⟨S₀, hw⟩ := Function.ne_iff.1 hw
  have hsl (A : Fin m → IndexSubset δ g) (k : Fin m) : y A * w S₀ = y (Function.update A k S₀) * w (A k) := by
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (h A k)
    have h1 := congrFun hz (A k)
    have h2 := congrFun hz S₀
    simp only [Function.update_eq_self, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [← h1, ← h2]
    ring
  have key (A : Fin m → IndexSubset δ g) (K : Finset (Fin m)) :
      y A * w S₀ ^ K.card = y (K.piecewise (fun _ => S₀) A) * ∏ k ∈ K, w (A k) := by
    induction K using Finset.induction_on with
    | empty => simp
    | insert k K hk ih =>
      rw [Finset.card_insert_of_notMem hk, Finset.prod_insert hk, Finset.piecewise_insert, pow_succ, ← mul_assoc, ih,
        mul_right_comm, hsl _ k, Finset.piecewise_eq_of_notMem _ _ _ hk, mul_assoc]
  refine ⟨y (fun _ => S₀) / w S₀ ^ m, fun A => ?_⟩
  have := key A Finset.univ
  rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at this
  rw [div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ (pow_ne_zero _ hw)]

end Purity

open Purity in
/-- Proof of 21.2, Step 4: if `y ≠ 0` lies in the span of the `ξ^m` and `y ⊗ y` in that of the `ξ^(2m)`, with `ξ`
decomposable, then `y = z w^m` for the exterior product `w` of a basis of `W_E`. -/
theorem exists_eq_pow_wedge (hg : g ≤ δ) (hm : 0 < m) {y : (Fin m → IndexSubset δ g) → F} (h0 : y ≠ 0)
    (hy : y ∈ VW δ (fun _ => g) F)
    (h : (fun A => y (A ∘ Sum.inl) * y (A ∘ Sum.inr)) ∈ VW δ (fun _ : Fin m ⊕ Fin m => g) F) :
    ∃ (z : F) (x : Fin g → Fin δ → F), LinearIndependent F x ∧ ∀ A, y A = z * ∏ i, wedge x (A i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨I, _, η, z, hη, hz, e⟩ := exists_eq_sum y
  have : Nonempty I := not_isEmpty_iff.1 fun _ => h0 (funext fun A => by
    simpa using e (A 0) (Fin.tail A))
  have hπ := piC_one_eq_zero_of_sum hz e (piC_one_eq_zero hg h)
  obtain ⟨x, hx, -, hW⟩ := exists_wedgeSpan_eq (finrank_support hη hπ)
  have h1 (B) : (fun S => y (Fin.cons S B)) ∈ wedgeSpan g (support η) := by
    convert sum_mem fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (z i B) ((isLeast_support η).1 i) using 1
    exact funext fun S => by simp [e, mul_comm]
  have hw : wedge x ≠ 0 := fun e => hη this.some (by simpa [hW, e] using (isLeast_support η).1 this.some)
  obtain ⟨c, hc⟩ := exists_eq_pow hw (update_mem (comp_perm hy) (hW ▸ h1))
  exact ⟨c, x, hx, hc⟩

end QL.Square
