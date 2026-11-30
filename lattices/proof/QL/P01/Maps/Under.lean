/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Computed
import QL.P01.Weyl.Poly
import QL.P01.Weyl.Word
public import QL.P01.WeylLattice.Products
import QL.P01.Weyl.Full
import QL.P01.Square.PurityCore
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Tensor.Shuffle

/-! # The proof of Lemma D.1, Step 4: products of forms, and `W` from the line `(∧^g W)^(⊗ m)` -/

public section

namespace QL

open Matrix Shape Square Purity

open scoped Kronecker

variable {δ g m : ℕ}

section Products

variable {R : Type} [CommRing R]

/-- The values of a product of two forms at flag vectors are the products of the values. -/
theorem ssVal_form_add {ν ν' : Shape δ} (φ : Matrix (SST ν) (SST ν) R) (φ' : Matrix (SST ν') (SST ν') R)
    (x y : Matrix (Fin δ) (Fin δ) R) :
    ssVal (ν + ν') x ⬝ᵥ (((ssAdd ν ν').map Int.cast)ᵀ * (φ ⊗ₖ φ') * (ssAdd ν ν').map Int.cast) *ᵥ ssVal (ν + ν') y =
      (ssVal ν x ⬝ᵥ φ *ᵥ ssVal ν y) * (ssVal ν' x ⬝ᵥ φ' *ᵥ ssVal ν' y) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, ssAdd_mulVec_ssVal,
    ssAdd_mulVec_ssVal, kronecker_mulVec_tensorOfTwo, tensorOfTwo_dotProduct]

/-- Proof of D.1, Step 4: the value of the product at two flag vectors is the product of the values. -/
theorem ssVal_formProd (x y : Matrix (Fin δ) (Fin δ) R) (F : List (ShapeForm δ R)) :
    ssVal _ x ⬝ᵥ formProd F *ᵥ ssVal _ y = (F.map fun a => ssVal a.1 x ⬝ᵥ a.2 *ᵥ ssVal a.1 y).prod := by
  induction F with
  | nil =>
    simp [formProd, dotProduct, ssVal, wordVal]
  | cons a F ih => exact (ssVal_form_add ..).trans (congrArg _ ih)

end Products

namespace Maps

variable {E : Type} [Field E]

/-- The tensor `ξ^m`. -/
@[expose] def powVec (hg : g ≤ δ) (m : ℕ) (ξ : IndexSubset δ g → E) : Tab (m • ω δ g) → E :=
  fun A => ∏ i, ξ ((A i).cast (len_smul_ω hg i))

/-- Proof of D.1, Step 4: the coordinate of `z ξ^m` at `(S₀, …, S₀, S)` is `z ξ_(S₀)^(m-1) ξ_S`. -/
theorem smul_powVec_lastTab (hm : 1 ≤ m) (h0 : 0 < g) (hg : g ≤ δ) (z : E) (ξ : IndexSubset δ g → E)
    (S₀ S : IndexSubset δ g) :
    (z • powVec hg m ξ) (lastTab m S₀ S) = z * ξ S₀ ^ (m - 1) * ξ S := by
  have e : powVec hg m ξ (lastTab m S₀ S) = ∏ i : Fin (m • ω δ g).cols, ξ (if i.1 + 1 = m then S else S₀) := rfl
  rw [Pi.smul_apply, e, smul_eq_mul, mul_assoc, Fin.prod_univ_eq_prod_range fun i => ξ (if i + 1 = m then S else S₀),
    cols_smul, cols_ω h0 hg, mul_one]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Finset.prod_range_succ, Finset.prod_congr rfl fun i hi => by
    rw [ite_eq_right (by simpa using (Finset.mem_range.1 hi).ne)]]
  simp

/-- Proof of D.1, Step 4: the coordinate of `z ξ^m` at `(S₀, …, S₀)` is `z ξ_(S₀)^m`. -/
theorem smul_powVec_lastTab_self (hm : 1 ≤ m) (h0 : 0 < g) (hg : g ≤ δ) (z : E) (ξ : IndexSubset δ g → E)
    (S₀ : IndexSubset δ g) :
    (z • powVec hg m ξ) (lastTab m S₀ S₀) = z * ξ S₀ ^ m := by
  rw [smul_powVec_lastTab hm h0, mul_assoc, pow_sub_one_mul (by omega)]

/-- Proof of D.1, Step 4: for a set `S₀` with `ξ_(S₀) ≠ 0` the ratios determine `ξ` up to a nonzero scalar. -/
theorem ratios_smul_powVec (hm : 1 ≤ m) (h0 : 0 < g) (hg : g ≤ δ) {z : E} (hz : z ≠ 0) {ξ : IndexSubset δ g → E}
    {S₀ : IndexSubset δ g} (hS : ξ S₀ ≠ 0) : ratios m S₀ (z • powVec hg m ξ) = (ξ S₀)⁻¹ • ξ := by
  ext S
  rw [ratios, smul_powVec_lastTab hm h0, smul_powVec_lastTab hm h0,
    mul_div_mul_left _ _ (mul_ne_zero hz (pow_ne_zero _ hS)), div_eq_inv_mul]
  rfl

private theorem mem_wedgeKer {ξ : IndexSubset δ g → E} {x : Fin δ → E} :
    x ∈ wedgeKer ξ ↔ wedgeMul (g + 1) (vec x) ξ = 0 := by
  simp only [wedgeKer, LinearMap.mem_ker, mulVecLin_apply, funext_iff, wedgeMul_vec_left, mulVec, dotProduct, of_apply,
    Finset.sum_mul, mul_assoc, mul_comm (ξ _)]

theorem wedgeKer_smul {c : E} (hc : c ≠ 0) (ξ : IndexSubset δ g → E) : wedgeKer (c • ξ) = wedgeKer ξ := by
  ext x
  simp only [mem_wedgeKer, funext_iff, wedgeMul_vec_left, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum, Pi.zero_apply, mul_eq_zero, hc, false_or]

/-- `u ∧ e_T = 0` if and only if `u` vanishes outside `T`. -/
private theorem mem_wedgeKer_single [CharZero E] {u : Fin δ → E} {T : IndexSubset δ g} :
    u ∈ wedgeKer (Pi.single T 1) ↔ ∀ b ∉ T.1, u b = 0 := by
  have coord (W : IndexSubset δ (g + 1)) : wedgeMul _ (vec u) (Pi.single T 1) W = ∑ b, shuffle {b} T.1 W.1 * u b := by
    simp [wedgeMul_vec_left, Pi.single_apply]
  simp only [mem_wedgeKer, funext_iff, coord]
  refine ⟨fun h b hb => ?_, fun h W => Finset.sum_eq_zero fun b _ => ?_⟩
  · have h1 := h ⟨insert b T.1, by simp [Finset.card_insert_of_notMem hb, T.card]⟩
    rw [Fintype.sum_eq_single b fun a ha => ?_] at h1
    · simpa [shuffle_ne_zero_iff.2 ⟨Finset.disjoint_singleton_left.2 hb, (Finset.insert_eq b T.1).symm⟩]
        using h1
    · rw [not_not.1 (mt shuffle_ne_zero_iff.1 fun e => ?_), Int.cast_zero, zero_mul]
      simpa [hb, ha.symm] using e.2.ge (Finset.mem_insert_self ..)
  · by_cases hb : b ∈ T.1
    · simp [shuffle, hb]
    · simp [h b hb]

/-- `x ∧ x_1 ∧ … ∧ x_g = 0` if and only if `x` lies in the span of the `x_a`, the first columns of `γ` (proofs of
Lemma D.1, Step 4, and of Proposition 25.15, Step 2). -/
theorem wedgeKer_wedge [CharZero E] (hg : g ≤ δ) {γ : Matrix (Fin δ) (Fin δ) E} (hγ : IsUnit γ) :
    wedgeKer (wedge fun r => γ.col (r.castLE hg)) =
      Submodule.span E (Set.range fun r : Fin g => γ.col (r.castLE hg)) := by
  ext x
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.2 hγ x
  have inj := mulVec_injective_of_isUnit hγ
  have columns : (Set.range fun r : Fin g => γ.col (r.castLE hg)) =
      γ.mulVecLin '' (Pi.basisFun E _ '' Set.range (Fin.castLE hg)) := by
    simp [← Set.range_comp, Function.comp_def]
  have in_basis : wedgeMul (g + 1) (vec (γ *ᵥ u)) (wedge fun r => γ.col (r.castLE hg)) =
      compound (g + 1) γ *ᵥ wedgeMul (g + 1) (vec u) (Pi.single (head hg) 1) := by
    rw [compound_mulVec_wedgeMul, compound_mulVec_wedge, mulVec_single_one, wedge_col_castLE]
  rw [mem_wedgeKer, in_basis, ← mulVec_zero (compound _ γ), (injective_compound_mulVec inj _).eq_iff, ← mem_wedgeKer,
    mem_wedgeKer_single]
  rw [columns, ← Submodule.map_span, ← mulVecLin_apply, ← Submodule.mem_comap,
    Submodule.comap_map_eq_of_injective inj, Module.Basis.mem_span_image]
  simp [Set.subset_def, mem_head, not_imp_comm]

theorem firstCol_spec (hg : g ≤ δ) {y : Tab (m • ω δ g) → E} (h : ∃ S, y (lastTab m S S) ≠ 0) :
    y (lastTab m (firstCol hg y) (firstCol hg y)) ≠ 0 := by
  classical
  obtain ⟨S, hS⟩ := h
  unfold firstCol
  cases e : (Enumeration.list : List (IndexSubset δ g)).find? fun S => y (lastTab m S S) ≠ 0 with
  | none => simpa [hS] using List.find?_eq_none.1 e S (Enumeration.complete S)
  | some T => simpa using List.find?_some e

/-- Proof of D.1, Step 4: for `y = z ξ^m ≠ 0` the procedure finds `{x | x ∧ ξ = 0}`. -/
theorem under_eq (hm : 1 ≤ m) (h0 : 0 < g) (hg : g ≤ δ) {y : SST (m • ω δ g) → E} {z : E} (hz : z ≠ 0)
    {ξ : IndexSubset δ g → E} (hξ : ξ ≠ 0) (hy : yM _ E *ᵥ y = z • powVec hg m ξ) : under hg y = wedgeKer ξ := by
  have ne (S) : (z • powVec hg m ξ) (lastTab m S S) ≠ 0 ↔ ξ S ≠ 0 := by
    simp only [smul_powVec_lastTab_self hm h0, ne_eq, mul_eq_zero, hz, false_or, pow_eq_zero_iff (by omega : m ≠ 0)]
  have first := (ne _).1 (firstCol_spec hg ((Function.ne_iff.1 hξ).imp fun S => (ne S).2))
  rw [under, hy, ratios_smul_powVec hm h0 hg hz first, wedgeKer_smul (inv_ne_zero first)]

/-- A flag vector of shape `m ω_g` is the tensor `ξ^m` for the exterior product `ξ` of the first `g` columns. -/
theorem wordVal_eq_powVec (hg : g ≤ δ) (γ : Matrix (Fin δ) (Fin δ) E) :
    wordVal (m • ω δ g).len γ = powVec hg m (wedge fun r => γ.col (r.castLE hg)) := by
  ext A
  rw [wedge_col_castLE, wordVal_apply (len_le _), wordMat, of_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← compound_cast (len_smul_ω hg i), headWord, head_cast, col_apply]

private theorem wedge_col_ne_zero (hg : g ≤ δ) {γ : Matrix (Fin δ) (Fin δ) E} (hγ : IsUnit γ) :
    wedge (fun r => γ.col (r.castLE hg)) ≠ 0 := by
  rw [wedge_col_castLE, ← mulVec_single_one, ← mulVec_zero (compound g γ)]
  exact (injective_compound_mulVec (mulVec_injective_of_isUnit hγ) g).ne (by simp)

/-- For a nonzero multiple of the flag vector of `γ` the procedure finds the span of the first `g` columns of `γ`. -/
theorem under_smul_ssVal [CharZero E] (hm : 1 ≤ m) (h0 : 0 < g) (hg : g ≤ δ) {z : E} (hz : z ≠ 0)
    {γ : Matrix (Fin δ) (Fin δ) E} (hγ : IsUnit γ) : under hg (z • ssVal (m • ω δ g) γ) =
      Submodule.span E (Set.range fun r : Fin g => γ.col (r.castLE hg)) := by
  rw [under_eq hm h0 hg hz (wedge_col_ne_zero hg hγ), wedgeKer_wedge hg hγ]
  rw [mulVec_smul, yM_mulVec_ssVal, wordVal_eq_powVec]

private theorem firstRow_spec {ι : Type} [Fintype ι] [Enumeration ι] [IsFormallyReal E] {J : Submodule E (ι → E)}
    (h : J ≠ ⊥) :
    firstRow J ≠ 0 ∧ firstRow J ∈ J := by
  classical
  unfold firstRow
  cases e : ((Enumeration.list : List ι).map (projOf J).row).find? (· ≠ 0) with
  | none =>
    refine absurd ((span_projOf J).symm.trans (Submodule.span_eq_bot.2 ?_)) h
    rintro _ ⟨j, rfl⟩
    simpa using List.find?_eq_none.1 e _ (List.mem_map_of_mem (Enumeration.complete j))
  | some x =>
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    exact ⟨by simpa using List.find?_some e, (span_projOf J).le (Submodule.subset_span ⟨j, rfl⟩)⟩

/-- The procedure reads ratios of coordinates only. -/
theorem under_smul (hg : g ≤ δ) {c : E} (hc : c ≠ 0) (y : SST (m • ω δ g) → E) : under hg (c • y) = under hg y := by
  have first : firstCol hg (c • yM _ E *ᵥ y) = firstCol hg (yM _ E *ᵥ y) :=
    congrArg (fun p => (List.find? p _).getD _) (funext fun _ => decide_eq_decide.2 (by simp [hc]))
  have same (S₀) : ratios m S₀ (c • yM _ E *ᵥ y) = ratios m S₀ (yM _ E *ᵥ y) :=
    funext fun _ => mul_div_mul_left _ _ hc
  rw [under, mulVec_smul, first, same, under]

/-- Every nonzero vector of a line gives the same space. -/
theorem underLine_span [IsFormallyReal E] (hg : g ≤ δ) {y : SST (m • ω δ g) → E} (h0 : y ≠ 0) :
    underLine hg (.span E {y}) = under hg y := by
  obtain ⟨ne, mem⟩ := firstRow_spec (J := .span E {y}) (mt Submodule.span_singleton_eq_bot.1 h0)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 mem
  rw [underLine, ← hc, under_smul hg (left_ne_zero_of_smul (hc.trans_ne ne))]

variable [NumberField E] {U : HermitianLattice E (Fin δ)} [U.Full] {W : U.Saturated}

/-- Proof of D.1, Step 4: the vector in (d) is `y = z ξ^m` with `z ∈ E` and `0 ≠ ξ ∈ ∧^g W_E`, and
`W = U ∩ {x | x ∧ ξ = 0}`. -/
theorem exists_eq_smul_powVec (hW : moduleRank W.1 = g) (hg : g ≤ δ) {y : Tab (m • ω δ g) → E} (h0 : y ≠ 0)
    (hy : y ∈ Submodule.span E (flagLine (m • ω δ g) fun _ => W : Set (Tab (m • ω δ g) → E))) :
    ∃ (z : E) (x : Fin g → Fin δ → E), z ≠ 0 ∧ (∀ a, x a ∈ W.span) ∧ wedge x ≠ 0 ∧ y = z • powVec hg m (wedge x) ∧
      U.saturatedCut (wedgeKer (wedge x)) = W := by
  have h := U.exists_isPseudoBasis_chain (C := {W}) (Set.pairwise_singleton ..)
  rw [U.rk_eq_card, Fintype.card_fin] at h
  obtain ⟨𝔞, e, b, h⟩ := h
  have hγ : IsUnit (of e)ᵀ := linearIndependent_cols_iff_isUnit.1 b.indep
  have hS : W.span = .span E (Set.range fun r : Fin g => (of e)ᵀ.col (r.castLE hg)) :=
    IsPseudoBasis.span_eq (𝔞 := 𝔞 ∘ Fin.castLE hg) ⟨fun _ => b.ne _, b.indep.comp _ (Fin.castLE_injective hg), by
      rw [h W rfl, hW]
      exact le_antisymm (iSup₂_le fun a ha => le_iSup_of_le ⟨a, ha⟩ le_rfl)
        (iSup_le fun r => le_iSup₂_of_le (r.castLE hg) r.2 le_rfl)⟩
  rw [flagLine_const_eq_line hg m hγ hS] at hy
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (((HermitianLattice.span_intersection ..).le hy).2)
  refine ⟨z, fun r => (of e)ᵀ.col (r.castLE hg), left_ne_zero_of_smul (hz ▸ h0),
    fun a => hS.ge (Submodule.subset_span ⟨a, rfl⟩), wedge_col_ne_zero hg hγ, ?_, ?_⟩
  · rw [← hz, wordVal_eq_powVec]
  · rw [wedgeKer_wedge hg hγ, ← hS, W.saturatedCut_span]

/-- Proof of D.1, Step 4: the procedure finds `W` from a nonzero vector `y` of the span of `(∧^g W)^(⊗ m)`, given by its
coordinates `x_Q`. -/
theorem cutSat_under (hW : moduleRank W.1 = g) (h0 : 0 < g) (hg : g ≤ δ) (hm : 1 ≤ m) {y : SST (m • ω δ g) → E}
    (hy0 : y ≠ 0) (hy : yM _ E *ᵥ y ∈ Submodule.span E (flagLine (m • ω δ g) fun _ => W : Set (Tab (m • ω δ g) → E))) :
    U.saturatedCut (under hg y) = W := by
  obtain ⟨z, x, hz, -, hx, e, h⟩ := exists_eq_smul_powVec hW hg
    (fun e => hy0 (yMat_injective (e.trans (mulVec_zero _).symm))) hy
  rw [under_eq hm h0 hg hz hx e, h]

end Maps

end QL
