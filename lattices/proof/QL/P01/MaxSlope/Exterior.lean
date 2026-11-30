/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Slopes
import QL.P01.Square.PurityCore
import QL.LinAlg.Tensor.Two
import QL.Lattice.Hermitian.Product.Wedge
import QL.LinAlg.Tensor.Shuffle

/-! # The exterior product in coordinates

The product `x ∧ y`, the pairing into the top exterior power and the totally isotropic subspaces of `∧² F⁴`
(Remark 25.18, third and fourth items). -/

public section

namespace QL

open Matrix Module Square.Purity

open scoped Kronecker

variable {δ a b : ℕ} {R : Type} [CommRing R]

private theorem shuffle_comm (S T W : Finset (Fin δ)) : shuffle S T W = (-1) ^ (S.card * T.card) * shuffle T S W := by
  simp only [shuffle, disjoint_comm (a := T) (b := S), Finset.union_comm T S]
  split_ifs with h
  · rw [Finset.prod_comm (s := T), mul_comm S.card, pow_mul, ← Finset.prod_const, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht => ?_
    rcases (Finset.disjoint_iff_ne.1 h.1 s hs t ht).lt_or_gt with e | e <;> simp [e, e.not_gt]
  · simp

/-- PAPER. Remark 25.18, fourth item: the exterior product `∧² × ∧² → ∧⁴` is symmetric. -/
theorem wedgeMul_comm (x y : IndexSubset δ 2 → R) : wedgeMul 4 x y = wedgeMul 4 y x := by
  ext W
  simp only [wedgeMul, wedgeMat, mulVec, dotProduct, tensorOfTwo, map_apply, of_apply]
  refine Fintype.sum_equiv (.prodComm ..) _ _ fun p => ?_
  rw [shuffle_comm, p.1.card, p.2.card]
  simp [mul_comm]

/-! ## The pairing into the top exterior power -/

/-- The map `∧^a → (∧^b)^∨ ⊗ ∧^δ`, `x ↦ (y ↦ x ∧ y)`. -/
@[expose] def hodgeMat (δ a b : ℕ) : Matrix (IndexSubset δ b × IndexSubset δ δ) (IndexSubset δ a) ℤ :=
  of fun p S => shuffle S.1 p.1.1 p.2.1

theorem wedgeMul_apply (x : IndexSubset δ a → R) (y : IndexSubset δ b → R) (W : IndexSubset δ δ) :
    wedgeMul δ x y W = y ⬝ᵥ fun T => ((hodgeMat δ a b).map Int.cast *ᵥ x) (T, W) := by
  simp only [wedgeMul, wedgeMat, hodgeMat, mulVec, dotProduct, tensorOfTwo_apply, map_apply, of_apply,
    Fintype.sum_prod_type_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem hodgeMat_ne_zero {p : IndexSubset δ b × IndexSubset δ δ} {S : IndexSubset δ a} :
    hodgeMat δ a b p S ≠ 0 ↔ p.1.1 = S.1ᶜ := by
  rw [hodgeMat, of_apply, IndexSubset.coe_eq_univ, shuffle_ne_zero_iff, eq_compl_iff_isCompl, isCompl_comm, isCompl_iff,
    codisjoint_iff]
  rfl

theorem transpose_mul_hodgeMat (h : a + b = δ) : (hodgeMat δ a b)ᵀ * hodgeMat δ a b = 1 := by
  ext S S'
  rw [mul_apply, Fintype.sum_eq_single
    (Set.powersetCard.compl ((add_comm b a).trans (h.trans (Fintype.card_fin δ).symm)) S, default) fun p hp =>
    mul_eq_zero_of_left (a := (hodgeMat δ a b)ᵀ S p) (by_contra fun h =>
      hp (Prod.ext (Subtype.ext (hodgeMat_ne_zero.1 h)) (Subsingleton.elim ..))) _, one_apply]
  split_ifs with e
  · exact e ▸ shuffle_mul_self disjoint_compl_right ((Finset.union_compl S.1).trans (IndexSubset.coe_eq_univ _).symm)
  · exact mul_eq_zero_of_right _ (by_contra fun h' => e (Subtype.ext (compl_injective (hodgeMat_ne_zero.1 h'))))

theorem hodgeMat_mul_transpose (h : a + b = δ) : hodgeMat δ a b * (hodgeMat δ a b)ᵀ = 1 :=
  (mul_eq_one_comm_of_card_eq _ _ _ (by
    subst h
    simp only [Fintype.card_prod, Fintype.card_unique, mul_one]
    simp only [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
    exact Nat.choose_symm_add)).1 (transpose_mul_hodgeMat h)

theorem isUnit_det_compound {c : ℕ} {g : Matrix (Fin δ) (Fin δ) R} (hg : IsUnit g) :
    IsUnit (compound c g).det := by
  obtain ⟨g', h⟩ := hg.exists_right_inv
  exact (isUnit_iff_isUnit_det _).1 (.of_mul_eq_one (compound c g') (by rw [← compound_mul, h, compound_one]))

/-- The map `x ↦ (y ↦ x ∧ y)` is equivariant. -/
theorem hodgeMat_mul_compound {g : Matrix (Fin δ) (Fin δ) R} (hg : IsUnit g) :
    (hodgeMat δ a b).map Int.cast * compound a g =
      ((compound b g)⁻¹ᵀ ⊗ₖ compound δ g) * (hodgeMat δ a b).map Int.cast := by
  have hu := isUnit_det_compound (c := b) hg
  have intertwines : ((compound b g)ᵀ ⊗ₖ (1 : Matrix (IndexSubset δ δ) (IndexSubset δ δ) R)) *
      ((hodgeMat δ a b).map (Int.cast : ℤ → R) * compound a g) =
      ((1 : Matrix (IndexSubset δ b) (IndexSubset δ b) R) ⊗ₖ compound δ g) *
        (hodgeMat δ a b).map (Int.cast : ℤ → R) := by
    ext ⟨T, W⟩ S
    have := sum_shuffle_mul_compound g S T W
    rw [Finset.sum_comm] at this
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, hodgeMat, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc,
      -Finset.univ_unique] using this
  rw [← Matrix.mul_one (compound b g)⁻¹ᵀ, ← Matrix.one_mul (compound δ g), mul_kronecker_mul, Matrix.mul_assoc,
    ← intertwines, ← Matrix.mul_assoc (_ ⊗ₖ _), ← mul_kronecker_mul, ← transpose_mul, mul_nonsing_inv _ hu,
    transpose_one, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

/-! ## Totally isotropic subspaces of `∧² F⁴` -/

theorem wedge_pair_apply (u w : Fin δ → R) (S : IndexSubset δ 2) :
    wedge ![u, w] S =
      u (S.increasingList 0) * w (S.increasingList 1) - w (S.increasingList 0) * u (S.increasingList 1) := by
  simp [wedge_apply, det_fin_two, mul_comm]

/-- The bilinear map `(u, w) ↦ u ∧ w`. -/
@[expose] def wedgeBil (R : Type) [CommRing R] (δ : ℕ) : (Fin δ → R) →ₗ[R] (Fin δ → R) →ₗ[R] IndexSubset δ 2 → R :=
  LinearMap.mk₂ R (fun u w => wedge ![u, w])
    (fun _ _ _ => funext fun _ => by simp only [wedge_pair_apply, Pi.add_apply]; ring)
    (fun _ _ _ => funext fun _ => by simp only [wedge_pair_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => funext fun _ => by simp only [wedge_pair_apply, Pi.add_apply]; ring)
    (fun _ _ _ => funext fun _ => by simp only [wedge_pair_apply, Pi.smul_apply, smul_eq_mul]; ring)

theorem wedgeBil_apply (u w : Fin δ → R) : wedgeBil R δ u w = wedge ![u, w] := rfl

theorem wedgeBil_self (u : Fin δ → R) : wedgeBil R δ u u = 0 :=
  funext fun _ => by simp [wedgeBil_apply, wedge_pair_apply]

theorem wedgeBil_swap (u w : Fin δ → R) : wedgeBil R δ u w = -wedgeBil R δ w u :=
  funext fun _ => by simp [wedgeBil_apply, wedge_pair_apply]

theorem compound_mulVec_wedgeBil {r : ℕ} (g : Matrix (Fin r) (Fin δ) R) (u w : Fin δ → R) :
    compound 2 g *ᵥ wedgeBil R δ u w = wedgeBil R r (g *ᵥ u) (g *ᵥ w) := by
  rw [wedgeBil_apply, wedgeBil_apply, compound_mulVec_wedge]
  congr 1
  ext s : 1
  fin_cases s <;> rfl

/-- The pair `{0, 1}`. -/
private def c01 : IndexSubset 4 2 := ⟨{0, 1}, rfl⟩
/-- The pair `{0, 2}`. -/
private def c02 : IndexSubset 4 2 := ⟨{0, 2}, rfl⟩
/-- The pair `{0, 3}`. -/
private def c03 : IndexSubset 4 2 := ⟨{0, 3}, rfl⟩
/-- The pair `{1, 2}`. -/
private def c12 : IndexSubset 4 2 := ⟨{1, 2}, rfl⟩
/-- The pair `{1, 3}`. -/
private def c13 : IndexSubset 4 2 := ⟨{1, 3}, rfl⟩
/-- The pair `{2, 3}`. -/
private def c23 : IndexSubset 4 2 := ⟨{2, 3}, rfl⟩

private theorem col_cases (S : IndexSubset 4 2) : S = c01 ∨ S = c02 ∨ S = c03 ∨ S = c12 ∨ S = c13 ∨ S = c23 := by
  have pairs : ∀ s : Finset (Fin 4), s.card = 2 →
    s = {0, 1} ∨ s = {0, 2} ∨ s = {0, 3} ∨ s = {1, 2} ∨ s = {1, 3} ∨ s = {2, 3} := by decide
  simpa only [Subtype.ext_iff] using! pairs S.1 S.card

private theorem univ_col : (Finset.univ : Finset (IndexSubset 4 2)) = {c01, c02, c03, c12, c13, c23} :=
  (Finset.eq_univ_of_forall fun S => by simpa using col_cases S).symm

private theorem ext_col {R : Type} {x y : IndexSubset 4 2 → R} : x = y ↔ x c01 = y c01 ∧ x c02 = y c02 ∧ x c03 = y c03 ∧
    x c12 = y c12 ∧ x c13 = y c13 ∧ x c23 = y c23 := by
  refine ⟨fun e => by simp [e], fun e => funext fun S => ?_⟩
  rcases col_cases S with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e]

private theorem wedgeBil_pair (u w : Fin 4 → R) {i j : Fin 4} (h : i < j) (S : IndexSubset 4 2) (hS : S.1 = {i, j}) :
    wedgeBil R 4 u w S = u i * w j - w i * u j := by
  have emb_eq := Finset.orderEmbOfFin_unique (s := S.1) S.card (f := ![i, j]) (by simp [hS, Fin.forall_fin_two])
    (by simpa [Fin.strictMono_iff_lt_succ] using h)
  rw [wedgeBil_apply, wedge_pair_apply, show S.increasingList 0 = i from (congrFun emb_eq 0).symm,
    show S.increasingList 1 = j from (congrFun emb_eq 1).symm]

private theorem wedgeBil_col (u w : Fin 4 → R) : wedgeBil R 4 u w c01 = u 0 * w 1 - w 0 * u 1 ∧
    wedgeBil R 4 u w c02 = u 0 * w 2 - w 0 * u 2 ∧ wedgeBil R 4 u w c03 = u 0 * w 3 - w 0 * u 3 ∧
    wedgeBil R 4 u w c12 = u 1 * w 2 - w 1 * u 2 ∧ wedgeBil R 4 u w c13 = u 1 * w 3 - w 1 * u 3 ∧
    wedgeBil R 4 u w c23 = u 2 * w 3 - w 2 * u 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact wedgeBil_pair u w (by decide) _ rfl

/-- The exterior product in coordinates. -/
private theorem wedgeMul_head (x y : IndexSubset 4 2 → R) : wedgeMul 4 x y (head le_rfl) =
    x c01 * y c23 - x c02 * y c13 + x c03 * y c12 + x c12 * y c03 - x c13 * y c02 + x c23 * y c01 := by
  have signs (S T : IndexSubset 4 2) : shuffle S.1 T.1 (head (le_refl 4)).1 =
      if (S, T) ∈ [(c01, c23), (c03, c12), (c12, c03), (c23, c01)] then 1
      else if (S, T) ∈ [(c02, c13), (c13, c02)] then -1 else 0 := by
    rw [show (head (le_refl 4)).1 = Finset.univ from Finset.eq_univ_of_forall fun a => mem_head.2 a.2]
    rcases col_cases S with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases col_cases T with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp +decide only [wedgeMul, mulVec, dotProduct, Fintype.sum_prod_type, wedgeMat, map_apply, of_apply,
    signs, tensorOfTwo_apply, univ_col, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, ite_true, ite_false]
  push_cast
  ring

private theorem det_four (a b c d : Fin 4 → R) :
    (of ![a, b, c, d])ᵀ.det = wedgeMul 4 (wedgeBil R 4 a b) (wedgeBil R 4 c d) (head le_rfl) := by
  simp [wedgeMul_head, wedgeBil_col, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- PAPER. Remark 25.18, fourth item: `wedgeMul` is the exterior product, `(a ∧ b) ∧ (c ∧ d) = a ∧ b ∧ c ∧ d`. -/
theorem wedgeMul_wedge (a b c d : Fin 4 → R) : wedgeMul 4 (wedge ![a, b]) (wedge ![c, d]) = wedge ![a, b, c, d] := by
  ext W
  rw [Subsingleton.elim W (head le_rfl), wedge_apply, increasingList_head, ← det_transpose]
  exact (det_four a b c d).symm

variable {F : Type} [Field F] {S : Submodule F (IndexSubset 4 2 → F)}

/-- `TotIsotropic` for subspaces over a field. -/
private def Isotropic (S : Submodule F (IndexSubset 4 2 → F)) : Prop := ∀ x ∈ S, ∀ y ∈ S, wedgeMul 4 x y = 0

/-- `S` lies in `a ∧ F⁴` or is `∧² H` with `dim H = 3`. -/
@[expose] def Classified (S : Submodule F (IndexSubset 4 2 → F)) : Prop :=
  (∃ a ≠ 0, S ≤ LinearMap.range (wedgeBil F 4 a)) ∨
  ∃ H : Submodule F (Fin 4 → F), finrank F H = 3 ∧ S = Submodule.map₂ (wedgeBil F 4) H H

/-- `e_i ∧ e_j`. -/
private abbrev basisWedge (i j : Fin 4) : IndexSubset 4 2 → F := wedgeBil F 4 (Pi.single i 1) (Pi.single j 1)

private theorem Isotropic.eq (h : Isotropic S) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    x c01 * y c23 - x c02 * y c13 + x c03 * y c12 + x c12 * y c03 - x c13 * y c02 + x c23 * y c01 = 0 :=
  (wedgeMul_head x y).symm.trans (congrFun (h x hx y hy) _)

/-- Change of the basis of `F⁴`. -/
private theorem Isotropic.change (h : Isotropic S) (a b c d : Fin 4 → F)
    (hd : wedgeMul 4 (wedgeBil F 4 a b) (wedgeBil F 4 c d) (head le_rfl) ≠ 0)
    (H : ∀ S' : Submodule F (IndexSubset 4 2 → F), Isotropic S' → (wedgeBil F 4 a b ∈ S → basisWedge 0 1 ∈ S') →
      (wedgeBil F 4 a c ∈ S → basisWedge 0 2 ∈ S') → Classified S') : Classified S := by
  rw [← det_four] at hd
  set g := (of ![a, b, c, d])ᵀ with hg
  have hu : IsUnit g := (isUnit_iff_isUnit_det g).2 hd.isUnit
  have hi : Function.Injective g.mulVec := mulVec_injective_of_isUnit hu
  have hs (x) : ∃ y, compound 2 g *ᵥ y = x :=
    ⟨compound 2 g⁻¹ *ᵥ x, by rw [mulVec_mulVec, ← compound_mul, mul_nonsing_inv _ hd.isUnit, compound_one, one_mulVec]⟩
  have hS : (S.comap (compound 2 g).mulVecLin).map (compound 2 g).mulVecLin = S :=
    Submodule.map_comap_eq_of_surjective (f := (compound 2 g).mulVecLin) hs S
  rcases H (S.comap (compound 2 g).mulVecLin) (fun x hx y hy => injective_compound_mulVec hi 4 <| by
      rw [compound_mulVec_wedgeMul, mulVec_zero]; exact h _ hx _ hy)
    (fun hx => by simpa [compound_mulVec_wedgeBil, hg] using! hx)
    (fun hx => by simpa [compound_mulVec_wedgeBil, hg] using! hx) with ⟨u, hu, hl⟩ | ⟨T, hT, hl⟩
  · refine .inl ⟨g *ᵥ u, fun e => hu (hi (e.trans (mulVec_zero _).symm)), hS ▸ ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, rfl⟩ := hl hx
    exact ⟨_, (compound_mulVec_wedgeBil ..).symm⟩
  · refine .inr ⟨T.map g.mulVecLin, (T.equivMapOfInjective _ hi).finrank_eq.symm.trans hT, ?_⟩
    rw [← hS, hl, Submodule.map_map₂, Submodule.map₂_map_map]
    congr 1
    exact LinearMap.ext₂ fun u w => compound_mulVec_wedgeBil ..

variable [CharZero F]

/-- The case `e_0 ∧ e_1, e_0 ∧ e_2 ∈ S`. -/
private theorem Isotropic.classified_of_two (h : Isotropic S) (mem₀₁ : basisWedge 0 1 ∈ S)
    (mem₀₂ : basisWedge 0 2 ∈ S) : Classified S := by
  have zero₂₃ (y) (hy : y ∈ S) : y c23 = 0 := by simpa [wedgeBil_col] using h.eq mem₀₁ hy
  have zero₁₃ (y) (hy : y ∈ S) : y c13 = 0 := by simpa [wedgeBil_col] using h.eq mem₀₂ hy
  by_cases hc : ∀ y ∈ S, y c12 = 0
  · exact .inl ⟨Pi.single 0 1, by simp, fun y hy => ⟨![0, y c01, y c02, y c03], by
      simp [ext_col, wedgeBil_col, zero₂₃ y hy, zero₁₃ y hy, hc y hy]⟩⟩
  push Not at hc
  obtain ⟨y, hy, hc⟩ := hc
  have y_zero : y c03 = 0 := by have := h.eq hy hy; grind
  have zero₀₃ (z) (hz : z ∈ S) : z c03 = 0 := by have := h.eq hy hz; grind
  have mem₁₂ : basisWedge 1 2 ∈ S := by
    convert S.smul_mem (y c12)⁻¹ (S.sub_mem (S.sub_mem hy (S.smul_mem (y c01) mem₀₁)) (S.smul_mem (y c02) mem₀₂))
    simp [ext_col, wedgeBil_col, zero₂₃ y hy, zero₁₃ y hy, y_zero, hc]
  refine .inr ⟨LinearMap.ker (LinearMap.proj 3), ?_, le_antisymm (fun z hz => ?_) (Submodule.map₂_le.2 ?_)⟩
  · have := (LinearMap.proj 3 : (Fin 4 → F) →ₗ[F] F).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (Function.surjective_eval 3)] at this
    simp at this
    omega
  · rw [show z = wedgeBil F 4 (Pi.single 0 1) ![0, z c01, z c02, 0] + wedgeBil F 4 (Pi.single 1 1) ![0, 0, z c12, 0] by
      simp [ext_col, wedgeBil_col, zero₂₃ z hz, zero₁₃ z hz, zero₀₃ z hz]]
    apply Submodule.add_mem <;> apply Submodule.apply_mem_map₂ <;> simp
  · intro u hu w hw
    convert S.add_mem (S.add_mem (S.smul_mem (u 0 * w 1 - w 0 * u 1) mem₀₁) (S.smul_mem (u 0 * w 2 - w 0 * u 2) mem₀₂))
      (S.smul_mem (u 1 * w 2 - w 1 * u 2) mem₁₂)
    simp [ext_col, wedgeBil_col, show u 3 = 0 from hu, show w 3 = 0 from hw]

/-- The case `e_0 ∧ e_1 ∈ S`. -/
private theorem Isotropic.classified_of_one (h : Isotropic S) (mem₀₁ : basisWedge 0 1 ∈ S) : Classified S := by
  have zero₂₃ (y) (hy : y ∈ S) : y c23 = 0 := by simpa [wedgeBil_col] using h.eq mem₀₁ hy
  by_cases hc : ∀ y ∈ S, y c02 = 0 ∧ y c03 = 0 ∧ y c12 = 0 ∧ y c13 = 0
  · exact .inl ⟨Pi.single 0 1, by simp, fun y hy => ⟨![0, y c01, 0, 0], by
      simp [ext_col, wedgeBil_col, zero₂₃ y hy, hc y hy]⟩⟩
  simp only [not_forall, not_and_or] at hc
  obtain ⟨y, hy, hc⟩ := hc
  have pluecker : y c02 * y c13 = y c03 * y c12 := by have := h.eq hy hy; grind
  have change_basis (p q r s : Fin 4 → F) (t t' : F)
      (hd : wedgeMul 4 (wedgeBil F 4 p q) (wedgeBil F 4 r s) (head le_rfl) ≠ 0)
      (eq_first : wedgeBil F 4 p q = t • basisWedge 0 1)
      (eq_second : wedgeBil F 4 p r = t' • (y - y c01 • basisWedge 0 1)) : Classified S :=
    h.change p q r s hd fun S' h' first second => h'.classified_of_two (first (eq_first ▸ S.smul_mem _ mem₀₁))
      (second (eq_second ▸ S.smul_mem _ (S.sub_mem hy (S.smul_mem _ mem₀₁))))
  rcases hc with hc | hc | hc | hc
  · apply change_basis ![y c02, y c12, 0, 0] ![0, 1, 0, 0] ![0, 0, y c02, y c03] ![0, 0, 0, 1] (y c02) (y c02) <;>
      simp [ext_col, wedgeMul_head, wedgeBil_col, zero₂₃ y hy, hc, mul_comm, pluecker]
  · apply change_basis ![y c03, y c13, 0, 0] ![0, 1, 0, 0] ![0, 0, y c02, y c03] ![0, 0, 1, 0] (y c03) (y c03) <;>
      simp [ext_col, wedgeMul_head, wedgeBil_col, zero₂₃ y hy, hc, mul_comm, pluecker]
  · apply change_basis ![y c02, y c12, 0, 0] ![1, 0, 0, 0] ![0, 0, y c12, y c13] ![0, 0, 0, 1] (-y c12) (y c12) <;>
      simp [ext_col, wedgeMul_head, wedgeBil_col, zero₂₃ y hy, hc, mul_comm, pluecker]
  · apply change_basis ![y c03, y c13, 0, 0] ![1, 0, 0, 0] ![0, 0, y c12, y c13] ![0, 0, 1, 0] (-y c13) (y c13) <;>
      simp [ext_col, wedgeMul_head, wedgeBil_col, zero₂₃ y hy, hc, mul_comm, pluecker]

/-- A nonzero totally isotropic subspace of `∧² F⁴` lies in `a ∧ F⁴` for a vector `a ≠ 0`, or it is `∧² H` for a
subspace `H` of dimension three. -/
theorem isotropic_subspace {S : Submodule F (IndexSubset 4 2 → F)} (h0 : S ≠ ⊥)
    (h : ∀ x ∈ S, ∀ y ∈ S, wedgeMul 4 x y = 0) :
    Classified S := by
  obtain ⟨x, hx, hc⟩ := (Submodule.ne_bot_iff S).1 h0
  have pluecker : x c01 * x c23 - x c02 * x c13 + x c03 * x c12 = 0 := by have := Isotropic.eq h hx hx; grind
  have change_basis (p q r s : Fin 4 → F) (t : F)
      (hd : wedgeMul 4 (wedgeBil F 4 p q) (wedgeBil F 4 r s) (head le_rfl) ≠ 0)
      (eq_first : wedgeBil F 4 p q = t • x) : Classified S :=
    Isotropic.change h p q r s hd fun S' h' first _ => h'.classified_of_one (first (eq_first ▸ S.smul_mem _ hx))
  let r : Fin 4 → Fin 4 → F :=
    ![![0, x c01, x c02, x c03], ![-x c01, 0, x c12, x c13], ![-x c02, -x c12, 0, x c23], ![-x c03, -x c13, -x c23, 0]]
  simp only [Ne, ext_col, not_and_or, Pi.zero_apply] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · apply change_basis (r 0) (r 1) (Pi.single 2 1) (Pi.single 3 1) (x c01) <;>
      simp [r, ext_col, wedgeMul_head, wedgeBil_col, hc]
    grind
  · apply change_basis (r 0) (r 2) (Pi.single 1 1) (Pi.single 3 1) (x c02) <;>
      simp [r, ext_col, wedgeMul_head, wedgeBil_col, hc]
    grind
  · apply change_basis (r 0) (r 3) (Pi.single 1 1) (Pi.single 2 1) (x c03) <;>
      simp [r, ext_col, wedgeMul_head, wedgeBil_col, hc]
    grind
  · apply change_basis (r 1) (r 2) (Pi.single 0 1) (Pi.single 3 1) (x c12) <;>
      simp [r, ext_col, wedgeMul_head, wedgeBil_col, hc]
    grind
  · apply change_basis (r 1) (r 3) (Pi.single 0 1) (Pi.single 2 1) (x c13) <;>
      simp [r, ext_col, wedgeMul_head, wedgeBil_col, hc]
    grind
  · apply change_basis (r 2) (r 3) (Pi.single 0 1) (Pi.single 1 1) (x c23) <;>
      simp [r, ext_col, wedgeMul_head, wedgeBil_col, hc]
    grind

end QL
