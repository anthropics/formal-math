/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Tensor.Two
public import QL.P01.Eight.Isometry.Discr
public import QLStatement.P01.PartFive

/-! # The lattice `J(L, N)` (Section 39.1)

`V^8` is `Oct × ι → ℚ`, where `Oct` has the eight members of `Fin 4 ⊕ Fin 4`; the form `b_8` has the Gram matrix
`eight S`. -/

public section

namespace QL.Eight

open LinearMap.BilinForm (mem_perp)
open Matrix QL.Pair
open scoped Kronecker

variable {ι ι' κ : Type}

variable {S X : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)} {Q : Matrix (Fin 4) (Fin 4) ℤ}
  {q : Submodule ℤ (Matrix ι ι ℚ)}

theorem mem_power {y : κ × ι → ℚ} : y ∈ power κ N ↔ ∀ a, comp y a ∈ N := Iff.rfl

@[simp] theorem corner_eight (X : Matrix ι' ι ℚ) : corner (eight X) = X := by ext; simp [corner, eight]

theorem eight_injective : Function.Injective (eight : Matrix ι' ι ℚ → _) := Function.LeftInverse.injective corner_eight

@[simp] theorem eight_one [DecidableEq ι] : eight (1 : Matrix ι ι ℚ) = 1 := one_kronecker_one

theorem eight_transpose (X : Matrix ι' ι ℚ) : eight Xᵀ = (eight X)ᵀ := by
  rw [eight, eight, ← kroneckerMap_transpose, transpose_one]

/-- An entry of `X^(8)` is an entry of `X`, or `1`, or `0`. -/
theorem entry_eight (X : Matrix ι ι ℚ) (j k) : eight X j k = X j.2 k.2 ∨ eight X j k = 1 ∨ eight X j k = 0 := by
  by_cases same : j.1 = k.1 <;> simp [eight, one_apply, same]

theorem entry_unit [DecidableEq ι] (a b : Oct) (j k) : unit ι a b j k = 1 ∨ unit ι a b j k = 0 := by
  simp only [unit, kroneckerMap_apply, single_apply, one_apply]
  split_ifs <;> simp

theorem mem_unitLists [Fintype ι] [DecidableEq ι] {A} : A ∈ endStr (unitLists ι) ↔ ∃ a b, {unit ι a b} = A := by
  have (a : Oct) : a ∈ octs := by cases a <;> simp [octs]
  simp [endStr, unitLists, this, -Sum.exists]

theorem eight_sub_one [DecidableEq ι] (X : Matrix ι ι ℚ) : eight (X - 1) = eight X - 1 :=
  (map_sub (eightHom ι) X 1).trans (congrArg (_ - ·) eight_one)

variable [Fintype ι]

theorem mem_natural [DecidableEq ι] {Z} : Z ∈ natural S q ↔ ∃ X ∈ both S q, eight X = Z := Iff.rfl

theorem eight_mul {ι'' : Type} (X : Matrix ι'' ι ℚ) (Y : Matrix ι ι' ℚ) : eight (X * Y) = eight X * eight Y := by
  rw [eight, eight, eight, ← mul_kronecker_mul, Matrix.one_mul]

private theorem comp_kron {κ' : Type} [Fintype κ] (A : Matrix κ' κ ℚ) (X : Matrix ι' ι ℚ) (y : κ × ι → ℚ) (a : κ') :
    comp ((A ⊗ₖ X) *ᵥ y) a = ∑ b, A a b • X *ᵥ comp y b := by
  ext i
  simp [comp, mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

section
variable [Fintype κ] [DecidableEq κ]

theorem bilin_one_kron (y y' : κ × ι → ℚ) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ S).bilin y y' = ∑ a, S.bilin (comp y a) (comp y' a) := by
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ => ?_)
  exact congrArg (comp y a ⬝ᵥ ·) (one_kronecker_mulVec S y' a)

theorem posDef_one_kron (hS : S.PosDef) : ((1 : Matrix κ κ ℚ) ⊗ₖ S).PosDef := by
  obtain ⟨hs, hp⟩ := posDef_iff_quad.1 hS
  refine posDef_iff_quad.2 ⟨(kroneckerMap_transpose ..).symm.trans (by rw [transpose_one, hs.eq]), fun x hx => ?_⟩
  obtain ⟨⟨a, i⟩, h⟩ := Function.ne_iff.1 hx
  rw [← bilin_self, bilin_one_kron]
  exact Finset.sum_pos' (fun b _ => Matrix.PosSemidef.quad_nonneg hS.posSemidef _)
    ⟨a, Finset.mem_univ _, hp _ (Function.ne_iff.2 ⟨i, h⟩)⟩

end

theorem comp_eight_mulVec (X : Matrix ι' ι ℚ) (y : Oct × ι → ℚ) (a : Oct) : comp (eight X *ᵥ y) a = X *ᵥ comp y a :=
  one_kronecker_mulVec X y a

/-- `b_8(y, y') = ∑ b(y_a, y'_a)` -/
theorem bilin_eight (y y' : Oct × ι → ℚ) : (eight S).bilin y y' = ∑ a, S.bilin (comp y a) (comp y' a) :=
  bilin_one_kron y y'

theorem comp_graph_inl [DecidableEq ι] (x : Fin 4 × ι → ℚ) (j : Fin 4) : comp (graph ι Q *ᵥ x) (.inl j) = comp x j := by
  simp [graph, comp_kron, one_apply]

/-- `x Q` has the components `∑_i x_i Q_ij`. -/
theorem comp_graph_inr [DecidableEq ι] (x : Fin 4 × ι → ℚ) (j : Fin 4) :
    comp (graph ι Q *ᵥ x) (.inr j) = ∑ i, Q i j • comp x i := by
  simp [graph, comp_kron, ← Int.cast_smul_eq_zsmul ℚ]

theorem posDef_eight (hS : S.PosDef) : (eight S).PosDef := posDef_one_kron hS

theorem eight_inv [DecidableEq ι] (hS : S.PosDef) : (eight S)⁻¹ = eight S⁻¹ :=
  inv_eq_left_inv (by rw [← eight_mul, nonsing_inv_mul _ hS.isUnit_det, eight_one])

theorem adj_eight [DecidableEq ι] (hS : S.PosDef) (X : Matrix ι ι ℚ) : adj (eight S) (eight X) = eight (adj S X) := by
  rw [adj, adj, eight_inv hS, eight_mul, eight_mul, eight_transpose]

/-- PAPER. Section 39.1, after Definition 39.1: the endomorphisms of `V^8` that commute with all `1 ⊗ E_ab` are the maps
`X^(8)`. -/
theorem commute_unit_iff [DecidableEq ι] {Z : Matrix (Oct × ι) (Oct × ι) ℚ} :
    (∀ a b, Z * unit ι a b = unit ι a b * Z) ↔ ∃ X, eight X = Z := by
  constructor
  · refine fun h => ⟨corner Z, ?_⟩
    ext ⟨c, i⟩ ⟨a, j⟩
    have := congrFun₂ (h a (.inl 0)) (c, i) (.inl 0, j)
    simp only [unit, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, single_apply, one_apply] at this
    simpa [eight, corner, one_apply, ite_and, eq_comm] using this.symm
  · rintro ⟨X, rfl⟩ a b
    simp [eight, unit, ← mul_kronecker_mul]

/-- PAPER. Section 39.1, before Definition 39.1: if `b` is multiplied by a positive number, the adjoints do not change,
… -/
theorem adj_smul [DecidableEq ι] (hS : S.PosDef) {a : ℚ} (ha : 0 < a) (X : Matrix ι ι ℚ) : adj (a • S) X = adj S X := by
  have := invertibleOfNonzero ha.ne'
  rw [adj, adj, inv_smul S a hS.isUnit_det]
  simp [smul_smul, ha.ne']

theorem perp_smul {a : ℚ} (ha : 0 < a) : (a • S).bilin.perp N = S.bilin.perp N := by
  ext
  simp [mem_perp, ha.ne']

/-- PAPER. Section 39.1, before Definition 39.1: … nor do the orthogonal summands. -/
theorem isSummand_smul {a : ℚ} (ha : 0 < a) : (a • S).bilin.IsSummand N L ↔ S.bilin.IsSummand N L := by
  rw [LinearMap.BilinForm.IsSummand, LinearMap.BilinForm.IsSummand, perp_smul ha]

variable [DecidableEq ι]

section Slot
variable [DecidableEq κ]

/-- The map from `l` to the vector whose only nonzero component is `y_a = l`. -/
abbrev slot (a : κ) : Matrix (κ × ι) ι ℚ := (1 : Matrix (κ × ι) (κ × ι) ℚ).submatrix id (a, ·)

theorem comp_slot (a b : κ) (l : ι → ℚ) : comp (slot a *ᵥ l) b = if b = a then l else 0 := by
  ext i
  by_cases same : b = a <;> simp [comp, mulVec, dotProduct, one_apply, same]

theorem slot_mem {l : ι → ℚ} (hl : l ∈ N) (a : κ) : slot a *ᵥ l ∈ power κ N :=
  fun b => comp_slot a b l ▸ ite_mem.2 ⟨fun _ => hl, fun _ => N.zero_mem⟩

private theorem sum_slot [Fintype κ] (y : κ × ι → ℚ) : ∑ a, slot a *ᵥ comp y a = y := by
  ext ⟨b, i⟩
  have entry a : (slot a *ᵥ comp y a) (b, i) = _ := congrFun (comp_slot a b (comp y a)) i
  simp [entry, ite_apply, comp]

theorem power_eq_iSup [Fintype κ] : power κ N = ⨆ a, act (slot a) N :=
  le_antisymm (fun y hy => sum_slot y ▸ sum_mem fun a _ => Submodule.mem_iSup_of_mem a (mulVec_mem_act (hy a)))
    (iSup_le fun a => act_le_iff.2 fun _ hx => slot_mem hx a)

theorem isLattice_power [Fintype κ] [N.IsLattice ℚ] : (power κ N).IsLattice ℚ := by
  refine ⟨power_eq_iSup (κ := κ) (N := N) ▸ Submodule.fg_iSup _ fun _ => Submodule.IsLattice.fg.map _,
    top_unique fun y _ => sum_slot y ▸ sum_mem fun a _ => ?_⟩
  have le : Submodule.span ℚ (N : Set (ι → ℚ)) ≤ .comap (slot a).mulVecLin (.span ℚ (power κ N)) :=
    Submodule.span_le.2 fun _ hx => Submodule.subset_span (slot_mem hx a)
  exact le (Submodule.IsLattice.span_eq_top (A := ℚ) (M := N) ▸ trivial)

end Slot

omit [DecidableEq ι] in
private theorem mem_sharp_one {y : ι → ℚ} : y ∈ sharp S N ↔ ∀ x ∈ N, S.bilin y x ∈ (1 : Submodule ℤ ℚ) := by
  simp [mem_sharp, eq_comm]

private theorem forall_power [Fintype κ] [DecidableEq κ] {z : κ → ι → ℚ} :
    (∀ x ∈ power κ N, ∑ a, S.bilin (z a) (comp x a) ∈ (1 : Submodule ℤ ℚ)) ↔ ∀ a, z a ∈ sharp S N := by
  refine ⟨fun h a => mem_sharp_one.2 fun x hx => ?_,
    fun h x hx => sum_mem fun a _ => mem_sharp_one.1 (h a) _ (hx a)⟩
  have := h _ (slot_mem hx a)
  rwa [Finset.sum_eq_single a (fun b _ hb => by simp [comp_slot, hb, bilin_apply]) (by simp), comp_slot,
    ite_eq_left rfl] at this

private theorem bilin_graph (y : Oct × ι → ℚ) (x : Fin 4 × ι → ℚ) : (eight S).bilin y (graph ι Q *ᵥ x) =
    ∑ i, S.bilin (comp y (.inl i) + ∑ j, Q i j • comp y (.inr j)) (comp x i) := by
  rw [bilin_eight, Fintype.sum_sum_type]
  simp only [comp_graph_inl, comp_graph_inr, bilin_apply, add_dotProduct, Finset.sum_add_distrib, sum_dotProduct,
    mulVec_sum,
    dotProduct_sum, smul_dotProduct, mulVec_smul, dotProduct_smul]
  rw [Finset.sum_comm]

theorem act_graph_le : act (graph ι Q) (power (Fin 4) N) ≤ power Oct N := act_le_iff.2 fun x hx => by
  rintro (a | a)
  · exact comp_graph_inl (Q := Q) x a ▸ hx a
  · exact comp_graph_inr (Q := Q) x a ▸ sum_mem fun b _ => N.smul_mem _ (hx b)

theorem mul_adj (hS : S.PosDef) (X : Matrix ι ι ℚ) : S * adj S X = Xᵀ * S := by
  rw [adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hS.isUnit_det, Matrix.one_mul]

/-- The adjoint of an isometry is its inverse. -/
theorem adj_mul_self (hS : S.PosDef) {Y : Matrix ι ι ℚ} (form : Yᵀ * S * Y = S) : adj S Y * Y = 1 := by
  rw [adj, mul_assoc, mul_assoc, ← mul_assoc _ S, form, nonsing_inv_mul _ hS.isUnit_det]

private theorem bilin_adj (hS : S.PosDef) (X : Matrix ι ι ℚ) (y z : ι → ℚ) :
    S.bilin (X *ᵥ y) z = S.bilin y (adj S X *ᵥ z) := by
  rw [bilin_apply, bilin_apply, mulVec_mulVec, mul_adj hS, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose]

omit [DecidableEq ι] in
/-- Proof of 39.2 (b), last step: `X J^♯ ⊆ J` is equivalent to `b(X J^♯, J^♯) ⊆ ℤ`. -/
private theorem mem_nn_sharp_iff (hS : S.PosDef) [L.IsLattice ℚ] : X ∈ nn (sharp S L) L ↔
    ∀ y ∈ sharp S L, ∀ z ∈ sharp S L, S.bilin (X *ᵥ y) z ∈ (1 : Submodule ℤ ℚ) :=
  forall₂_congr fun y _ => by rw [← mem_sharp_one, sharp_sharp hS]

/-- Proof of 39.2 (b), last step: the condition `b(X J^♯, J^♯) ⊆ ℤ` is symmetric in `X` and `X^†`. -/
private theorem adj_mem_nn (hS : S.PosDef) [L.IsLattice ℚ] (hX : X ∈ nn (sharp S L) L) :
    adj S X ∈ nn (sharp S L) L := (mem_nn_sharp_iff hS).2 fun y hy z hz => by
  rw [hS.isSymm.bilin_comm, ← bilin_adj hS]
  exact (mem_nn_sharp_iff hS).1 hX z hz y hy

/-- Proof of 39.2 (a): `b_8((x, x Q), (x', x' Q)) = ∑ (1 + Q Qᵀ)_ij b(x_i, x'_j)`. -/
private theorem bilin_graph_graph (x x' : Fin 4 × ι → ℚ) : (eight S).bilin (graph ι Q *ᵥ x) (graph ι Q *ᵥ x') =
    ∑ i, ∑ j, (Q * Qᵀ + 1) i j • S.bilin (comp x i) (comp x' j) := by
  rw [bilin_eight, Fintype.sum_sum_type, add_comm]
  simp only [comp_graph_inl, comp_graph_inr, bilin_apply, Finset.sum_add_distrib, sum_dotProduct, mulVec_sum,
    dotProduct_sum, smul_dotProduct, mulVec_smul, dotProduct_smul, Matrix.add_apply, add_smul, mul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul, transpose_apply]
  congr 1
  · rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    simp only [mul_comm]
  · simp [one_apply]

/-- Proof of 39.2: modulo `n` the matrix `-Qᵀ` is the inverse of `Q`; so `Qᵀ Q ≡ -1` as well. -/
private theorem IsRoot.transpose {n : ℕ} (h : IsRoot n Q) : IsRoot n Qᵀ := fun i j => by
  have e (M : Matrix (Fin 4) (Fin 4) ℤ) : IsRoot n M ↔
      (M.map (↑) : Matrix _ _ (ZMod n)) * (-(M.map (↑))ᵀ) = 1 := by
    rw [Matrix.mul_neg, neg_eq_iff_add_eq_zero, ← ext_iff]
    simp [IsRoot, ← ZMod.intCast_zmod_eq_zero_iff_dvd, mul_apply, one_apply]
  have := mul_eq_one_comm.1 ((e Q).1 h)
  exact (e Qᵀ).2 (by rw [← this, Matrix.mul_neg, Matrix.neg_mul]; rfl) i j

section
omit [DecidableEq ι]

omit [Fintype ι] in
/-- Proof of 39.2: `x (1 + Q Qᵀ) ∈ N^4` if `n x ∈ N^4`. -/
private theorem IsRoot.mem {n : ℕ} (h : IsRoot n Q) {x : Fin 4 → ι → ℚ} (hx : ∀ k, n • x k ∈ N) (i : Fin 4) :
    x i + ∑ j, Q i j • ∑ k, Q k j • x k ∈ N := by
  have : x i + ∑ j, Q i j • ∑ k, Q k j • x k = ∑ k, (Q * Qᵀ + 1) i k • x k := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, mul_apply, Finset.sum_smul, Finset.smul_sum,
      smul_smul, transpose_apply]
    rw [Finset.sum_comm, add_comm]
    simp [one_apply]
  refine this ▸ sum_mem fun k _ => ?_
  obtain ⟨c, hc⟩ := h i k
  rw [hc, mul_comm, mul_smul, natCast_zsmul]
  exact N.smul_mem c (hx k)

/-- PAPER. Section 39.1, before Definition 39.1: if `b(L, N) ⊆ ℤ`, that is, `N ⊆ L ⊆ N^♯`, then `N ⊆ L^♯ ⊆ N^♯`. -/
theorem le_sharp_of_integral (pair : IsPair S N L) (integral : L ≤ sharp S N) :
    N ≤ sharp S L ∧ sharp S L ≤ sharp S N := by
  refine ⟨fun y hy => mem_sharp.2 fun x hx => ?_, fun y hy => mem_sharp.2 fun x hx => mem_sharp.1 hy x (pair.le hx)⟩
  rw [pair.posDef.isSymm.bilin_comm]
  exact mem_sharp.1 (integral hx) y hy

/-- PAPER. Section 39.1, before Definition 39.1: in particular, `N` is integral. -/
theorem integral_of_le_sharp (pair : IsPair S N L) (integral : L ≤ sharp S N) : N ≤ sharp S N :=
  pair.le.trans integral

end

namespace IsHull

variable (h : IsHull S N L Q)
include h

section
omit [DecidableEq ι]

private theorem le_sharp : N ≤ sharp S L ∧ sharp S L ≤ sharp S N := le_sharp_of_integral h.pair h.integral

/-- Proof of 39.2: the group `N^♯ / N` has order `det N`, so that `(det N) N^♯ ⊆ N`. -/
private theorem discr_smul_mem {x : ι → ℚ} (hx : x ∈ sharp S N) : discr S N • x ∈ N :=
  have := h.pair.latN
  relIndex_eq_discr h.pair.posDef (integral_of_le_sharp h.pair h.integral) ▸
    N.toAddSubgroup.nsmul_relIndex_mem (K := (sharp S N).toAddSubgroup) hx

/-- Proof of 39.2 (a): `(det N) b(N^♯, N^♯) ⊆ ℤ`. -/
private theorem discr_smul_bilin {x x' : ι → ℚ} (hx : x ∈ sharp S N) (hx' : x' ∈ sharp S N) :
    (discr S N : ℤ) • S.bilin x x' ∈ (1 : Submodule ℤ ℚ) := by
  have integral := mem_sharp_one.1 hx _ (h.discr_smul_mem hx')
  rwa [map_nsmul, ← natCast_zsmul] at integral

end

theorem isLattice : (hull S L N Q).IsLattice ℚ := by
  have := h.pair.latN
  have := h.pair.latL
  have := isLattice_sharp (L := L) h.pair.posDef
  have := isLattice_power (κ := Oct) (N := N)
  exact .of_le_of_isLattice_of_fg ℚ le_sup_left
    (Submodule.IsLattice.fg.sup ((isLattice_power (N := sharp S L)).fg.map _))

/-- Proof of 39.2 (a), first sentence: `b(N, L^♯) ⊆ ℤ`, and `b_8((x, x Q), (x', x' Q))` lies in
`(det N) b(N^♯, N^♯) ⊆ ℤ`. -/
private theorem integral_hull : hull S L N Q ≤ sharp (eight S) (hull S L N Q) := by
  have hs₈ := (posDef_eight h.pair.posDef).isSymm
  have mixed {n y} (hn : n ∈ power Oct N) (hy : y ∈ power Oct (sharp S L)) :
      (eight S).bilin y n ∈ (1 : Submodule ℤ ℚ) :=
    bilin_eight (S := S) y n ▸ sum_mem fun a _ => mem_sharp_one.1 (hy a) _ (h.pair.le (hn a))
  have graph_mem {x} (hx : x ∈ power (Fin 4) (sharp S L)) : graph ι Q *ᵥ x ∈ power Oct (sharp S L) :=
    act_graph_le (mulVec_mem_act hx)
  have graphs {x x'} (hx : x ∈ power (Fin 4) (sharp S L)) (hx' : x' ∈ power (Fin 4) (sharp S L)) :
      (eight S).bilin (graph ι Q *ᵥ x) (graph ι Q *ᵥ x') ∈ (1 : Submodule ℤ ℚ) := by
    refine bilin_graph_graph (S := S) x x' ▸ sum_mem fun i _ => sum_mem fun j _ => ?_
    obtain ⟨c, hc⟩ := h.root i j
    rw [hc, mul_comm, mul_smul]
    exact Submodule.smul_mem _ c (h.discr_smul_bilin (h.le_sharp.2 (hx i)) (h.le_sharp.2 (hx' j)))
  refine sup_le (fun n hn => mem_sharp_one.2 fun y hy => ?_)
    (act_le_iff.2 fun x hx => mem_sharp_one.2 fun y hy => ?_) <;>
    obtain ⟨n', hn', _, ⟨x', hx', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy <;> rw [map_add]
  · exact add_mem (mixed hn' fun a => h.le_sharp.1 (hn a)) (hs₈.bilin_comm _ _ ▸ mixed hn (graph_mem hx'))
  · exact add_mem (mixed hn' (graph_mem hx)) (graphs hx hx')

omit h in
/-- PAPER. Lemma 39.2 (a): `b_8` is integral on `J`, and `J^♯` consists of the `(y, y')` with components in `N^♯` and
`y + y' Qᵀ ∈ L^4`. -/
theorem unimodular (h : IsHull S N L Q) : hull S L N Q ≤ sharp (eight S) (hull S L N Q) ∧
    ∀ y, y ∈ sharp (eight S) (hull S L N Q) ↔
      y ∈ power Oct (sharp S N) ∧ ∀ i, comp y (.inl i) + ∑ j, Q i j • comp y (.inr j) ∈ L := by
  have := h.pair.latL
  have key (y) : y ∈ sharp (eight S) (hull S L N Q) ↔
      y ∈ power Oct (sharp S N) ∧ ∀ i, comp y (.inl i) + ∑ j, Q i j • comp y (.inr j) ∈ L := by
    rw [mem_power, ← forall_power, ← sharp_sharp (L := L) h.pair.posDef, ← forall_power, sharp_sharp h.pair.posDef,
      mem_sharp_one]
    simp only [← bilin_eight, ← bilin_graph]
    refine ⟨fun H => ⟨fun x hx => H x (Submodule.mem_sup_left hx),
      fun x hx => H _ (Submodule.mem_sup_right (mulVec_mem_act hx))⟩, fun H x hx => ?_⟩
    obtain ⟨n, hn, _, ⟨x, hx', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    exact map_add ((eight S).bilin y) _ _ ▸ add_mem (H.1 n hn) (H.2 x hx')
  exact ⟨h.integral_hull, key⟩

/-- `(l, 0, …, 0) ∈ J^♯` for `l ∈ L` -/
theorem slot_mem_sharp {l : ι → ℚ} (hl : l ∈ L) : slot (.inl 0) *ᵥ l ∈ sharp (eight S) (hull S L N Q) :=
  (h.unimodular.2 _).2 ⟨slot_mem (h.integral hl) _, fun i => by simp only [comp_slot]; split_ifs <;> simp_all⟩

/-- Proof of 39.2 (b): `X N^♯ ⊆ L^♯`, as `b(X N^♯, L) = b(N^♯, X^† L) ⊆ ℤ`. -/
private theorem mem_nn_sharp (hX : adj S X ∈ nn L N) : X ∈ nn (sharp S N) (sharp S L) := fun y hy =>
  mem_sharp.2 fun l hl => bilin_adj h.pair.posDef X y l ▸ mem_sharp.1 hy _ (hX l hl)

/-- Proof of 39.2 (b): for `(y, y') ∈ J^♯` and `a = y + y' Qᵀ ∈ L^4` we have
`a Q - y Q + y' = y' (1 + Qᵀ Q) ∈ N^4`; so `y' - y Q ∈ L^4`. -/
private theorem sub_mem_of_mem_sharp {y} (hy : y ∈ sharp (eight S) (hull S L N Q)) (j : Fin 4) :
    comp y (.inr j) - ∑ i, Q i j • comp y (.inl i) ∈ L := by
  obtain ⟨components, ha⟩ := (h.unimodular.2 y).1 hy
  have square := h.root.transpose.mem (fun k => h.discr_smul_mem (components (.inr k))) j
  have difference := sub_mem (h.pair.le square) (sum_mem fun i (_ : i ∈ Finset.univ) => L.smul_mem (Q i j) (ha i))
  simpa only [smul_add, Finset.sum_add_distrib, transpose_apply, add_sub_add_right_eq_sub] using difference

/-- Proof of 39.2 (b): with `x = (X y_i)_i ∈ (L^♯)^4` we have `X^(8) (y, y') = (x, x Q) + (0, z)`, where
`z = (X (y' - y Q)_i)_i ∈ N^4`. -/
private theorem eight_mem_nn (hX : X ∈ nn L N) (hX' : adj S X ∈ nn L N) :
    eight X ∈ nn (sharp (eight S) (hull S L N Q)) (hull S L N Q) := fun y hy => by
  let x : Fin 4 × ι → ℚ := fun p => (X *ᵥ comp y (.inl p.1)) p.2
  have hx i : comp x i = X *ᵥ comp y (.inl i) := rfl
  have x_mem : x ∈ power (Fin 4) (sharp S L) := fun i =>
    hx i ▸ h.mem_nn_sharp hX' _ (((h.unimodular.2 y).1 hy).1 (.inl i))
  have z_mem : eight X *ᵥ y - graph ι Q *ᵥ x ∈ power Oct N := fun a => by
    change comp (eight X *ᵥ y) a - comp (graph ι Q *ᵥ x) a ∈ N
    rw [comp_eight_mulVec]
    rcases a with i | j
    · simp [comp_graph_inl, hx]
    · simp only [comp_graph_inr, hx, ← mulVec_smul, ← mulVec_sum, ← mulVec_sub]
      exact hX _ (h.sub_mem_of_mem_sharp hy j)
  rw [← sub_add_cancel (eight X *ᵥ y) (graph ι Q *ᵥ x)]
  exact Submodule.add_mem_sup z_mem (mulVec_mem_act x_mem)

/-- Proof of 39.2 (b), converse: `(X l, 0, …, 0) = (n + x, n' + x Q)`; then `x Q ∈ N^4`, hence
`x = x (1 + Q Qᵀ) - (x Q) Qᵀ ∈ N^4`, and `X l ∈ N`. -/
private theorem mem_nn_of_eight (hX : eight X ∈ nn (sharp (eight S) (hull S L N Q)) (hull S L N Q)) :
    X ∈ nn L N := fun l hl => by
  obtain ⟨n, hn, _, ⟨x, hx, rfl⟩, sum⟩ := Submodule.mem_sup.1 (hX _ (h.slot_mem_sharp hl))
  replace sum a : comp n a + comp (graph ι Q *ᵥ x) a = X *ᵥ if a = .inl 0 then l else 0 :=
    (congrArg (comp · a) sum).trans ((comp_eight_mulVec X _ a).trans (by rw [comp_slot]))
  have xQ_mem j : ∑ k, Q k j • comp x k ∈ N := by
    have zero := sum (.inr j)
    rw [comp_graph_inr, ite_eq_right (by simp), mulVec_zero, add_eq_zero_iff_neg_eq] at zero
    exact zero ▸ neg_mem (hn _)
  have x_mem i : comp x i ∈ N := (add_mem_cancel_right (sum_mem fun j _ => N.smul_mem _ (xQ_mem j))).1
    (h.root.mem (fun k => h.discr_smul_mem (h.le_sharp.2 (hx k))) i)
  have first := sum (.inl 0)
  rw [comp_graph_inl, ite_eq_left rfl] at first
  exact first ▸ add_mem (hn _) (x_mem 0)

omit h in
/-- PAPER. Lemma 39.2 (b): `X^(8) J^♯ ⊆ J` if and only if `X L ⊆ N` and `X^† L ⊆ N`. -/
theorem endo (h : IsHull S N L Q) :
    eight X ∈ nn (sharp (eight S) (hull S L N Q)) (hull S L N Q) ↔ X ∈ nn L N ∧ adj S X ∈ nn L N :=
  have := h.isLattice
  have hS := h.pair.posDef
  ⟨fun hX => ⟨h.mem_nn_of_eight hX, h.mem_nn_of_eight (adj_eight hS X ▸ adj_mem_nn (posDef_eight hS) hX)⟩,
    fun hX => h.eight_mem_nn hX.1 hX.2⟩

/-- `J ⊆ J^♯` is a pair. -/
theorem isPair : IsPair (eight S) (hull S L N Q) (sharp (eight S) (hull S L N Q)) := by
  have hS := posDef_eight h.pair.posDef
  have := h.isLattice
  have := h.pair.pos
  exact ⟨hS, h.isLattice, isLattice_sharp hS, h.unimodular.1, inferInstance⟩

end IsHull

/-- PAPER. Lemma 39.2 (c): if `N = L`, then `J` is unimodular. -/
theorem IsHull.self (h : IsHull S L L Q) : sharp (eight S) (hull S L L Q) = hull S L L Q := by
  have adj_one : adj S 1 = 1 := by simp [adj, nonsing_inv_mul _ h.pair.posDef.isUnit_det]
  have one_mem : (1 : Matrix ι ι ℚ) ∈ nn L L := fun y hy => by simpa
  refine le_antisymm (fun y hy => ?_) h.unimodular.1
  simpa using h.endo.2 ⟨one_mem, adj_one.symm ▸ one_mem⟩ y hy

end QL.Eight
