/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.GN08.Block
public import QL.LinAlg.Integer.Flag
public import QL.Algo.Lattice.Rat.Sizes
public import QL.Data.ZModule.Span
public import QL.LinAlg.Span.Lists
import QL.LinAlg.Saturated.Integer
import QL.Data.ZModule.Vectors
import QL.Algo.Lattice.Rat.Space
import QL.Algo.Lattice.Rat.Projection
import QL.Lattice.Euclid.Flag.Basic

/-! # Distances from sublattices of `(ℤⁿ, Q)`, flags of a basis, size reduction against a family -/

public section

namespace QL.Slide

open Matrix Module Submodule RatLat Euclid
open P02 (rowsOf)

variable {n r : ℕ}

variable {Q : Matrix (Fin n) (Fin n) ℚ} {N N' : Submodule ℤ (Fin n → ℤ)} {x y : Fin n → ℤ} {l l' : List (Fin n → ℤ)}

theorem vecMul_rows_mem (z : Fin l.length → ℤ) : z ᵥ* rowsOf l ∈ listSpan ℤ l := by
  rw [listSpan_eq_span_get, vecMul_eq_sum]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

theorem sup_span_add (h : y ∈ N) : N ⊔ (ℤ ∙ (x + y)) = N ⊔ ℤ ∙ x := by
  have key {a b : Fin n → ℤ} (hab : a - b ∈ N) : N ⊔ (ℤ ∙ a) ≤ N ⊔ ℤ ∙ b :=
    sup_le le_sup_left ((span_singleton_le_iff_mem ..).2
      (mem_sup.2 ⟨_, hab, b, mem_span_singleton_self b, sub_add_cancel ..⟩))
  exact (key (by simpa using h)).antisymm (key (by simpa using N.neg_mem h))

/-! ## Distances and determinants -/

/-- `‖π(x)‖²` for the projection `π` orthogonally to `N`. -/
@[expose] noncomputable def distSq (Q : Matrix (Fin n) (Fin n) ℚ) (N : Submodule ℤ (Fin n → ℤ)) (x : Fin n → ℤ) : ℚ :=
  quad Q (projQ Q N x)

theorem projSq_projMat : projSq Q (projMat Q N) x = distSq Q N x := rfl

private theorem distSq_cast {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {e : (Fin n → ℚ) →ₗ[ℤ] F} {f : (Fin n → ℤ) →ₗ[ℤ] F} (h : Emb Q e f) (N x) :
    (distSq Q N x : ℝ) = ‖projAlong (N.map f) (f x)‖ ^ 2 := by
  rw [distSq, ← h.norm_sq, h.map_projQ (Submodule.FG.of_finite)]

theorem detSq_bot : detSq Q (⊥ : Submodule ℤ (Fin n → ℤ)) = 1 := det_eq_one_of_card_eq_zero (by simp)

variable (hQ : Q.PosDef)
include hQ

theorem distSq_nonneg (N x) : 0 ≤ distSq Q N x := Matrix.PosSemidef.quad_nonneg hQ.posSemidef _

@[gcongr] theorem distSq_anti (le : N ≤ N') : distSq Q N' x ≤ distSq Q N x := by
  obtain ⟨e, f, h⟩ := exists_emb (Fin n → ℤ) hQ
  rw [← Rat.cast_le (K := ℝ), distSq_cast h, distSq_cast h]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_projAlong_anti (span_mono (map_mono le)) _) 2

theorem distSq_le_quadZ (N x) : distSq Q N x ≤ quadZ Q x := by
  obtain ⟨e, f, h⟩ := exists_emb (Fin n → ℤ) hQ
  rw [← Rat.cast_le (K := ℝ), distSq_cast h, quadZ, ← h.norm_sq, h.eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_projAlong_le ..) 2

theorem projQ_of_mem (h : y ∈ N) : projQ Q N y = 0 := by
  obtain ⟨e, f, emb⟩ := exists_emb (Fin n → ℤ) hQ
  exact emb.rat.injective ((emb.map_projQ (Submodule.FG.of_finite) y).trans
    ((projAlong_of_mem (mem_map_of_mem h)).trans e.map_zero.symm))

theorem distSq_add (h : y ∈ N) : distSq Q N (x + y) = distSq Q N x := by
  rw [distSq, map_add, projQ_of_mem hQ h, add_zero, distSq]

theorem distSq_of_mem (h : y ∈ N) : distSq Q N y = 0 := by simp [distSq, projQ_of_mem hQ h, quad_apply]

/-- A vector outside the span of `N` multiplies the Gram determinant by its squared distance from the span. -/
theorem detSq_sup (h : distSq Q N x ≠ 0) :
    detSq Q (N ⊔ ℤ ∙ x) = detSq Q N * distSq Q N x ∧ finrank ℤ ↥(N ⊔ ℤ ∙ x) = finrank ℤ N + 1 := by
  obtain ⟨e, f, emb⟩ := exists_emb (Fin n → ℤ) hQ
  have ne : projAlong (N.map f) (f x) ≠ 0 := fun zero =>
    h (Rat.cast_eq_zero.1 ((distSq_cast emb N x).trans (by rw [zero]; simp)))
  have image : (N ⊔ ℤ ∙ x).map f = N.map f ⊔ ℤ ∙ f x := by rw [Submodule.map_sup, map_span, Set.image_singleton]
  have sat := isSaturated_sup_line (projAlong_eq_zero_iff.not.1 ne)
  have lattice := image ▸ emb.isLat (Submodule.FG.of_finite (N := N ⊔ ℤ ∙ x))
  constructor
  · rw [← Rat.cast_inj (α := ℝ), Rat.cast_mul, ← emb.covol_sq .of_finite, ← emb.covol_sq .of_finite, distSq_cast emb,
      image, sat.covol_eq_mul lattice, along_sup_line, covol_span_singleton ne, mul_pow]
  · rw [← emb.rk_map, ← emb.rk_map, image, ← sat.rk_along_add lattice, along_sup_line, latticeRank_span_singleton ne,
      add_comm]

/-- A vector in the span of `N` does not raise the rank. -/
theorem finrank_sup (h : distSq Q N x = 0) : finrank ℤ ↥(N ⊔ ℤ ∙ x) = finrank ℤ N := by
  obtain ⟨e, f, emb⟩ := exists_emb (Fin n → ℤ) hQ
  have mem : f x ∈ linearSpan (N.map f) :=
    projAlong_eq_zero_iff.1 (by simpa [h, projAlong] using (distSq_cast emb N x).symm)
  rw [← emb.rk_map, ← emb.rk_map, (emb.isLat (Submodule.FG.of_finite)).rk_eq_finrank_linearSpan,
    (emb.isLat (Submodule.FG.of_finite)).rk_eq_finrank_linearSpan, Submodule.map_sup, map_span, Set.image_singleton,
      linearSpan_sup,
    linearSpan_span_singleton,
    sup_eq_left.2 ((span_singleton_le_iff_mem ..).2 mem)]

theorem detSq_le_of_le (le : N ≤ N') (rank : finrank ℤ N = finrank ℤ N') : detSq Q N' ≤ detSq Q N := by
  obtain ⟨e, f, emb⟩ := exists_emb (Fin n → ℤ) hQ
  rw [← Rat.cast_le (K := ℝ), ← emb.covol_sq (Submodule.FG.of_finite), ← emb.covol_sq (Submodule.FG.of_finite)]
  exact pow_le_pow_left₀ (emb.isLat (Submodule.FG.of_finite)).covol_pos.le
    ((emb.isLat (Submodule.FG.of_finite)).covol_le_of_le (map_mono le) (by rw [emb.rk_map, emb.rk_map, rank])) 2

omit hQ in
theorem one_le_detSq {G : Matrix (Fin n) (Fin n) ℤ} (hG : (ratM G).PosDef)
    (N : Submodule ℤ (Fin n → ℤ)) : 1 ≤ detSq (ratM G) N := by
  simpa using inv_pow_le_detSq hG (Submodule.FG.of_finite) one_pos fun x _ y _ =>
    ⟨_, (one_mul _).trans (Matrix.bilin_map (Int.castRingHom ℚ) G x y)⟩

/-! ## Families, member by member -/

/-- Each member `x` of the list has the property `p N x` for the lattice `N` that its predecessors generate. -/
@[expose]
def Each (p : Submodule ℤ (Fin n → ℤ) → (Fin n → ℤ) → Prop) : Submodule ℤ (Fin n → ℤ) → List (Fin n → ℤ) → Prop
  | _, [] => True
  | N, x :: l => p N x ∧ Each p (N ⊔ ℤ ∙ x) l

section
omit hQ
variable {p : Submodule ℤ (Fin n → ℤ) → (Fin n → ℤ) → Prop}

theorem each_append : Each p N (l ++ l') ↔ Each p N l ∧ Each p (N ⊔ listSpan ℤ l) l' := by
  induction l generalizing N with
  | nil => simp [Each]
  | cons x l ih => simp [Each, ih, and_assoc, sup_assoc]

theorem Each.mono (mono : ∀ {N N' x}, N ≤ N' → p N x → p N' x) (le : N ≤ N') (h : Each p N l) : Each p N' l := by
  induction l generalizing N N' with
  | nil => trivial
  | cons x l ih => exact ⟨mono le h.1, ih (sup_le_sup_right le _) h.2⟩

theorem each_iff : Each p N l ↔ ∀ i (h : i < l.length), p (N ⊔ listSpan ℤ (l.take i)) l[i] := by
  induction l generalizing N with
  | nil => simp [Each]
  | cons x l ih =>
    simp only [Each, ih, List.length_cons, Nat.forall_lt_succ_left', sup_assoc]
    simp

theorem flagAt_rows (i : ℕ) : flag (rowsOf l).row i = listSpan ℤ (l.take i) :=
  (listSpan_take ..).symm.trans (congrArg (fun l' : List (Fin n → ℤ) => listSpan ℤ (l'.take i)) (List.ofFn_get l))

theorem shift_mulVec_inside {a m : ℕ} (h : m + a ≤ n) (z : Fin m → ℤ) (i : Fin m) :
    (shift n m a *ᵥ z) ((i.addNat a).castLE h) = z i := by simp [shift, mulVec, dotProduct, Fin.val_inj]

theorem shift_mulVec_outside {a m : ℕ} (z : Fin m → ℤ) {l : Fin n} (h : (l : ℕ) < a ∨ m + a ≤ l) :
    (shift n m a *ᵥ z) l = 0 := by
  have off (i : Fin m) : (l : ℕ) ≠ i + a := by omega
  simp [shift, mulVec, dotProduct, off]

end

/-- No member of the list lies in the span of its predecessors. -/
@[expose] def Free (Q : Matrix (Fin n) (Fin n) ℚ) (l : List (Fin n → ℤ)) : Prop := Each (distSq Q · · ≠ 0) ⊥ l

theorem Free.finrank_listSpan (h : Free Q l) : finrank ℤ (listSpan ℤ l) = l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    obtain ⟨front, last, -⟩ := each_append.1 h
    rw [bot_sup_eq] at last
    rw [listSpan_append, listSpan_cons, listSpan_nil, sup_bot_eq, (detSq_sup hQ last).2, ih front, List.length_append]
    rfl

theorem Free.linearIndependent (h : Free Q l) : LinearIndependent ℚ (ratM (rowsOf l)).row := by
  obtain ⟨e, f, emb⟩ := exists_emb (Fin n → ℤ) hQ
  rw [← emb.linearIndependent_iff, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  refine (h.finrank_listSpan hQ).symm.trans ?_
  rw [← emb.rk_map, (emb.isLat (Submodule.FG.of_finite)).rk_eq_finrank_linearSpan, listSpan_eq_span_get,
    Submodule.map_span_range, linearSpan, span_span_of_tower, funext fun i => emb.eq (l.get i)]
  rfl

/-- `‖b_i*‖²` is the squared distance of `b_i` from the span of its predecessors. -/
theorem gsSq_eq_distSq {B : Matrix (Fin r) (Fin n) ℤ} (hB : LinearIndependent ℚ (ratM B).row)
    (i : Fin r) : gsSq (gramQ Q (ratM B)) i = distSq Q (flag B.row i) (B i) := by
  obtain ⟨e, f, emb⟩ := exists_emb (Fin n → ℤ) hQ
  rw [← Rat.cast_inj (α := ℝ), emb.gsSq_eq hB, distSq_cast emb, flag, map_span,
    show InnerProductSpace.gramSchmidt ℝ _ i = _ from gramSchmidtVector_eq_projAlong _ i]
  simp only [projAlong, span_span_of_tower, ← Set.image_comp, emb.eq, Function.comp_def]
  rfl

/-! ## Size reduction -/

/-- The output of `sizeReduceText`. -/
@[expose]
noncomputable def sizeReduce (Q : Matrix (Fin n) (Fin n) ℚ) (l : List (Fin n → ℤ)) (x : Fin n → ℤ) : Fin n → ℤ :=
  let V : Matrix (Fin l.length) (Fin n) ℚ := ratM (rowsOf l)
  x - nearestPlane (gramQ Q V) (coordsQ Q V (toQ x)) ᵥ* rowsOf l

theorem bilin_projQ (h : y ∈ N) : Q.bilin (toQ y) (projQ Q N x) = 0 := by
  obtain ⟨e, f, emb⟩ := exists_emb (Fin n → ℤ) hQ
  rw [← Rat.cast_eq_zero (α := ℝ), ← emb.inner, emb.map_projQ (Submodule.FG.of_finite), ← emb.eq]
  exact inner_right_of_mem_orthogonal (subset_span (mem_map_of_mem h)) (starProjection_apply_mem _ _)

private theorem bilin_vecMul_projQ {B : Matrix (Fin r) (Fin n) ℤ} {c : Fin r → ℚ} (h : ∀ i, c i ≠ 0 → B i ∈ N) :
    Q.bilin (c ᵥ* ratM B) (projQ Q N x) = 0 := by
  rw [vecMul_eq_sum, bilin_apply, sum_dotProduct]
  refine Finset.sum_eq_zero fun i _ => (smul_dotProduct ..).trans (smul_eq_zero.2 (or_iff_not_imp_left.2 fun ne => ?_))
  exact bilin_projQ hQ (h i ne)

omit hQ in
theorem sizeReduce_sub_mem (l : List (Fin n → ℤ)) (x : Fin n → ℤ) : ∃ y ∈ listSpan ℤ l, sizeReduce Q l x = x + y :=
  ⟨_, neg_mem (vecMul_rows_mem _), sub_eq_add_neg ..⟩

/-- The reduced vector is its projection plus the combination of the family that the nearest plane algorithm
leaves. -/
private theorem sizeReduce_eq (h : Free Q l) (x : Fin n → ℤ) : ∃ t : Fin l.length → ℚ, toQ (sizeReduce Q l x) =
    projQ Q (listSpan ℤ l) x +
      (fun j => t j - nearestPlane (gramQ Q (ratM (rowsOf l))) t j) ᵥ* ratM (rowsOf l) := by
  obtain ⟨e, f, emb⟩ := exists_emb (Fin n → ℤ) hQ
  let V : Matrix (Fin l.length) (Fin n) ℚ := ratM (rowsOf l)
  refine ⟨(dualRows Q V * Q) *ᵥ toQ x, ?_⟩
  have projection : projQ Q (listSpan ℤ l) x = toQ x - ((dualRows Q V * Q) *ᵥ toQ x) ᵥ* V := by
    refine emb.rat.injective ?_
    rw [emb.map_projQ (Submodule.FG.of_finite), map_sub, ← mulVec_transpose, mulVec_mulVec, ← onto,
      emb.map_onto (h.linearIndependent hQ), ← starProjection_orthogonal_val, listSpan_eq_span_get,
      Submodule.map_span_range]
    simp only [projAlong, span_span_of_tower, emb.eq]
    rfl
  rw [projection]
  ext j
  simp [sizeReduce, coordsQ, vecMul, dotProduct, sub_mul, V]

theorem quadZ_sizeReduce_le (h : Free Q l) {C : ℚ} (low : Each (distSq Q · · ≤ C) ⊥ l) (x : Fin n → ℤ) :
    quadZ Q (sizeReduce Q l x) ≤ distSq Q (listSpan ℤ l) x + l.length / 4 * C := by
  obtain ⟨t, e⟩ := sizeReduce_eq hQ h x
  have gram := posDef_gramQ hQ (h.linearIndependent hQ)
  have rest := nearestPlane_spec gram t
  have norms : ∑ i, gsSq (gramQ Q (ratM (rowsOf l))) i ≤ l.length * C := by
    refine (Finset.sum_le_card_nsmul _ _ C fun i _ => ?_).trans_eq (by simp)
    rw [gsSq_eq_distSq hQ (h.linearIndependent hQ), flagAt_rows]
    exact bot_sup_eq (listSpan ℤ (l.take i)) ▸ each_iff.1 low i i.2
  generalize (fun j => t j - (nearestPlane (gramQ Q (ratM (rowsOf l))) t j : ℚ)) = s at e rest
  have orth : Q.bilin (s ᵥ* ratM (rowsOf l)) (projQ Q (listSpan ℤ l) x) = 0 :=
    bilin_vecMul_projQ hQ fun i _ => Submodule.subset_span (List.getElem_mem i.2)
  calc quadZ Q (sizeReduce Q l x) = quad Q (projQ Q (listSpan ℤ l) x + s ᵥ* ratM (rowsOf l)) := congrArg (quad Q) e
    _ = distSq Q (listSpan ℤ l) x + quad (gramQ Q (ratM (rowsOf l))) s := by
        rw [add_comm, quad_add hQ.isSymm, orth, ← bilin_self, bilin_vecMul, bilin_self, distSq]
        ring
    _ ≤ _ := by linarith

/-- After size reduction, a vector in the span of the family has `|μ| ≤ 1/2` at the last member `c`. -/
theorem distSq_sizeReduce_le {c : Fin n → ℤ} (h : Free Q (l ++ [c]))
    (mem : distSq Q (listSpan ℤ (l ++ [c])) (sizeReduce Q (l ++ [c]) x) = 0) :
    4 * distSq Q (listSpan ℤ l) (sizeReduce Q (l ++ [c]) x) ≤ distSq Q (listSpan ℤ l) c := by
  obtain ⟨y, hy, moved⟩ := sizeReduce_sub_mem (Q := Q) (l ++ [c]) x
  rw [moved, distSq_add hQ hy] at mem
  obtain ⟨t, e⟩ := sizeReduce_eq hQ h x
  let last : Fin (l ++ [c]).length := ⟨l.length, by simp⟩
  have bound := nearestPlane_mem (gramQ Q (ratM (rowsOf (l ++ [c])))) t last
  generalize (fun j => t j - (nearestPlane (gramQ Q (ratM (rowsOf (l ++ [c])))) t j : ℚ)) = s at e bound
  have top (j : Fin (l ++ [c]).length) : j ≤ last := Fin.le_def.2 (by simpa [last] using j.2)
  have center_zero : gsCenter (gramQ Q (ratM (rowsOf (l ++ [c])))) s last = 0 := by
    simp [gsCenter, gsMu_eq_zero _ (top _)]
  have inside : projQ Q (listSpan ℤ (l ++ [c])) x = 0 := by_contra fun ne => (hQ.quad_pos ne).ne' mem
  have projection : projQ Q (listSpan ℤ l) (sizeReduce Q (l ++ [c]) x) = s last • projQ Q (listSpan ℤ l) c := by
    change projMat Q (listSpan ℤ l) *ᵥ toQ _ = _
    rw [e, inside, zero_add, vecMul_eq_sum, mulVec_sum, Finset.sum_eq_single last (fun j _ ne => ?_) (by simp),
      mulVec_smul]
    · exact congrArg (fun y => s last • projMat Q (listSpan ℤ l) *ᵥ toQ y) (show (l ++ [c])[last] = c by simp [last])
    · have lt : (j : ℕ) < l.length := (top j).lt_of_ne ne
      rw [mulVec_smul]
      refine smul_eq_zero_of_right _ (projQ_of_mem hQ (y := (l ++ [c])[j]) (Submodule.subset_span ?_))
      simp [List.getElem_append_left lt]
  rw [center_zero, sub_zero] at bound
  have square : s last ^ 2 ≤ 1 / 4 := (sq_le_sq' bound.1.le bound.2).trans_eq (by norm_num)
  have scaled : distSq Q (listSpan ℤ l) (sizeReduce Q (l ++ [c]) x) = s last ^ 2 * distSq Q (listSpan ℤ l) c := by
    rw [distSq, projection, quad_smul_vec, distSq]
  nlinarith [distSq_nonneg hQ (listSpan ℤ l) c]

/-! ## Projected blocks -/

variable {B B' : Matrix (Fin n) (Fin n) ℤ} {a m : ℕ}

/-- The block is the Gram matrix of the projected vectors. -/
theorem block_eq_gramQ (hB : B.det ≠ 0) (h : m + a ≤ n) : block (rowsGram Q B) a m =
    gramQ Q (of fun i : Fin m => projQ Q (flag B.row a) (B ((i.addNat a).castLE h))) := by
  have ha := (Nat.le_add_left a m).trans h
  have spans : span ℤ (Set.range (B.submatrix (Fin.castLE ha) id).row) = flag B.row a := by
    rw [flag, ← Fin.range_castLE ha, ← Set.range_comp]
    rfl
  refine (block_gramQ (posDef_rowsGram hQ hB) h).trans (.trans ?_ (gramQ_projQ (Y := B.submatrix (Fin.castLE ha) id) hQ
    ((linearIndependent_rows_of_det_ne_zero hB).comp _ (Fin.castLE_injective ha)) spans
    (B.submatrix (fun i : Fin m => (i.addNat a).castLE h) id)).symm)
  rw [rowsGram, fromRows_map]
  rfl

theorem quadZ_block (hB : B.det ≠ 0) (h : m + a ≤ n) (z : Fin m → ℤ) :
    quadZ (block (rowsGram Q B) a m) z = distSq Q (flag B.row a) ((shift n m a *ᵥ z) ᵥ* B) := by
  have combination : (shift n m a *ᵥ z) ᵥ* B = ∑ i, z i • B ((i.addNat a).castLE h) := by
    rw [vecMul_mulVec, vecMul_eq_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun l => ?_)
    exact Int.cast_injective (α := ℚ)
      ((congrFun₂ (Matrix.map_mul (f := Int.castRingHom ℚ)) i l).trans (congrFun₂ (transpose_shift_mul h (ratM B)) i l))
  rw [block_eq_gramQ hQ hB h, quadZ, ← bilin_self, ← bilin_vecMul, bilin_self, distSq, combination, map_sum,
    vecMul_eq_sum]
  simp only [map_zsmul]
  rfl

theorem gs_eq_distSq (hB : B.det ≠ 0) (i : Fin n) : gs (rowsGram Q B) i = distSq Q (flag B.row i) (B i) := by
  rw [gs, dite_eq_left i.2]
  exact gsSq_eq_distSq hQ (linearIndependent_rows_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((det_map_ne_zero Int.cast_injective).2 hB).isUnit)) i

theorem vol_eq_detSq (hB : B.det ≠ 0) (h : a ≤ n) : vol (rowsGram Q B) a = detSq Q (flag B.row a) := by
  induction a with
  | zero => simp [vol, detSq_bot]
  | succ a ih =>
    have step : flag B.row (a + 1) = flag B.row a ⊔ ℤ ∙ B ⟨a, h⟩ := flag_succ _ ⟨a, h⟩
    have last := gs_eq_distSq hQ hB ⟨a, h⟩
    rw [vol_succ, ih (by omega), step, last, (detSq_sup hQ (last ▸ (gs_pos (posDef_rowsGram hQ hB) _).ne')).1]

/-- The coordinates in the block of the projection of a lattice vector. -/
theorem exists_quadZ_block (hB : B.det ≠ 0) (h : m + a ≤ n) (hx : x ∈ flag B.row (m + a)) : ∃ z : Fin m → ℤ,
    distSq Q (flag B.row a) x = quadZ (block (rowsGram Q B) a m) z ∧ (z = 0 → x ∈ flag B.row a) := by
  obtain ⟨w, hw, rfl⟩ := mem_flag_row.1 hx
  let z (i : Fin m) := w ((i.addNat a).castLE h)
  have head : (w - shift n m a *ᵥ z) ᵥ* B ∈ flag B.row a := mem_flag_row.2 ⟨_, fun l hl => by
    rcases lt_or_ge (l : ℕ) (m + a) with lt | ge
    · obtain ⟨i, rfl⟩ : ∃ i : Fin m, l = (i.addNat a).castLE h := ⟨⟨l - a, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [Pi.sub_apply, shift_mulVec_inside, sub_self]
    · rw [Pi.sub_apply, shift_mulVec_outside _ (.inr ge), hw l ge, sub_self], rfl⟩
  refine ⟨z, ?_, fun zero => by simpa [zero] using head⟩
  rw [quadZ_block hQ hB h, ← distSq_add hQ (x := (shift n m a *ᵥ z) ᵥ* B) head, ← add_vecMul, add_sub_cancel]

/-- The terms of the flag of a basis are primitive sublattices. -/
theorem mem_flagAt_of_distSq (hB : IsUnit B.det) (h : a ≤ n) (zero : distSq Q (flag B.row a) x = 0) :
    x ∈ flag B.row a := by
  obtain ⟨z, e, mem⟩ := exists_quadZ_block hQ hB.ne_zero (m := n - a) (a := a) (x := x) (by omega)
    (by rw [Nat.sub_add_cancel h, flag_row_eq_top_iff.2 hB]; trivial)
  refine mem (by_contra fun ne => ?_)
  exact (quadZ_pos (posDef_block (posDef_rowsGram hQ hB.ne_zero) a _) ne).ne' (e.symm.trans zero)

theorem free_ofFn (hB : B.det ≠ 0) : Free Q (List.ofFn B.row) := each_iff.2 fun i hi => by
  have lt : i < n := by simpa using hi
  rw [bot_sup_eq, List.getElem_ofFn, listSpan_take]
  exact (gs_eq_distSq hQ hB ⟨i, lt⟩ ▸ gs_pos (posDef_rowsGram hQ hB) i :).ne'

theorem finrank_flagAt (hB : B.det ≠ 0) (h : a ≤ n) : finrank ℤ (flag B.row a) = a := by
  have free := free_ofFn hQ hB
  rw [← List.take_append_drop a (List.ofFn B.row)] at free
  rw [← listSpan_take]
  exact (Free.finrank_listSpan hQ (each_append.1 free).1).trans (by simp [h])

/-- A change of basis that maps the first `a` rows to combinations of the first `a` rows. -/
theorem flagAt_mul {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) (hB : IsUnit B.det) (h : a ≤ n)
    (zero : ∀ i j : Fin n, (i : ℕ) < a → a ≤ j → U i j = 0) : flag (U * B).row a = flag B.row a := by
  have unit : IsUnit (U * B).det := det_mul U B ▸ hU.mul hB
  have le : flag (U * B).row a ≤ flag B.row a := by
    rw [flag, span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact mem_flag_row.2 ⟨U i, fun j => zero i j hi, rfl⟩
  refine le.antisymm fun x hx => mem_flagAt_of_distSq hQ unit h (by_contra fun ne => ?_)
  have rank := finrank_mono (sup_le le ((span_singleton_le_iff_mem ..).2 hx))
  rw [(detSq_sup hQ ne).2, finrank_flagAt hQ unit.ne_zero h, finrank_flagAt hQ hB.ne_zero h] at rank
  omega

theorem vol_congr (hB : B.det ≠ 0) (hB' : B'.det ≠ 0) (h : a ≤ n) (e : flag B'.row a = flag B.row a) :
    vol (rowsGram Q B') a = vol (rowsGram Q B) a := by rw [vol_eq_detSq hQ hB h, vol_eq_detSq hQ hB' h, e]

theorem gramSchmidtVector_congr (hB : B.det ≠ 0) (hB' : B'.det ≠ 0) (h : a < n) (e : flag B'.row a = flag B.row a)
    (e' : flag B'.row (a + 1) = flag B.row (a + 1)) : gs (rowsGram Q B') a = gs (rowsGram Q B) a := by
  have next := vol_congr hQ hB hB' h e'
  rw [vol_succ, vol_succ, vol_congr hQ hB hB' h.le e] at next
  exact mul_left_cancel₀ (vol_pos (posDef_rowsGram hQ hB) a).ne' next

end QL.Slide
