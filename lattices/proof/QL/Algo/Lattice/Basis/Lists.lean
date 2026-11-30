/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Span.Lists
public import QLStatement.Base.Routines.Lists
public import QL.Algo.Lattice.Basis.Proj
public import QL.Algo.Lattice.Rat.Frame
public import QL.Algo.Lattice.Data.Basis
import QL.Algo.Lattice.Basis.Babai
import QL.Analysis.Matrix.OpNorm
import QL.Data.Matrix.Linear
public import QL.Lattice.Reduce.Nearest
import QL.Lattice.Reduce.Reduced
import QL.Comb.Fun

/-! # Bases as lists of rational vectors: the operations of `QLStatement/Base/Routines/Lists` are correct

The definitions stand in the namespace of paper 2, and the numbers are those of its Fact 2.1 and Lemma 2.2. -/

public section

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule Matrix RatLat

variable {n : ℕ} {B U : List (QVec n)} {x t : QVec n}


theorem vecR_ne_zero {ι : Type} {x : ι → ℚ} (h : x ≠ 0) : toSpace x ≠ 0 :=
  fun e => h (toSpace_injective (e.trans (map_zero toSpace).symm))

theorem act_coord {m ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix m ι ℝ) (v : Vec ι) (i) :
    lin A v i = ∑ j, A i j * v j := rfl

theorem vecR_mulVec {m ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix m ι ℚ) (x : ι → ℚ) :
    toSpace (A *ᵥ x) = lin (matR A) (toSpace x) := by
  ext i; simp [mulVec, dotProduct, act_coord]

theorem maxNormSq_le_iff {r : ℚ} (hr : 0 ≤ r) : maxNormSq B ≤ r ↔ ∀ u ∈ B, normSq u ≤ r := by
  induction B with
  | nil => simpa [maxNormSq]
  | cons a l ih => simpa [maxNormSq] using fun _ => by simpa [maxNormSq] using ih

theorem le_maxNormSq (h : x ∈ B) : normSq x ≤ maxNormSq B := Crypto.le_foldr_max (List.mem_map_of_mem h)

theorem norm_vecR_sq (x : QVec n) : ‖toSpace x‖ ^ 2 = normSq x := Common.norm_pt_two_sq x

@[sign] theorem normSq_nonneg (x : QVec n) : 0 ≤ normSq x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem sum_normSq_nonneg (B : List (QVec n)) : 0 ≤ (B.map normSq).sum := List.sum_nonneg (by simp [normSq_nonneg])

theorem normSq_le_sum (h : x ∈ B) : normSq x ≤ (B.map normSq).sum :=
  List.single_le_sum (by simp [normSq_nonneg]) _ (List.mem_map_of_mem h)

theorem range_rowsOf (B : List (QVec n)) : Set.range (rowsOf B).row = {x | x ∈ B} := Set.range_list_get B

theorem spanZ_eq_qlat (B : List (QVec n)) : listSpan ℤ B = Common.qlat (rowsOf B)ᵀ :=
  congrArg (Submodule.span ℤ) (range_rowsOf B).symm

theorem spanQ_eq_qsub (B : List (QVec n)) : listSpan ℚ B = Common.qsub (rowsOf B)ᵀ :=
  congrArg (Submodule.span ℚ) (range_rowsOf B).symm

theorem fam_ofFn {r : ℕ} (f : Fin r → QVec n) : fam (List.ofFn f) = (toSpace ∘ f) ∘ Fin.cast List.length_ofFn :=
  List.comp_get_ofFn ..

@[simp] theorem length_cols {k} (B : Matrix (Fin n) (Fin k) ℚ) : (cols B).length = k := List.length_ofFn

theorem getD_cols {k} (B : Matrix (Fin n) (Fin k) ℚ) (j : Fin k) : (cols B).getD j 0 = B.col j := by
  simp [cols, List.getD_eq_getElem?_getD]

theorem fam_cols {k} (B : Matrix (Fin n) (Fin k) ℚ) :
    fam (cols B) = (fun j => toSpace (B.col j)) ∘ Fin.cast (length_cols B) := fam_ofFn _

theorem indep_cols {k} {B : Matrix (Fin n) (Fin k) ℚ} : Indep (cols B) ↔ Common.HasIndependentColumns B := by
  rw [Indep, fam_cols, indep_cast, Common.isBasis_iff_real]

theorem indep_cols_iff {B : QMat n} : Indep (cols B) ↔ B.det ≠ 0 := indep_cols.trans Common.isBasis_iff_det

theorem lat_eq_latL {k} (B : Matrix (Fin n) (Fin k) ℚ) : Common.latticeOf B = latL (cols B) := by
  rw [latL, fam_cols, spannedLattice_cast]
  rfl

theorem fam_take (B : List (QVec n)) (i : ℕ) : fam (B.take i) = fam B ∘ Fin.castLE (List.length_take_le' ..) :=
  List.comp_get_take ..

theorem fam_map {m : ℕ} (f : QVec n → QVec m) (B : List (QVec n)) :
    fam (B.map f) = (fun i : Fin B.length => toSpace (f B[i])) ∘ Fin.cast (List.length_map f) :=
  List.comp_get_map ..

theorem fam_map_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : List (QVec n)) :
    fam (B.map (A *ᵥ ·)) = (lin (matR A) ∘ fam B) ∘ Fin.cast (List.length_map _) := by
  rw [fam_map]
  simp only [vecR_mulVec]
  rfl

theorem fam_concat (B : List (QVec n)) (u : QVec n) :
    fam (B ++ [u]) = (Fin.snoc (fam B) (toSpace u) : Fin (B.length + 1) → _) ∘ Fin.cast (by simp) :=
  List.comp_get_concat ..

theorem vecR_vecMul (c : Fin B.length → ℚ) : toSpace (c ᵥ* rowsOf B) = ∑ i, (c i : ℝ) • fam B i :=
  mulVec_transpose (rowsOf B) c ▸ Common.pt_mulVec (rowsOf B)ᵀ c

theorem gram_fam (B : List (QVec n)) : gram ℝ (fam B) = matR (gramL B) := Common.gram_pt_col (rowsOf B)ᵀ

theorem range_fam (B : List (QVec n)) : Set.range (fam B) = toSpace '' {x | x ∈ B} := List.range_comp_get ..

theorem latL_eq_map (B : List (QVec n)) : latL B = (listSpan ℤ B).map toSpace := by
  rw [latL, spannedLattice, range_fam, map_span]

theorem sp_latL (B : List (QVec n)) : linearSpan (latL B) = spanL B := span_span_of_tower ..

theorem spanL_eq_rspan (B : List (QVec n)) : spanL B = rspan toSpace (listSpan ℚ B) := by
  rw [rspan_span, spanL, range_fam]

theorem mem_spanQ : x ∈ listSpan ℚ B ↔ toSpace x ∈ spanL B := spanL_eq_rspan B ▸ Common.pt_mem_rspan.symm

theorem vecR_mem_spanL (h : x ∈ listSpan ℚ B) : toSpace x ∈ spanL B := mem_spanQ.1 h

theorem fam_mem_spanL (h : x ∈ B) : toSpace x ∈ spanL B := vecR_mem_spanL (subset_span h)

theorem act_one_sub_projL (B : List (QVec n)) :
    lin (matR (1 - projL B)) = ((spanL B)ᗮ.starProjection : Vec (Fin n) →ₗ[ℝ] Vec (Fin n)) := by
  refine (EuclideanSpace.basisFun _ ℝ).toBasis.ext fun i => ?_
  have unit : (EuclideanSpace.basisFun _ ℝ).toBasis i = toSpace (Pi.single i 1) := by
    ext j
    by_cases same : j = i <;> simp [same]
  rw [unit, ← vecR_mulVec, spanL_eq_rspan]
  exact Common.pt_projAlong (listSpan ℚ B) _

theorem act_projL (B : List (QVec n)) (v) : lin (matR (projL B)) v = (spanL B).starProjection v := by
  have rest := LinearMap.congr_fun (act_one_sub_projL B) v
  rw [show matR (1 - projL B) = 1 - matR (projL B) by ext; simp [one_apply, apply_ite], lin, map_sub] at rest
  simpa using rest

theorem mem_spanZ : x ∈ listSpan ℤ B ↔ toSpace x ∈ latL B := spanZ_eq_qlat B ▸ Common.mem_latP_iff_qlat.symm

theorem exists_of_mem_latL {v} (h : v ∈ latL B) : ∃ x ∈ listSpan ℤ B, toSpace x = v := by
  rwa [latL_eq_map] at h

theorem spanL_ne_top (lt : B.length < n) : spanL B ≠ ⊤ := fun top => by
  have rank : finrank ℝ (spanL B) ≤ Fintype.card (Fin B.length) := finrank_range_le_card (fam B)
  rw [top] at rank
  simp [lt.not_ge] at rank

theorem spanZ_le_spanQ (h : x ∈ listSpan ℤ B) : x ∈ listSpan ℚ B := span_subset_span ℤ ℚ _ h

theorem Indep.finrank_spanL (h : Indep B) : finrank ℝ (spanL B) = B.length := by
  rw [finrank_span_eq_card h, Fintype.card_fin]

theorem Indep.rk_latL (h : Indep B) : latticeRank (latL B) = B.length := (isBasis_spannedLattice h).latticeRank_eq

theorem Indep.isLat (h : Indep B) : IsDiscreteLattice (latL B) := isLat_span h

theorem Indep.length_eq (h : Indep U) (h' : Indep B) (e : spanL U = spanL B) : U.length = B.length := by
  rw [← h.finrank_spanL, e, h'.finrank_spanL]

theorem Indep.isBasis (h : Indep B) : IsBasis (fam B) (latL B) := ⟨h, rfl⟩

theorem Indep.length_le (h : Indep B) : B.length ≤ n := by
  simpa using h.fintype_card_le_finrank

theorem indep_iff_rat : Indep B ↔ Common.HasIndependentColumns (rowsOf B)ᵀ := Common.isBasis_iff_real.symm

theorem indep_ofFn {r : ℕ} {f : Fin r → QVec n} : Indep (List.ofFn f) ↔ LinearIndependent ℚ f :=
  indep_cols (B := (of f)ᵀ)

theorem Indep.isGram (h : Indep B) : IsGram (gramL B) (fam B) := (indep_iff_rat.1 h).isGram

theorem Indep.posDef (h : Indep B) : (gramL B).PosDef := h.isGram.posDef

@[sign]
theorem Indep.maxGramSchmidtNorm_pos (h : Indep B) (ne : B ≠ []) : 0 < maxGramSchmidtNorm (fam B) :=
  Euclid.maxGramSchmidtNorm_pos h (List.length_pos_iff.2 ne)

theorem Indep.gsMaxSq_eq (h : Indep B) : (gsMaxSq B : ℝ) = maxGramSchmidtNorm (fam B) ^ 2 := by
  rw [← h.isGram.fold_max_gsSq, gsMaxSq, List.ofFn_eq_map]
  rfl

/-- The members of a size-reduced basis have norm at most `√n ‖B̃‖`. -/
theorem Indep.normSq_le (h : Indep B) (size : SizeReduced (fam B)) {r : ℚ} (le : maxGramSchmidtNorm (fam B) ^ 2 ≤ r) :
    ∀ u ∈ B, normSq u ≤ n * r := List.forall_mem_iff_getElem.2 fun j hj => by
  rw [← Rat.cast_le (K := ℝ), ← norm_vecR_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (size.norm_le ⟨j, hj⟩) 2).trans ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  push_cast
  gcongr
  exact h.length_le

theorem Indep.coords_eq (h : Indep B) (c : Fin B.length → ℚ) : coords B (c ᵥ* rowsOf B) = c :=
  mulVec_transpose (rowsOf B) c ▸ (indep_iff_rat.1 h).coords_mulVec c

theorem Indep.coords_vecMul (h : Indep B) (hx : x ∈ listSpan ℚ B) : coords B x ᵥ* rowsOf B = x := by
  obtain ⟨c, rfl⟩ := Common.mem_qsub.1 (spanQ_eq_qsub B ▸ hx)
  rw [mulVec_transpose, h.coords_eq]

theorem mem_spanZ_iff : x ∈ listSpan ℤ B ↔ ∃ z : Fin B.length → ℤ, ratV z ᵥ* rowsOf B = x := by
  simp only [spanZ_eq_qlat, Common.mem_qlat, mulVec_transpose]

theorem Indep.coords_int (h : Indep B) (hx : x ∈ listSpan ℚ B) : x ∈ listSpan ℤ B ↔ ∀ i, ∃ z : ℤ, coords B x i = z := by
  rw [mem_spanZ_iff]
  refine ⟨by rintro ⟨z, rfl⟩ i; exact ⟨z i, by rw [h.coords_eq]; rfl⟩, fun e => ?_⟩
  choose z hz using e
  exact ⟨z, (funext hz : _ = ratV z) ▸ h.coords_vecMul hx⟩

@[simp] theorem length_combine {r} (V : Matrix (Fin r) (Fin B.length) ℤ) : (combine B V).length = r := List.length_ofFn

theorem fam_combine {r} (V : Matrix (Fin r) (Fin B.length) ℤ) :
    fam (combine B V) = comb V (fam B) ∘ Fin.cast (length_combine V) :=
  (fam_cols _).trans <| congrArg (· ∘ _) <| map_intCast_comb (R := ℝ) V (fam B) ▸ funext fun i =>
    Common.pt_mulVec _ (ratV (V i))

theorem Indep.combine (h : Indep B) {V : Matrix (Fin B.length) (Fin B.length) ℤ} (hV : IsUnit V.det) :
    Indep (combine B V) ∧ latL (combine B V) = latL B := by
  have := h.isBasis.comb hV
  rw [Indep, latL, fam_combine, indep_cast, spannedLattice_cast]
  exact ⟨this.indep, this.spannedLattice_eq⟩

theorem lll_eq (B : List (QVec n)) : lll B = combine B (lllRat (gramL B)) := rfl

/-- The output of the LLL algorithm, for P02 Fact 2.1 (a). -/
theorem Indep.lll (h : Indep B) :
    Indep (lll B) ∧ latL (lll B) = latL B ∧ (lll B).length = B.length ∧ IsSiegelReduced (fam (lll B)) ∧
    maxGramSchmidtNorm (fam (lll B)) ≤ maxGramSchmidtNorm (fam B) := by
  rw [lll_eq, Indep, latL, fam_combine, indep_cast, spannedLattice_cast, isSiegelReduced_cast,
    maxGramSchmidtNorm_comp_cast]
  exact ⟨h.isGram.lll.1.indep, h.isGram.lll.1.spannedLattice_eq, length_cols _, h.isGram.lll.2⟩

/-- Size reduction. -/
theorem Indep.sizeRed (h : Indep B) : let C := P02.combine B (sizeRed (gramL B))
    Indep C ∧ latL C = latL B ∧ SizeReduced (fam C) ∧ maxGramSchmidtNorm (fam C) = maxGramSchmidtNorm (fam B) := by
  obtain ⟨basis, size, norms⟩ := h.isGram.sizeRed
  simp only [Indep, latL, fam_combine, indep_cast, spannedLattice_cast, sizeReduced_cast, maxGramSchmidtNorm_comp_cast]
  exact ⟨basis.indep, basis.spannedLattice_eq, size, iSup_congr norms⟩

theorem spanL_append (B S : List (QVec n)) : spanL (B ++ S) = spanL B ⊔ spanL S := by
  simp only [spanL, range_fam, List.setOfPred_mem_append, Set.image_union, span_union]

theorem latL_append (B S : List (QVec n)) : latL (B ++ S) = latL B ⊔ latL S := by
  simp only [latL, spannedLattice, range_fam, List.setOfPred_mem_append, Set.image_union, span_union]

theorem spanL_le {W : Submodule ℝ (Vec (Fin n))} : spanL B ≤ W ↔ ∀ u ∈ B, toSpace u ∈ W := by
  rw [spanL, range_fam, span_le, Set.image_subset_iff]
  rfl

theorem latL_le {W : Submodule ℤ (Vec (Fin n))} : latL B ≤ W ↔ ∀ u ∈ B, toSpace u ∈ W := by
  rw [latL, spannedLattice, range_fam, span_le, Set.image_subset_iff]
  rfl

theorem fam_mem_latL (h : x ∈ B) : toSpace x ∈ latL B := latL_le.1 le_rfl x h

theorem indep_nil : Indep ([] : List (QVec n)) := linearIndependent_empty_type (ι := Fin 0)

theorem indep_concat : Indep (B ++ [x]) ↔ Indep B ∧ x ∉ listSpan ℚ B := by
  rw [Indep, fam_concat, indep_cast, linearIndependent_finSnoc, mem_spanQ]

theorem gsMax_concat (B : List (QVec n)) (u : QVec n) :
    maxGramSchmidtNorm (fam (B ++ [u])) =
      max (maxGramSchmidtNorm (fam B)) ‖(spanL B)ᗮ.starProjection (toSpace u)‖ := by
  rw [fam_concat, maxGramSchmidtNorm_comp_cast, maxGramSchmidtNorm_snoc]
  rfl

theorem spanQ_pickBasis (S : List (QVec n)) : listSpan ℚ (pickBasis S) = listSpan ℚ S := by
  simpa only [Set.image_id] using! span_keepIndep (K := ℚ) (v := id) (l := S)

open Classical in
private theorem pickBasis_concat (S : List (QVec n)) (u : QVec n) :
    pickBasis (S ++ [u]) = if u ∈ listSpan ℚ (pickBasis S) then pickBasis S else pickBasis S ++ [u] := by
  simpa only [Set.image_id, spanQ_pickBasis] using! keepIndep_concat (K := ℚ) (v := id) (l := S) (a := u)

theorem pickBasis_spec (S : List (QVec n)) :
    Indep (pickBasis S) ∧ (pickBasis S).Sublist S ∧ spanL (pickBasis S) = spanL S := by
  refine ⟨?_, keepIndep_sublist, by rw [spanL_eq_rspan, spanL_eq_rspan, spanQ_pickBasis]⟩
  induction S using List.reverseRecOn with
  | nil => exact indep_nil
  | append_singleton S u ih =>
    rw [pickBasis_concat]
    split_ifs with m
    exacts [ih, indep_concat.2 ⟨ih, m⟩]

/-- The Gram-Schmidt norms of `pickBasis S` are the nonzero ones among those of `S`. -/
theorem gsMax_pickBasis (S : List (QVec n)) : maxGramSchmidtNorm (fam (pickBasis S)) = maxGramSchmidtNorm (fam S) := by
  induction S using List.reverseRecOn with
  | nil => rfl
  | append_singleton S u ih =>
    rw [gsMax_concat, ← ih, ← (pickBasis_spec S).2.2, pickBasis_concat]
    by_cases m : u ∈ listSpan ℚ (pickBasis S)
    · rw [ite_eq_left m, starProjection_orthogonal_apply_eq_zero (mem_spanQ.1 m), norm_zero,
        max_eq_left (maxGramSchmidtNorm_nonneg _)]
    · rw [ite_eq_right m, gsMax_concat]

theorem spanL_take (B : List (QVec n)) (i : ℕ) : spanL (B.take i) = span ℝ (fam B '' {j | j.1 < i}) := by
  rw [spanL, range_fam, List.setOfPred_mem_take, ← Set.image_comp]
  rfl

theorem Indep.fam_eq_comb (h : Indep B) (len : U.length = B.length) (mem : ∀ u ∈ U, u ∈ listSpan ℤ B) :
    fam U = comb (of fun i j => (coords B (U.getD (i : Fin B.length) 0) j).num) (fam B) ∘ Fin.cast len :=
  funext fun i => by
  have row_mem := mem _ (List.getElem_mem i.2)
  rw [← map_intCast_comb (R := ℝ), Function.comp_apply, comb_apply, fam, Fin.getElem_fin,
    ← h.coords_vecMul (spanZ_le_spanQ row_mem), vecR_vecMul]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨z, hz⟩ := (h.coords_int (spanZ_le_spanQ row_mem)).1 row_mem j
  simp [hz]

theorem Indep.det_coords_ne_zero (h : Indep B) (hU : Indep U) (len : U.length = B.length)
    (mem : ∀ u ∈ U, u ∈ listSpan ℤ B) :
    (of fun (i : Fin B.length) j => (coords B (U.getD i 0) j).num).det ≠ 0 :=
  det_ne_zero_of_linearIndependent_comb (b := fam B)
    (((indep_cast len).1 (h.fam_eq_comb len mem ▸ hU)).restrict_scalars' ℤ)

/-- For P02 Fact 2.1 (b). The first `i` members of the new basis span the same space as the first `i` members of `U`. -/
theorem Indep.basisFrom (h : Indep B) (hU : Indep U) (len : U.length = B.length) (mem : ∀ u ∈ U, u ∈ listSpan ℤ B) :
    Indep (basisFrom B U) ∧ latL (basisFrom B U) = latL B ∧ (basisFrom B U).length = B.length ∧
      (∀ i j, i.1 = j.1 → ‖gramSchmidt ℝ (fam (basisFrom B U)) i‖ ≤ ‖gramSchmidt ℝ (fam U) j‖) ∧
        maxGramSchmidtNorm (fam (basisFrom B U)) ≤ maxGramSchmidtNorm (fam U) ∧
      ∀ i, spanL ((basisFrom B U).take i) = spanL (U.take i) := by
  obtain ⟨basis, -, gs_le, spans⟩ := h.isGram.basisOfFullRank (h.det_coords_ne_zero hU len mem)
  unfold P02.basisFrom
  simp only [Indep, latL, spanL_take, fam_combine, h.fam_eq_comb len mem, indep_cast, spannedLattice_cast,
    gramSchmidtVector_comp_cast, maxGramSchmidtNorm_comp_cast, Fin.image_comp_cast]
  exact ⟨basis.indep, basis.spannedLattice_eq, length_combine _, fun i j e =>
    (gs_le _).trans_eq (by congr 2; exact Fin.ext e),
    maxGramSchmidtNorm_le (maxGramSchmidtNorm_nonneg _) fun i => (gs_le i).trans
      (norm_gramSchmidtVector_le_maxGramSchmidtNorm ..), spans⟩

theorem Indep.sizeReduced_basisFrom (h : Indep B) (hU : Indep U) (len : U.length = B.length)
    (mem : ∀ u ∈ U, u ∈ listSpan ℤ B) : SizeReduced (fam (P02.basisFrom B U)) := by
  rw [P02.basisFrom, fam_combine, sizeReduced_cast]
  exact (h.isGram.basisOfFullRank (h.det_coords_ne_zero hU len mem)).2.1

private theorem map_inf_spanQ (B G : List (QVec n)) :
    (listSpan ℤ B ⊓ (listSpan ℚ G).restrictScalars ℤ).map toSpace = latL B ⊓ (spanL G).restrictScalars ℤ :=
  latL_eq_map B ▸ map_inf fun _ => mem_spanQ

theorem interBasis_spec (B G : List (QVec n)) :
    Indep (interBasis B G) ∧ latL (interBasis B G) = latL B ⊓ (spanL G).restrictScalars ℤ := by
  have fg : (listSpan ℤ B ⊓ (listSpan ℚ G).restrictScalars ℤ).FG := (fg_listSpan B).of_le inf_le_left
  refine ⟨indep_ofFn.2 (isBasis_zBasis fg).indep, ?_⟩
  rw [latL_eq_map, interBasis, listSpan_ofFn, ← spannedLattice, (isBasis_zBasis fg).spannedLattice_eq, map_inf_spanQ]

theorem Indep.take (h : Indep B) (i) : Indep (B.take i) ∧ IsSaturated (latL (B.take i)) (latL B) ∧
    maxGramSchmidtNorm (fam (B.take i)) ≤ maxGramSchmidtNorm (fam B) ∧
      (IsSiegelReduced (fam B) → IsSiegelReduced (fam (B.take i))) := by
  rw [Indep, latL, fam_take]
  have := h.isBasis.isSat_take (List.length_take_le' i B)
  exact ⟨this.1.indep, this.2.1, maxGramSchmidtNorm_comp_castLE .., fun red => red.castLE _⟩

/-- P02 Fact 2.1 (c); P03 Fact 1.1 (c): the algorithm. -/
theorem adapted_spec [∀ r ν, (smithTask r ν).Method]
    (h : Indep B) (G : List (QVec n)) : Indep (adapted B G) ∧ latL (adapted B G) = latL B ∧
    latL ((adapted B G).take (latticeRank (latL B ⊓ (spanL G).restrictScalars ℤ))) =
      latL B ⊓ (spanL G).restrictScalars ℤ := by
  obtain ⟨indep, same⟩ : Indep (adapted B G) ∧ latL (adapted B G) = latL B :=
    h.combine (by rw [det_transpose]; exact isUnit_det_kerFirst _)
  obtain ⟨k, le, meet⟩ := exists_span_kerFirst ((1 - projL G) * (rowsOf B)ᵀ) (v := (rowsOf B).row)
    (φ := (1 - projL G).mulVecLin.restrictScalars ℤ) fun z => by
      rw [← mulVec_mulVec, mulVec_transpose]
      refine congrArg ((1 - projL G) *ᵥ ·) (funext fun i => ?_)
      rw [latticePoint_apply]
      simp [vecMul, dotProduct]
  have head : latL ((adapted B G).take k) = latL B ⊓ (spanL G).restrictScalars ℤ := by
    rw [LinearMap.ker_restrictScalars, projL, ker_one_sub_projOf, range_rowsOf] at meet
    rw [← map_inf_spanQ, latL_eq_map, ← meet]
    refine congrArg (fun s => (span ℤ s).map _) (Set.ext fun y => ?_)
    simp only [adapted, combine, cols, Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.getElem_ofFn,
      List.length_ofFn, Set.mem_image]
    have row (j) : ((rowsOf B)ᵀ * (kerFirst ((1 - projL G) * (rowsOf B)ᵀ)).map Int.cast).col j =
        latticePoint (rowsOf B).row ((kerFirst ((1 - projL G) * (rowsOf B)ᵀ)).col j) :=
          (latticePoint_col (rowsOf B)ᵀ _).symm
    exact ⟨fun ⟨j, lt, e⟩ => ⟨⟨j, by omega⟩, (lt_min_iff.1 lt).1, (row _).symm.trans e⟩,
      fun ⟨j, lt, e⟩ => ⟨j, lt_min lt j.2, (row _).trans e⟩⟩
  refine ⟨indep, same, ?_⟩
  have len : k ≤ (adapted B G).length := le.trans_eq (length_combine _).symm
  rw [← head, (indep.take k).1.rk_latL, List.length_take_of_le len]

theorem nearest_eq (B : List (QVec n)) (t : QVec n) : nearest B t =
    (fun i => (-nearestPlane (gramL B) (-coords B t) i : ℤ) : Fin B.length → ℚ) ᵥ* rowsOf B := by
  have neg : Common.coords (rowsOf B)ᵀ (-t) = -coords B t := by simp only [coords, Common.coords, mulVec_neg]
  rw [nearest, Common.babai, neg, mulVec_transpose, ← neg_vecMul]
  exact congrArg (· ᵥ* _) (funext fun _ => (Int.cast_neg _).symm)

/-- P02 Fact 2.1 (d). -/
theorem Indep.isNearest (h : Indep B) (ht : t ∈ listSpan ℚ B) :
    IsNearest (fam B) (toSpace t) (toSpace (nearest B t)) := by
  have := isNearest_nearestPlane h (f := Rat.castHom ℝ) Rat.cast_strictMono h.isGram.gram_eq (coords B t)
  rw [Rat.coe_castHom, ← vecR_vecMul, h.coords_vecMul ht] at this
  rw [nearest_eq, vecR_vecMul]
  simpa only [Rat.cast_intCast] using this

theorem Indep.dualL (h : Indep B) :
    ∃ e : (dualL B).length = B.length, fam (dualL B) = dualFamily (fam B) ∘ Fin.cast e :=
  ⟨_, (fam_cols _).trans (congrArg (· ∘ _) (funext (indep_iff_rat.1 h).pt_col_dualOf))⟩

theorem Indep.vecR_dualOf_mulVec (h : Indep B) (x : Fin B.length → ℚ) :
    toSpace (Common.dualOf (rowsOf B)ᵀ *ᵥ x) = ∑ j, (x j : ℝ) • dualFamily (fam B) j :=
  (Common.pt_mulVec ..).trans (by simp only [(indep_iff_rat.1 h).pt_col_dualOf]; rfl)

theorem Indep.latL_dualL (h : Indep B) : Indep (P02.dualL B) ∧ latL (P02.dualL B) = dual (latL B) :=
  ⟨indep_cols.2 (indep_iff_rat.1 h).isBasis_dualOf, (lat_eq_latL _).symm.trans (indep_iff_rat.1 h).lat_dualOf⟩

theorem latL_map {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : List (QVec n)) :
    latL (B.map (A *ᵥ ·)) = linearImage (lin (matR A)) (latL B) := by
  rw [latL, fam_map_mulVec, spannedLattice_cast, linearImage, spannedLattice, latL, spannedLattice, map_span,
    Set.range_comp]; rfl

theorem act_injective {A : QMat n} (hA : IsUnit A.det) : Function.Injective (lin (matR A)) := fun _ _ e =>
  WithLp.ofLp_injective 2 (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
    (det_map_ringHom (Rat.castHom ℝ) A ▸ hA.map _)) (congrArg WithLp.ofLp e))

theorem Indep.map (h : Indep B) {A : QMat n} (hA : IsUnit A.det) :
    Indep (B.map (A *ᵥ ·)) ∧ latL (B.map (A *ᵥ ·)) = linearImage (lin (matR A)) (latL B) := by
  refine ⟨?_, latL_map A B⟩
  rw [Indep, fam_map_mulVec, indep_cast]
  exact h.map' _ (LinearMap.ker_eq_bot.2 (act_injective hA))

section
open scoped Pointwise
variable {c : ℚ}

theorem fam_scale (c : ℚ) (B : List (QVec n)) :
    fam (B.map (c • ·)) = (LinearMap.lsmul ℝ _ (c : ℝ) ∘ fam B) ∘ Fin.cast (List.length_map _) :=
  funext fun _ => (congrArg toSpace (List.getElem_map _)).trans (toSpace_smul ..)

theorem latL_scale (c : ℚ) (B : List (QVec n)) : latL (B.map (c • ·)) = (c : ℝ) • latL B := by
  rw [latL, fam_scale, spannedLattice_cast, spannedLattice, Set.range_comp, latL, spannedLattice, smul_eq_linearImage,
    linearImage, map_span]
  rfl

theorem Indep.scale (h : Indep B) (hc : c ≠ 0) : Indep (B.map (c • ·)) := by
  rw [Indep, fam_scale, indep_cast]
  exact h.map' _ (LinearMap.ker_lsmul (mod_cast hc))

theorem norm_gs_scale_le (hc : 0 ≤ c) (B : List (QVec n)) (i) :
    ‖gramSchmidt ℝ (fam (B.map (c • ·))) i‖ ≤ c * ‖gramSchmidt ℝ (fam B) (i.cast (List.length_map _))‖ := by
  rw [fam_scale, gramSchmidtVector_comp_cast]
  exact norm_gramSchmidtVector_map_le
    (fun x _ => ((norm_smul (c : ℝ) x).trans (by rw [norm_of_nonneg (mod_cast hc)])).le) _

theorem gsMax_scale_le (hc : 0 ≤ c) (B : List (QVec n)) :
    maxGramSchmidtNorm (fam (B.map (c • ·))) ≤ c * maxGramSchmidtNorm (fam B) :=
  maxGramSchmidtNorm_le
    (mul_nonneg (mod_cast hc) (maxGramSchmidtNorm_nonneg _)) fun i => by grw [norm_gs_scale_le hc,
    norm_gramSchmidtVector_le_maxGramSchmidtNorm]

end

theorem latL_map_proj (B B₁ : List (QVec n)) :
    latL (B.map ((1 - projL B₁) *ᵥ ·)) = quotientLattice (latL B₁) (latL B) := by
  simp only [latL_map, act_one_sub_projL, quotientLattice, sp_latL]

/-- Proof of P02 Lemma 2.2: the basis of `X / X₁` and the independent vectors to which Fact 2.1 (b) is applied. -/
theorem quot_bases [∀ r ν, (smithTask r ν).Method]
    (h : Indep B) {B₁ : List (QVec n)} (h₁ : Indep B₁) (hs : IsSaturated (latL B₁) (latL B)) :
    let C' := ((adapted B B₁).drop B₁.length).map ((1 - projL B₁) *ᵥ ·)
    let U := pickBasis (B.map ((1 - projL B₁) *ᵥ ·))
    Indep C' ∧ latL C' = quotientLattice (latL B₁) (latL B) ∧ Indep U ∧ U.length = C'.length ∧ ∀ u ∈ U,
      u ∈ listSpan ℤ C' := by
  intro C' U
  obtain ⟨indep, same, head⟩ := adapted_spec h B₁
  have meet : latL B ⊓ (spanL B₁).restrictScalars ℤ = latL B₁ :=
    le_antisymm (fun x hx => hs.mem x hx.1 (sp_latL B₁ ▸ hx.2)) fun x hx => ⟨hs.le hx, sp_latL B₁ ▸ subset_span hx⟩
  rw [meet, h₁.rk_latL] at head
  have head_vanishes (u) (hu : u ∈ (adapted B B₁).take B₁.length) : toSpace ((1 - projL B₁) *ᵥ u) = 0 := by
    rw [vecR_mulVec, act_one_sub_projL, ContinuousLinearMap.coe_coe,
      starProjection_orthogonal_apply_eq_zero (sp_latL B₁ ▸ subset_span (head.le (fam_mem_latL hu)))]
  have generates : latL C' = quotientLattice (latL B₁) (latL B) := by
    rw [← same, ← latL_map_proj, ← List.take_append_drop B₁.length (adapted B B₁), List.map_append, latL_append,
      sup_eq_right.2 (latL_le.2 ?_)]
    exact List.forall_mem_map.2 fun u hu => head_vanishes u hu ▸ zero_mem _
  have ranks : finrank ℝ (spanL C') + B₁.length = (adapted B B₁).length := by
    rw [← sp_latL, generates, ← (hs.isLat_along h.isLat).rk_eq_finrank_linearSpan, ← h₁.rk_latL, ← indep.rk_latL, same]
    exact hs.rk_along_add h.isLat
  have indep_tail : Indep C' := by
    have length : C'.length = (adapted B B₁).length - B₁.length := by simp [C']
    refine linearIndependent_iff_card_eq_finrank_span.2 ?_
    change Fintype.card (Fin C'.length) = finrank ℝ (spanL C')
    rw [Fintype.card_fin]
    omega
  obtain ⟨indep_picked, sublist, same_span⟩ := pickBasis_spec (B.map ((1 - projL B₁) *ᵥ ·))
  refine ⟨indep_tail, generates, indep_picked, indep_picked.length_eq indep_tail ?_, fun u hu => mem_spanZ.2 ?_⟩
  · rw [same_span, ← sp_latL, ← sp_latL, generates, latL_map_proj]
  · rw [generates, ← latL_map_proj]
    exact fam_mem_latL (sublist.subset hu)

end QL.P02
