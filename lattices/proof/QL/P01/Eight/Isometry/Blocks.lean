/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Spec
import QL.P01.Pair.Signs
public import QL.Data.ZModule.Subgroup
import QL.P01.Pair.Poly
import QL.P01.Pair.Signed
import QL.P01.Part1Summands
import QL.Data.ZModule.Size
public import QLStatement.P01.Text.Apply.Eight

/-! # The matrix `U` in the proof of Theorem 31.1 (Section 39.2) -/

public section

namespace QL.Eight

open LinearMap.BilinForm (mem_perp le_perp_comm eq_bot_of_le_perp isSummand_of_le_sup isSummand_of_mem)
open Matrix QL.Pair

variable {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (l : List (Submodule ℤ (Fin m → ℚ)))

variable {G l} {P Q : Submodule ℤ (Fin m → ℚ)}

private theorem fg_of_le (h : P ≤ integerVectors _) : P.FG := Submodule.IsLattice.fg.of_le h

private theorem sum_le_iff : l.foldr (· ⊔ ·) ⊥ ≤ Q ↔ ∀ P ∈ l, P ≤ Q := by induction l <;> simp [*]

/-- A sum of pairwise orthogonal summands is a summand. -/
private theorem isSummand_sum (h : ∀ P ∈ l, G.bilin.IsSummand P Q)
    (o : l.Pairwise fun P P' => P' ≤ G.bilin.perp P) : G.bilin.IsSummand (l.foldr (· ⊔ ·) ⊥) Q := by
  induction l with
  | nil => exact (bot_sup_eq _).trans (inf_eq_left.2 fun y _ u hu => by simp [(Submodule.mem_bot ℤ).1 hu])
  | cons P l ih =>
    obtain ⟨hP, h⟩ := List.forall_mem_cons.1 h
    obtain ⟨oP, o⟩ := List.pairwise_cons.1 o
    have ih := ih h o
    refine le_antisymm (sup_le (sup_le hP.le ih.le) inf_le_left) fun y hy => ?_
    obtain ⟨p, hp, x, ⟨hx, hx'⟩, rfl⟩ := Submodule.mem_sup.1 (hP.ge hy)
    obtain ⟨s, hs, z, ⟨hz, hz'⟩, rfl⟩ := Submodule.mem_sup.1 (ih.ge hx)
    have : z ∈ G.bilin.perp P := (Submodule.add_mem_iff_right _ (sum_le_iff.2 oP hs)).1 hx'
    refine add_assoc p s z ▸ Submodule.add_mem_sup (Submodule.add_mem_sup hp hs) ⟨hz, mem_perp.2 fun u hu => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
    rw [LinearMap.map_add₂, mem_perp.1 this a ha, mem_perp.1 hz' b hb, add_zero]

private theorem finrank_sum (hG : G.PosDef) (h : ∀ P ∈ l, P ≤ integerVectors _)
    (o : l.Pairwise fun P P' => P' ≤ G.bilin.perp P) :
    (l.map fun P : Submodule ℤ _ => Module.finrank ℤ P).sum = Module.finrank ℤ ↥(l.foldr (· ⊔ ·) ⊥) := by
  induction l with
  | nil => exact (finrank_bot ..).symm
  | cons P l ih =>
    obtain ⟨hP, h⟩ := List.forall_mem_cons.1 h
    obtain ⟨oP, o⟩ := List.pairwise_cons.1 o
    have e := Submodule.rank_sup_add_rank_inf_eq P (l.foldr (· ⊔ ·) ⊥)
    have := Module.Finite.iff_fg.2 (fg_of_le hP)
    have := Module.Finite.iff_fg.2 (fg_of_le (sum_le_iff.2 h))
    have := Module.Finite.iff_fg.2 (fg_of_le (sup_le hP (sum_le_iff.2 h)))
    rw [eq_bot_of_le_perp hG.isInner.isAnisotropic inf_le_left (inf_le_right.trans (sum_le_iff.2 oP)), rank_bot,
      add_zero] at e
    simp only [← Module.finrank_eq_rank] at e
    rw [List.map_cons, List.sum_cons, ih h o]
    exact_mod_cast e.symm

private theorem mem_columns {x} : x ∈ columns G l ↔ ∃ P, (parts G l)[x.2]? = some P ∧ x.1 ∈ Set.range (zBasis P) := by
  simp only [columns, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_map, List.mem_ofFn']
  exact ⟨fun ⟨P, h, _, h', e⟩ => e ▸ ⟨P.1, h, h'⟩, fun ⟨P, h, h'⟩ => ⟨(P, x.2), h, x.1, h', rfl⟩⟩

variable (hG : G.PosDef) (h : SummandsOk G (integerVectors _) (integerVectors _) l)
include h

private theorem parts_le : ∀ P ∈ parts G l, P ≤ integerVectors _ := by simpa [parts, or_imp, forall_and] using h.le

private theorem parts_orth : (parts G l).Pairwise fun P P' => P' ≤ G.bilin.perp P :=
  List.pairwise_append.2 ⟨h.orth, List.pairwise_singleton .., fun P hP _ e => List.mem_singleton.1 e ▸
    fun _ hy u hu => hy.2 u (sum_le_iff.1 le_rfl P hP hu)⟩

private theorem parts_sum : (parts G l).foldr (· ⊔ ·) ⊥ = integerVectors _ :=
  le_antisymm (sum_le_iff.2 (parts_le h)) ((isSummand_sum h.summand h.orth).ge.trans (sup_le
    (sum_le_iff.2 fun P hP => sum_le_iff.1 le_rfl P (List.mem_append_left _ hP))
    (sum_le_iff.1 le_rfl _ (List.mem_append_right _ (List.mem_singleton_self _)))))

include hG

private theorem length_columns : (columns G l).length = m := by
  have := finrank_sum hG (parts_le h) (parts_orth h)
  rw [parts_sum h, Submodule.IsLattice.finrank_of_pi ℚ, Fintype.card_fin, ← List.zipIdx_map_fst 0 (parts G l),
    List.map_map] at this
  simpa [columns, Function.comp_def] using this

/-- The columns of `U`, with the numbers of their blocks, are the list `columns`. -/
private theorem getElem_columns (j : Fin m) : (columns G l)[j.1]'(j.2.trans_eq (length_columns hG h).symm) =
    (ratV ((blocksOf G l).1.col j), (blocksOf G l).2 j) := by
  have lt := j.2.trans_eq (length_columns hG h).symm
  obtain ⟨P, hP, k, e⟩ := mem_columns.1 (List.getElem_mem lt)
  have le := parts_le h P (List.mem_of_getElem? hP)
  obtain ⟨n, hn⟩ := mem_integerVectors_iff_ratV.1 (e ▸ le ((isBasis_zBasis (fg_of_le le)).mem k))
  refine Prod.ext (funext fun i => ?_) ?_
  · simp [blocksOf, ratV, lt, ← hn]
  · simp [blocksOf, lt]

private theorem mem_columns' {x} :
    x ∈ columns G l ↔ ∃ j, (blocksOf G l).2 j = x.2 ∧ x.1 = ratV ((blocksOf G l).1.col j) := by
  refine List.mem_iff_getElem.trans ⟨fun ⟨j, lt, e⟩ => ⟨⟨j, lt.trans_eq (length_columns hG h)⟩, ?_⟩, fun ⟨j, e, e'⟩ =>
    ⟨j, _, (getElem_columns hG h j).trans (Prod.ext e'.symm e)⟩⟩
  have := e.symm.trans (getElem_columns hG h ⟨j, lt.trans_eq (length_columns hG h)⟩)
  simp [this]

/-- The columns with the number `k` span the part with this number. -/
private theorem span_columns {k : ℕ} (hP : (parts G l)[k]? = some P) :
    Submodule.span ℤ {y | ∃ j, (blocksOf G l).2 j = k ∧ y = ratV ((blocksOf G l).1.col j)} = P := by
  rw [← (isBasis_zBasis (fg_of_le (parts_le h P (List.mem_of_getElem? hP)))).spannedLattice_eq]
  refine congrArg _ (Set.ext fun y => (mem_columns' hG h (x := (y, k))).symm.trans ?_)
  simp [mem_columns, hP]

private theorem exists_part (j : Fin m) : ∃ P, (parts G l)[(blocksOf G l).2 j]? = some P ∧
    ratV ((blocksOf G l).1.col j) ∈ Set.range (zBasis P) :=
  mem_columns.1 ((mem_columns' hG h (x := (_, _))).2 ⟨j, rfl, rfl⟩)

/-- Proof of 31.1: `Uᵀ G U` is block diagonal in every execution. -/
theorem blocksOf_ok : (blocksOf G l).Ok G := by
  refine ⟨?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · have (i : Fin m) : ∃ z, (blocksOf G l).1 *ᵥ z = Pi.single i 1 := by
      have : integerVectors _ ≤ Submodule.span ℤ (Set.range fun j => ratV ((blocksOf G l).1.col j)) :=
        (parts_sum h).ge.trans (sum_le_iff.2 fun P hP => by
          obtain ⟨k, hk⟩ := List.getElem?_of_mem hP
          exact (span_columns hG h hk).ge.trans (Submodule.span_mono fun _ ⟨j, _, e⟩ => ⟨j, e.symm⟩))
      obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (this (single_mem_integerVectors i))
      refine ⟨z, ratV_injective ((funext fun a => ?_).trans (hz.trans ((castVec_single ..).trans (by simp)).symm))⟩
      simp [ratV, mulVec, dotProduct, mul_comm]
    choose z hz using this
    exact isUnit_det_of_right_inverse (B := (of z)ᵀ) (Matrix.ext fun a i => (congrFun (hz i) a).trans (by
      simp [one_apply, Pi.single_apply]))
  · have : (columns G l).Pairwise fun a b => a.2 ≤ b.2 := by
      refine List.pairwise_flatMap.2 ⟨fun P _ => List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => le_rfl), ?_⟩
      simp only [List.forall_mem_map]
      exact List.pairwise_iff_getElem.2 fun a b _ _ hab _ _ _ _ => by simpa using hab.le
    rcases hij.eq_or_lt with rfl | hij
    · rfl
    have lt (j : Fin m) := j.2.trans_eq (length_columns hG h).symm
    simpa only [getElem_columns hG h] using List.pairwise_iff_getElem.1 this i j (lt i) (lt j) hij
  · have key {i j} (hij : (blocksOf G l).2 i < (blocksOf G l).2 j) :
        G.bilin (ratV ((blocksOf G l).1.col i)) (ratV ((blocksOf G l).1.col j)) = 0 := by
      obtain ⟨P, hP, k, e⟩ := exists_part hG h i
      obtain ⟨Q, hQ, k', e'⟩ := exists_part hG h j
      have fg {P k} (hP : (parts G l)[k]? = some P) := fg_of_le (parts_le h P (List.mem_of_getElem? hP))
      have hk := (isBasis_zBasis (fg hP)).mem k
      have hk' := (isBasis_zBasis (fg hQ)).mem k'
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hP
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hQ
      exact List.pairwise_iff_getElem.1 (parts_orth h) _ _ _ _ hij (e' ▸ hk') _ (e ▸ hk)
    rw [conj_ratM_apply]
    exact hij.lt_or_gt.elim key fun hij => (hG.isSymm.bilin_comm ..).trans (key hij)

/-- Proof of 31.1: if the list has all indecomposable summands, the blocks are their Gram matrices. -/
theorem blocksOf_good (all : SummandsAll G (integerVectors _) (integerVectors _) l) : (blocksOf G l).Good G := by
  have bot : ℤ^m ⊓ G.bilin.perp (l.foldr (· ⊔ ·) ⊥) = ⊥ := by
    obtain ⟨D, ⟨indec, orth, sum⟩, -⟩ := existsUnique_decomposition (L := ℤ^m) hG
    refine eq_bot_of_le_perp hG.isInner.isAnisotropic (inf_le_left.trans (sum.ge.trans (sSup_le fun P hP => ?_)))
      inf_le_right
    have summand := isSummand_of_mem orth sum hP
    exact sum_le_iff.1 le_rfl P ((all P).2 ⟨summand, indec P hP, summand.le⟩)
  refine fun P => ⟨fun hP => ?_, ?_⟩
  · have mem : P ∈ parts G l := List.mem_append_left _ ((all P).2 ⟨hP.1, hP.2, hP.1.le⟩)
    obtain ⟨k, hk⟩ := List.getElem?_of_mem mem
    have e := span_columns hG h hk
    by_contra hn
    refine hP.2.1 (e.symm.trans (Submodule.span_eq_bot.2 fun _ ⟨j, hj, _⟩ => (hn ⟨j, ?_⟩).elim))
    rw [Blocks.span, hj, e]
  · rintro ⟨i, rfl⟩
    obtain ⟨P, hP, k, -⟩ := exists_part hG h i
    rw [Blocks.span, span_columns hG h hP]
    rcases List.mem_append.1 (List.mem_of_getElem? hP) with hl | hl
    · exact ((all P).1 hl).imp_right (·.1)
    · obtain rfl := (List.mem_singleton.1 hl).trans bot
      exact (k.cast (finrank_bot ..)).elim0

omit hG h

/-- Proof of 31.1: if the columns `v_j` of `B` form an orthonormal basis of `L`, then `Uᵀ G U = 1`, as the
indecomposable summands are the `m` sublattices `ℤ v_j` (`Sieve.isSummand_and_isIndecomposable_iff`). -/
private theorem eq_one {G B : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) {U : Blocks m} (ok : U.Ok (ratM G))
    (good : U.Good (ratM G)) (hB : Bᵀ * G * B = 1) : (ratM U.1)ᵀ * ratM G * ratM U.1 = 1 := by
  have unit (j k : Fin m) : (ratM G).bilin (ratV (B.col j)) (ratV (B.col k)) = if j = k then 1 else 0 := by
    rw [← conj_ratM_apply, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hB]
    simp [one_apply]
  have block (j : Fin m) : ∃ i, .span ℤ {ratV (B.col j)} = U.span i := by
    obtain ⟨summand, indec⟩ := (Sieve.isSummand_and_isIndecomposable_iff hG hB).2 ⟨j, rfl⟩
    rw [← isSummand_ratL, ratL_top] at summand
    simpa [ratL, Submodule.map_span] using! (good _).1 ⟨summand, isIndecomposable_ratL.2 indec⟩
  choose σ hσ using block
  have distinct : (U.2 ∘ σ).Injective := fun j k e => by_contra fun ne => by
    have same : U.span (σ j) = U.span (σ k) := by rw [Blocks.span, Blocks.span, show U.2 (σ j) = U.2 (σ k) from e]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (((hσ j).trans (same.trans (hσ k).symm)).le
      (Submodule.mem_span_singleton_self _))
    have norm := unit j j
    nth_rw 2 [← ha] at norm
    simp [← Int.cast_smul_eq_zsmul ℚ, map_smul, unit, ne] at norm
  have onto := Finite.surjective_of_injective distinct.of_comp
  have single : U.2.Injective := distinct.of_comp_right onto
  ext i j
  rcases eq_or_ne i j with rfl | ne
  · obtain ⟨k, rfl⟩ := onto i
    have line := hσ k
    simp only [Blocks.span, single.eq_iff, exists_eq_left, Set.ofPred_eq_eq_singleton] at line
    obtain ⟨z, hz⟩ := Submodule.span_singleton_eq_span_singleton.1 line
    rw [conj_ratM_apply, ← hz, one_apply_eq]
    rcases Int.units_eq_one_or z with rfl | rfl
    · simpa using unit k k
    · simpa [bilin_apply, mulVec_neg] using unit k k
  · rw [ok.zero i j (single.ne ne), one_apply_ne ne]

/-- The last sentence of Theorem 31.1: the columns of `B⁻¹` form an orthonormal basis of `L`; so `Uᵀ G U = 1`, and `B U`
is integral and orthogonal, that is, a signed permutation matrix. -/
theorem _root_.QL.Pair.Blocks.Good.signed {U : Blocks m} (good : U.Good G) (ok : U.Ok G) : U.Signed G := by
  rintro B hB rfl
  have iso {A : Matrix (Fin m) (Fin m) ℤ} (hA : IsUnit A.det) : act (ratM A) (integerVectors _) = integerVectors _ :=
    act_std_iff.2 ((isUnit_iff_isUnit_det A).2 hA)
  have conj (A : Matrix (Fin m) (Fin m) ℤ) :
      (ratM A)ᵀ * ratM (Bᵀ * B) * ratM A = (ratM (B * A))ᵀ * 1 * ratM (B * A) := by
    simp only [Matrix.map_mul, transpose_mul, Matrix.mul_assoc, Matrix.one_mul, transpose_map]
  have rotation : Sieve.IsRotation (Bᵀ * B) := ⟨B, (isUnit_iff_isUnit_det B).2 hB, rfl⟩
  have orthonormal : B⁻¹ᵀ * (Bᵀ * B) * B⁻¹ = 1 := by
    rw [← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, mul_nonsing_inv _ hB, transpose_one, Matrix.one_mul]
  have identity := eq_one rotation.isForm ok good orthonormal
  obtain ⟨σ, a, ha⟩ := isIsometry_std_iff.1 ⟨conj _ ▸ identity, iso (det_mul B U.1 ▸ hB.mul ok.unit)⟩
  refine ⟨identity, σ, fun j => (-1) ^ (a j : ℕ), fun i j => Int.cast_injective (α := ℚ) ((congrFun₂ ha i j).trans ?_)⟩
  simp [signedMat]

/-- If the lattice has an orthonormal basis, then `G = Bᵀ B` with `B ∈ GL_m(ℤ)`; so `Uᵀ G U = 1`. -/
theorem _root_.QL.Pair.Blocks.Signed.eq_one {U : Blocks m} (h : U.Signed G) {A : Matrix (Fin m) (Fin m) ℚ}
    (hA : IsIsometry 1 (integerVectors _) G (integerVectors _) A) : (ratM U.1)ᵀ * G * ratM U.1 = 1 := by
  obtain ⟨A', left, right⟩ := hA.exists_inv .one
  have back := hA.inv left right
  obtain ⟨B, rfl⟩ := exists_int_of_mulVec_mem_std fun _ => back.mulVec_mem
  obtain ⟨B', rfl⟩ := exists_int_of_mulVec_mem_std fun _ => hA.mulVec_mem
  have inverse : B * B' = 1 := map_injective Int.cast_injective ((Matrix.map_mul ..).trans (left.trans (by simp)))
  refine (h B (isUnit_det_of_right_inverse inverse) ?_).1
  rw [← back.form, Matrix.mul_one]
  exact (Matrix.map_mul (f := Int.castRingHom ℚ)).symm

/-! ## Sizes and time -/

section Sizes

private theorem zDen_le_one (h : P ≤ integerVectors _) : zDen P ≤ 2 ^ 0 :=
  Nat.le_of_dvd one_pos (zDen_dvd (fg_of_le h) fun x hx j => by simpa using! h hx _)

include hG

/-- A summand of `ℤ^m` is spanned by the columns of the projection onto it. -/
private theorem exists_short_span (hP : G.bilin.IsSummand P (integerVectors _)) : ∃ s : Set (Fin m → ℚ), s ⊆ P ∧
    (P : Set (Fin m → ℚ)) ⊆ Submodule.span ℚ s ∧ ∀ x ∈ s, ∀ j, |qcoord x j| ≤ 2 ^ (4 * leafCount G + leafCount G) := by
  obtain ⟨p, hp, rfl⟩ := (bijOn_act (N := integerVectors _) ⟨hG, inferInstance, le_rfl⟩).surjOn ⟨hP, hP.le⟩
  refine ⟨Set.range p.col, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, single_mem_integerVectors k, by simp⟩
  · rintro _ ⟨y, -, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨y, funext fun j => by simp [mulVec, dotProduct, mul_comm]⟩
  · rintro _ ⟨k, rfl⟩ j
    have square a : p a k ^ 2 ≤ 2 ^ (4 * leafCount G + leafCount G) := by
      refine (entry_sq_le_of_mem_BB hG hp a k).trans ((le_abs_self _).trans ?_)
      grw [abs_mul, (Ht.inv_of_leafCount G).abs_le, (Ht.of_leafCount G).abs_le, pow_add]
    exact abs_le_of_sq_le_sq ((square _).trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)) (by positivity)

include h

private theorem isSummand_rest :
    G.bilin.IsSummand (integerVectors _ ⊓ G.bilin.perp (l.foldr (· ⊔ ·) ⊥)) (integerVectors _) :=
  isSummand_of_le_sup inf_le_left ((isSummand_sum h.summand h.orth).ge.trans ((sup_comm ..).trans_le
    (sup_le_sup_left (le_inf (sum_le_iff.2 h.le) (le_perp_comm hG.isInner.isAnisotropic inf_le_right)) _)))

private theorem abs_blocksOf_le (i j) : |(blocksOf G l).1 i j| ≤
    2 ^ (QCoord.dim (Fin m → ℚ) * (QCoord.dim (Fin m → ℚ) + 2 * (4 * leafCount G + leafCount G) + 1)) := by
  obtain ⟨P, hP, k, e⟩ := exists_part hG h j
  have summand : G.bilin.IsSummand P (integerVectors _) := by
    obtain mem | mem := List.mem_append.1 (List.mem_of_getElem? hP)
    exacts [h.summand P mem, List.mem_singleton.1 mem ▸ isSummand_rest hG h]
  obtain ⟨s, sub, spans, short⟩ := exists_short_span hG summand
  have bound := abs_le_of_qcoord
    (abs_zBasis_le_of_span (fg_of_le summand.le) (zDen_le_one summand.le) sub spans short k) i
  rw [e, zero_mul, add_zero, add_comm, ← mul_add_one, castVec_apply, eq_intCast] at bound
  exact_mod_cast bound

private theorem label_le (j) : (blocksOf G l).2 j ≤ l.length := by
  obtain ⟨P, hP, -⟩ := exists_part hG h j
  simpa [parts, Nat.lt_succ_iff] using (List.getElem?_eq_some_iff.1 hP).1

end Sizes

@[poly] theorem _root_.QL.Poly.blocksOf {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ}
    {l : ∀ i, List (Submodule ℤ (Fin (m i) → ℚ))} (hG : Poly Γ G) (hl : Poly Γ l) (pos : ∀ i, (G i).PosDef)
    (h : ∀ i, SummandsOk (G i) (integerVectors _) (integerVectors _) (l i)) : Poly Γ fun i => blocksOf (G i) (l i) := by
  have hm := hG.enum_of_matrix
  have h0 : Poly Γ fun i => (0 : Fin (m i) → ℚ) := .pi_zero hm (.const 0)
  have height : PBd Γ fun i => 4 * leafCount (G i) + leafCount (G i) := by poly
  have summands : Small Γ (fun i => Submodule ℤ (Fin (m i) → ℚ)) fun i P => (G i).bilin.IsSummand P
    (integerVectors _) :=
    (Small.subgroup h0 (.qdim h0) (.const 0) height).mono fun i _ hP =>
      ⟨fg_of_le hP.le, zDen_le_one hP.le, exists_short_span (pos i) hP⟩
  have span : Poly Γ fun i => (l i).foldr (· ⊔ ·) ⊥ :=
    (Poly.zspan_list h0 (hl.list_flatMap (f := fun _ P => List.ofFn (zgen P)) Poly.var.zgen_list)).congr fun i => by
      have := fun P hP => fg_of_le ((h i).le P hP)
      generalize l i = l at this
      induction l with
      | nil => simp
      | cons P l ih =>
        obtain ⟨hP, hl⟩ := List.forall_mem_cons.1 this
        rw [List.foldr_cons, ← ih hl, ← span_ofFn_zgen hP, ← Submodule.span_union, span_ofFn_zgen hP]
        exact congrArg _ (Set.ext fun _ => List.mem_append)
  have sum := span.resize_small summands fun i => isSummand_sum (h i).summand (h i).orth
  have rest := (poly_inf_perp hG (poly_std hm) sum (fun _ => fg_of_le le_rfl)
    fun i => fg_of_le (sum_le_iff.2 (h i).le)).resize_small summands fun i => isSummand_rest (pos i) (h i)
  have hp : Poly Γ fun i => parts (G i) (l i) := hl.list_append (.cons rest .nil)
  have numbered : Poly Γ fun i => (parts (G i) (l i)).zipIdx := hp.share fun held => held.list_zipIdx (.const 0)
  have hc : Poly Γ fun i => columns (G i) (l i) := numbered.list_flatMap
    (f := fun i (P : Submodule ℤ (Fin (m i) → ℚ) × ℕ) => (List.ofFn (zBasis P.1)).map (·, P.2)) (by poly)
  have dim : PBd Γ fun i => QCoord.dim (Fin (m i) → ℚ) := hm.enumCard.bd.of_le fun _ => (mul_one _).le
  have entries := Small.like hG
    (.int_abs_le_two_pow (dim.mul ((dim.add ((PBd.const 2).mul height)).add (.const 1))))
  have labels := Small.pi hm (.nat_size (PBd.length hl).lg)
  have blocks : Poly Γ fun i => Eight.blocksOf (G i) (l i) := by
    refine hc.share ?_
    keep hc
    poly [blocksOf]
  exact blocks.resize_small (entries.prod labels) fun i =>
    ⟨abs_blocksOf_le (pos i) (h i), fun j => Nat.size_le_size (label_le (pos i) (h i) j)⟩

end QL.Eight
