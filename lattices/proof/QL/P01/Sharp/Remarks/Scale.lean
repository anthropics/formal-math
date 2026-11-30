/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Scaled
public import QL.P01.Pair.Spec
import QL.P01.Pair.Signs
import QL.LinAlg.Positive.Factor
import QL.Run.Short.Tactic
import QL.Data.ZModule.Vectors
import QL.Poly.Tactic.Reuse.Keep
public import QL.P01.Pair.Basic

/-! # Orthogonal summands and their scales (running text of Sections 31.1 and 31.4)

The change of sign on a summand; a group `𝔮` that is not an ideal; the least scale of an indecomposable summand, which
tells `g Λ ⊥ (g + 1) Λ` from `Λ ⊥ g (g + 1) Λ` and is computed from the output of the algorithm of Theorem 31.1. -/

public section

namespace QL.Sharp

open LinearMap.BilinForm (mem_perp isIndecomposable_map_iff)
open Matrix QL.Pair
open Iso (twoScales entryGcd gramBlock leastScale firstColumns)
open scoped Pointwise

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : Matrix ι ι ℚ} {S' : Matrix ι' ι' ℚ}
  {L P Q : Submodule ℤ (ι → ℚ)} {s s' : ℚ}

/-! ## Two claims of Section 31.1 -/

/-- PAPER. Before Definition 31.3: the change of sign on an orthogonal summand `P` is an isometry, of order two if
`P ≠ 0`. -/
theorem exists_change_of_sign [DecidableEq ι] (hS : S.PosDef) [L.IsLattice ℚ] (hP : S.bilin.IsSummand P L) :
    ∃ h : GL ι ℚ, IsIsometry S L S L h.1 ∧ (∀ y ∈ P, h.1 *ᵥ y = -y) ∧ (∀ y ∈ S.bilin.perp P, h.1 *ᵥ y = y) ∧
      (P ≠ ⊥ → orderOf h = 2) := by
  have nested : Nested S L L := ⟨hS, ‹_›, le_rfl⟩
  obtain ⟨p, hp, rfl⟩ := (bijOn_act nested).surjOn ⟨hP, hP.le⟩
  obtain ⟨h, hh, (val_eq : h.1 = 1 - 2 • p)⟩ := (bijOn_one_sub nested).mapsTo hp
  obtain ⟨on_summand, on_perp⟩ := one_sub_mulVec nested hp
  rw [← val_eq] at on_summand on_perp
  refine ⟨h, hh.1.1, on_summand, on_perp, fun ne_bot => orderOf_eq_prime ?_ ?_⟩
  · rw [sq, Units.ext_iff, Units.val_mul, val_eq, one_sub_mul_self hp.1, Units.val_one]
  · rintro rfl
    refine ne_bot (eq_bot_iff.2 fun y hy => self_eq_neg.1 ?_)
    simpa using on_summand y hy

/-- The ring `𝔯 = End ℤ²`. -/
private abbrev endTwo : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ) := rr (integerVectors _) (integerVectors _) []

private theorem mem_endTwo {X : Matrix (Fin 2) (Fin 2) ℚ} :
    X ∈ endTwo ↔ ∃ Z : Matrix (Fin 2) (Fin 2) ℤ, Z.map Int.cast = X := by
  rw [endTwo, rr_nil]
  exact ⟨exists_int_of_mulVec_mem_std, fun ⟨Z, hZ⟩ _ hy => hZ ▸ map_mulVec_mem_std Z hy⟩

/-- The integer matrices that are strictly upper triangular modulo `2`. -/
private def upperTwo : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {X | ∃ a b c d : ℤ, X = !![2 * (a : ℚ), b; 2 * c, 2 * d]}
  zero_mem' := ⟨0, 0, 0, 0, by simp [← Matrix.ext_iff, Fin.forall_fin_two]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a', b', c', d', rfl⟩
    exact ⟨a + a', b + b', c + c', d + d', by simp [mul_add]⟩
  smul_mem' := by
    rintro n _ ⟨a, b, c, d, rfl⟩
    exact ⟨n * a, n * b, n * c, n * d, by simp [mul_left_comm]⟩

/-- PAPER. After Definition 31.3: in general `𝔮` need not be an ideal of `𝔯`. -/
theorem exists_isNil_not_ideal : ∃ (q : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ)) (f : ℕ),
    IsNil (rr (integerVectors _) (integerVectors _) []) q f ∧ ¬rr (integerVectors _) (integerVectors _) [] * q ≤ q := by
  have le : upperTwo ≤ endTwo := by
    rintro _ ⟨a, b, c, d, rfl⟩
    exact mem_endTwo.2 ⟨!![2 * a, b; 2 * c, 2 * d], by simp [← Matrix.ext_iff, Fin.forall_fin_two]⟩
  have two_le : (2 : ℤ) • endTwo ≤ upperTwo := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨Z, rfl⟩ := mem_endTwo.1 hX
    refine ⟨Z 0 0, 2 * Z 0 1, Z 1 0, Z 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have sq_le : upperTwo * upperTwo ≤ (2 : ℤ) • endTwo := by
    rw [Submodule.mul_le]
    rintro _ ⟨a, b, c, d, rfl⟩ _ ⟨a', b', c', d', rfl⟩
    let half : Matrix (Fin 2) (Fin 2) ℤ :=
      !![2 * a * a' + b * c', a * b' + b * d'; 2 * c * a' + 2 * d * c', c * b' + 2 * d * d']
    refine ⟨_, mem_endTwo.2 ⟨half, rfl⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [half] <;> ring
  refine ⟨upperTwo, 2, ⟨le, two_le, sq_le.trans two_le, one_le_two, sq upperTwo ▸ sq_le⟩, fun ideal => ?_⟩
  obtain ⟨a, b, c, d, prod_eq⟩ := ideal (Submodule.mul_mem_mul (mem_endTwo.2 ⟨!![0, 0; 1, 0], rfl⟩) ⟨0, 1, 0, 0, rfl⟩)
  have corner : ((1 : ℤ) : ℚ) = (2 * d : ℤ) := by simpa [mul_apply] using congrFun₂ prod_eq 1 1
  have odd_eq_even : (1 : ℤ) = 2 * d := Int.cast_injective corner
  omega

/-! ## The scale of a lattice (Section 31.4) -/

variable {m n : ℕ}

private theorem span_content (z : Fin m → ℤ) (c : ℚ) :
    Submodule.span ℤ (Set.range fun j => z j * c) = Submodule.span ℤ {(content z : ℤ) * c} := by
  refine le_antisymm (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem ..).2 ?_)
  · rintro _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := content_dvd z j
    exact Submodule.mem_span_singleton.2 ⟨k, by simp [hk, mul_assoc, mul_left_comm]⟩
  · obtain ⟨coef, bezout⟩ := Finset.gcd_eq_sum_mul Finset.univ z
    rw [content_eq, bezout, ← zsmul_eq_mul, Finset.sum_smul]
    refine sum_mem fun j _ => ?_
    rw [mul_comm, mul_smul, zsmul_eq_mul c]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The entries of `A` generate the same group as their greatest common divisor. -/
private theorem span_entryGcd (A : Matrix (Fin m) (Fin n) ℚ) :
    Submodule.span ℤ (Set.range A.uncurry) = Submodule.span ℤ {entryGcd A} := by
  have rows : Set.range A.uncurry = ⋃ i, Set.range fun j => A.num i j * (A.den : ℚ)⁻¹ := by
    ext
    simp [Function.uncurry, ← div_eq_mul_inv, num_div_den]
  simp only [rows, Submodule.span_iUnion, span_content, ← Submodule.span_range_eq_iSup]
  rw [entryGcd, div_eq_mul_inv, Int.cast_natCast]

private theorem IsScale.unique (h : IsScale S P s) (h' : IsScale S P s') : s = s' := by
  obtain ⟨unit, smul_eq⟩ := Submodule.span_singleton_eq_span_singleton.1 (h.generates.symm.trans h'.generates)
  rcases Int.units_eq_one_or unit with rfl | rfl
  · simpa using smul_eq
  · have neg_eq : -s = s' := by simpa using smul_eq
    linarith [h.pos, h'.pos]

/-- `s(P)` is the greatest common divisor of the entries of the Gram matrix of generators of `P`. -/
private theorem isScale_entryGcd (hS : S.PosDef) {v : Fin n → ι → ℚ}
    (ne_bot : Submodule.span ℤ (Set.range v) ≠ ⊥) :
    IsScale S (.span ℤ (Set.range v)) (entryGcd (gramOn S.bilin v)) := by
  let form : (ι → ℚ) →ₗ[ℤ] (ι → ℚ) →ₗ[ℤ] ℚ := S.bilin.restrictScalars₁₂ ℤ ℤ
  have form_apply (x y) : form x y = S.bilin x y := rfl
  have generates : scaleOf S (.span ℤ (Set.range v)) = .span ℤ {entryGcd (gramOn S.bilin v)} :=
    calc scaleOf S (.span ℤ (Set.range v))
        = Submodule.map₂ form (.span ℤ (Set.range v)) (.span ℤ (Set.range v)) := by
          rw [Submodule.map₂_eq_span_image2, scaleOf]
          congr 1
          ext
          simp [form_apply, eq_comm]
      _ = .span ℤ (Set.range (gramOn S.bilin v).uncurry) := by
          rw [Submodule.map₂_span_span]
          congr 1
          ext
          simp [form_apply, gramOn, Function.uncurry]
      _ = .span ℤ {entryGcd (gramOn S.bilin v)} := span_entryGcd _
  have nonneg : 0 ≤ entryGcd (gramOn S.bilin v) := by
    unfold entryGcd
    positivity
  obtain ⟨y, hy, y_ne⟩ := (Submodule.ne_bot_iff _).1 ne_bot
  have quad_mem : quad S y ∈ scaleOf S (.span ℤ (Set.range v)) := Submodule.subset_span ⟨y, hy, y, hy, rfl⟩
  refine ⟨nonneg.lt_of_ne fun zero_eq => (hS.quad_pos y_ne).ne' ?_, generates⟩
  rwa [generates, ← zero_eq, Submodule.span_zero_singleton] at quad_mem

/-- PAPER. Section 31.4: `s(P)` is defined for `P ≠ 0`. -/
theorem existsUnique_isScale (hS : S.PosDef) (hP : P.FG) (h0 : P ≠ ⊥) : ∃! s, IsScale S P s := by
  obtain ⟨n, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hP
  exact ⟨_, isScale_entryGcd hS h0, fun _ h => h.unique (isScale_entryGcd hS h0)⟩

/-- The map `g` multiplies the form `S` by `c > 0`. -/
private structure IsSimilarity (S : Matrix ι ι ℚ) (S' : Matrix ι' ι' ℚ) (g : Matrix ι' ι ℚ) (c : ℚ) : Prop where
  pos : 0 < c
  pair_eq : ∀ x y, S'.bilin (g *ᵥ x) (g *ᵥ y) = c * S.bilin x y

variable {g : Matrix ι' ι ℚ} {c : ℚ}

private theorem IsSimilarity.isScale (h : IsSimilarity S S' g c) (hs : IsScale S P s) :
    IsScale S' (act g P) (c * s) := by
  refine ⟨mul_pos h.pos hs.pos, ?_⟩
  calc scaleOf S' (act g P) = (scaleOf S P).map (LinearMap.mulLeft ℤ c) := by
        rw [scaleOf, scaleOf, Submodule.map_span]
        congr 1
        ext
        simp [mem_act, h.pair_eq, eq_comm, and_assoc]
    _ = .span ℤ {c * s} := by rw [hs.generates, Submodule.map_span, Set.image_singleton, LinearMap.mulLeft_apply]

private theorem IsSimilarity.mem_perp_iff (h : IsSimilarity S S' g c) {y : ι → ℚ} :
    g *ᵥ y ∈ S'.bilin.perp (act g P) ↔ y ∈ S.bilin.perp P := by
  simp [mem_perp, mem_act, h.pair_eq, h.pos.ne']

private theorem IsSimilarity.isIndecomposable (h : IsSimilarity S S' g c) (hS : S.PosDef)
    (hP : S.bilin.IsIndecomposable P) : S'.bilin.IsIndecomposable (act g P) := by
  have orth (x y) : S'.bilin (g *ᵥ x) (g *ᵥ y) = 0 ↔ S.bilin x y = 0 := by simp [h.pair_eq, h.pos.ne']
  have injective : Function.Injective g.mulVecLin := (injective_iff_map_eq_zero _).2 fun x (hx : g *ᵥ x = 0) =>
    hS.eq_zero_of_quad_eq_zero ((orth x x).1 (by rw [hx, map_zero]))
  exact (isIndecomposable_map_iff orth injective).2 hP

/-! ## The least scale of an indecomposable summand -/

private theorem exists_isScale (hS : S.PosDef) (hP : P ∈ components S) : ∃ s, IsScale S P s := by
  classical
  exact (existsUnique_isScale hS (.of_le_of_isNoetherian hP.1.le) hP.2.1).exists

/-- The scales of the images of the components under a similarity. -/
private theorem IsSimilarity.scales_image (h : IsSimilarity S S' g c) (hS : S.PosDef) :
    {s | ∃ P ∈ act g '' components S, IsScale S' P s} = (c * ·) '' scales S := by
  refine Set.ext fun s => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨P, hP, rfl⟩, hs⟩
    obtain ⟨t, ht⟩ := exists_isScale hS hP
    exact ⟨t, ⟨P, hP, ht⟩, (h.isScale ht).unique hs⟩
  · rintro ⟨t, ⟨P, hP, ht⟩, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, h.isScale ht⟩

/-- PAPER. Section 31.4: the least `s(P)` does not depend on the basis. -/
theorem IsLeastScale.of_isometry (hS : S.PosDef) (hg : IsIsometry S (integerVectors ι) S' (integerVectors ι') g)
    (h : IsLeastScale S s) :
    IsLeastScale S' s := by
  classical
  have subset {α α' : Type} [Fintype α] [Fintype α'] {T : Matrix α α ℚ} {T' : Matrix α' α' ℚ} {f : Matrix α' α ℚ}
      {f' : Matrix α α' ℚ} (hf : IsIsometry T (integerVectors α) T' (integerVectors α') f)
      (left : f' * f = 1) (right : f * f' = 1) : scales T ⊆ scales T' := by
    rintro t ⟨P, ⟨summand, indec⟩, ht⟩
    have similar : IsSimilarity T T' f 1 := ⟨one_pos, fun x y => by rw [hf.pair_eq, one_mul]⟩
    exact ⟨act f P, ⟨hf.isSummand summand, hf.isIndecomposable left indec⟩, one_mul t ▸ similar.isScale ht⟩
  obtain ⟨g', left, right⟩ := hg.exists_inv hS
  rwa [IsLeastScale, ← (subset hg left right).antisymm (subset (hg.inv left right) right left)]

private theorem nested_std [DecidableEq ι] (hS : S.PosDef) : Nested S (integerVectors ι) (integerVectors ι) :=
    ⟨hS, inferInstance, le_rfl⟩

private theorem components_eq_atoms [DecidableEq ι] (hS : S.PosDef) :
    components S = (act · (integerVectors ι)) '' atoms (BB S (integerVectors ι) (integerVectors ι)) := by
  refine Set.ext fun P => ⟨fun ⟨summand, indec⟩ => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (bijOn_act (nested_std hS)).surjOn ⟨summand, summand.le⟩
    exact ⟨p, (mem_atoms_iff (nested_std hS) hp).2 indec, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨((bijOn_act (nested_std hS)).mapsTo hp.1).1, (mem_atoms_iff (nested_std hS) hp.1).1 hp⟩

/-- The components are a decomposition of the lattice. -/
private theorem components_decompose [DecidableEq ι] (hS : S.PosDef) :
    (components S).Pairwise (fun P Q => P ≤ S.bilin.perp Q) ∧ sSup (components S) = integerVectors ι := by
  obtain ⟨D, ⟨indec, orth, sum⟩, -⟩ := existsUnique_decomposition (L := integerVectors ι) hS
  rw [components_eq_atoms hS, ← decomposition_eq (nested_std hS) rfl indec orth sum]
  exact ⟨orth, sum⟩

/-- PAPER. Section 31.4: the least `s(P)` exists. -/
theorem exists_isLeastScale [DecidableEq ι] [Nonempty ι] (hS : S.PosDef) : ∃ s, IsLeastScale S s := by
  have finite_components : (components S).Finite := by
    rw [components_eq_atoms hS]
    exact (nested_std hS).idems.finite_atoms.image _
  have finite_each (P) : {s | IsScale S P s}.Finite := Set.Subsingleton.finite fun _ h _ h' => h.unique h'
  have finite_scales : (scales S).Finite :=
    (finite_components.biUnion fun P _ => finite_each P).subset fun s ⟨P, hP, hs⟩ => Set.mem_biUnion hP hs
  obtain ⟨P, hP⟩ : (components S).Nonempty := by
    by_contra! empty
    have std_eq : integerVectors ι = ⊥ := by rw [← (components_decompose hS).2, empty, sSup_empty]
    simpa [std_eq] using single_mem_integerVectors (Classical.arbitrary ι)
  obtain ⟨s, hs⟩ := exists_isScale hS hP
  exact Set.exists_min_image _ id finite_scales ⟨s, P, hP, hs⟩

/-! ## The lattices `a Λ ⊥ a' Λ` -/

variable [DecidableEq ι] {a a' : ℕ}

/-- The inclusion of the first summand. -/
private abbrev first : Matrix (ι ⊕ ι) ι ℚ := fromRows 1 0

/-- The inclusion of the second summand. -/
private abbrev second : Matrix (ι ⊕ ι) ι ℚ := fromRows 0 1

omit [DecidableEq ι] in
private theorem pair_twoScales (x y : ι ⊕ ι → ℚ) : (twoScales S a a').bilin x y =
    a ^ 2 * S.bilin (x ∘ .inl) (y ∘ .inl) + a' ^ 2 * S.bilin (x ∘ .inr) (y ∘ .inr) := by
  simp [bilin_apply, twoScales, fromBlocks_mulVec, dotProduct_block, smul_mulVec]

private theorem isSimilarity_first (ha : 0 < a) : IsSimilarity S (twoScales S a a') first (a ^ 2) :=
  ⟨by positivity, fun x y => by simp [pair_twoScales, Function.comp_def, ← Pi.zero_def]⟩

private theorem isSimilarity_second (ha' : 0 < a') : IsSimilarity S (twoScales S a a') second (a' ^ 2) :=
  ⟨by positivity, fun x y => by simp [pair_twoScales, Function.comp_def, ← Pi.zero_def]⟩

theorem posDef_twoScales (hS : S.PosDef) (ha : 0 < a) (ha' : 0 < a') : (twoScales S a a').PosDef := by
  have left : ((a : ℚ) ^ 2 • S).PosDef := hS.smul (by positivity)
  have right : ((a' : ℚ) ^ 2 • S).PosDef := hS.smul (by positivity)
  rw [← Matrix.posDef_map_ratCast_iff] at left right ⊢
  simpa only [twoScales, fromBlocks_map, Matrix.map_zero _ (map_zero _)] using left.fromBlocks right

theorem _root_.QL.Iso.posDef_scalePair {m g : ℕ} {S : Matrix (Fin m) (Fin m) ℚ} (hS : S.PosDef) (hg : 1 ≤ g)
    (b : Fin 2) : (Iso.scalePair S g b).PosDef := by
  refine (Matrix.posDef_submatrix_equiv _).2 ?_
  fin_cases b
  · exact posDef_twoScales hS hg g.succ_pos
  · exact posDef_twoScales hS one_pos (Nat.mul_pos hg g.succ_pos)

/-- The components of `a Λ ⊥ a' Λ` are those of the two copies of `Λ`. -/
private theorem components_twoScales (hS : S.PosDef) (ha : 0 < a) (ha' : 0 < a') :
    components (twoScales S a a') = act first '' components S ∪ act second '' components S := by
  obtain ⟨orth, sum⟩ := components_decompose hS
  have posDef := posDef_twoScales hS ha ha'
  have sSup_act (g : Matrix (ι ⊕ ι) ι ℚ) : sSup (act g '' components S) = act g (integerVectors ι) := by
    rw [← sum, sSup_image]
    exact (Submodule.gc_map_comap _).l_sSup.symm
  rw [components_eq_atoms posDef]
  refine (decomposition_eq (nested_std posDef) rfl ?_ ?_ ?_).symm
  · rintro _ (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact (isSimilarity_first ha).isIndecomposable hS hP.2
    · exact (isSimilarity_second ha').isIndecomposable hS hP.2
  · rintro _ (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩) _ (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩) ne <;> refine act_le_iff.2 fun y hy => ?_
    · exact (isSimilarity_first ha).mem_perp_iff.2 (orth hP hQ (ne_of_apply_ne _ ne) hy)
    · simp [mem_perp, mem_act, pair_twoScales, Function.comp_def, ← Pi.zero_def]
    · simp [mem_perp, mem_act, pair_twoScales, Function.comp_def, ← Pi.zero_def]
    · exact (isSimilarity_second ha').mem_perp_iff.2 (orth hP hQ (ne_of_apply_ne _ ne) hy)
  · rw [sSup_union, sSup_act, sSup_act]
    refine le_antisymm (sup_le (act_le_iff.2 fun y hy => ?_) (act_le_iff.2 fun y hy => ?_)) fun y hy => ?_
    · simpa [integerVectors] using ⟨hy, fun _ => ⟨0, Int.cast_zero.symm⟩⟩
    · simpa [integerVectors] using ⟨fun _ => ⟨0, Int.cast_zero.symm⟩, hy⟩
    · have split : y = first *ᵥ (y ∘ .inl) + second *ᵥ (y ∘ .inr) := by simp [funext_iff]
      rw [split]
      exact Submodule.add_mem_sup (mulVec_mem_act fun _ => hy _) (mulVec_mem_act fun _ => hy _)

/-- For `a ≤ a'` the value for `a Λ ⊥ a' Λ` is `a²` times that for `Λ`. -/
private theorem IsLeastScale.twoScales (h : IsLeastScale S s) (hS : S.PosDef) (ha : 0 < a) (le : a ≤ a') :
    IsLeastScale (twoScales S a a') (a ^ 2 * s) := by
  obtain ⟨mem, least⟩ := h
  have s_pos : 0 < s := mem.elim fun _ h => h.2.pos
  have ha' : 0 < a' := ha.trans_le le
  have scales_eq :
      scales (Iso.twoScales S a a') = ((a : ℚ) ^ 2 * ·) '' scales S ∪ ((a' : ℚ) ^ 2 * ·) '' scales S := by
    rw [← (isSimilarity_first (a' := a') ha).scales_image hS, ← (isSimilarity_second (a := a) ha').scales_image hS,
      scales, components_twoScales hS ha ha']
    simp only [Set.mem_union, or_and_right, exists_or, Set.ofPred_or]
  rw [IsLeastScale, scales_eq]
  refine ⟨.inl ⟨s, mem, rfl⟩, ?_⟩
  rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact mul_le_mul_of_nonneg_left (least ht) (sq_nonneg _)
  · exact mul_le_mul (by gcongr) (least ht) s_pos.le (sq_nonneg _)

/-- PAPER. Section 31.4: the value for `g Λ ⊥ (g + 1) Λ` is `g²` times that for `Λ ⊥ g (g + 1) Λ`. -/
theorem isLeastScale_twoScales [Nonempty ι] (hS : S.PosDef) {g : ℕ} (hg : 2 ≤ g) :
    ∃ s, IsLeastScale (twoScales S 1 (g * (g + 1))) s ∧ IsLeastScale (twoScales S g (g + 1)) (g ^ 2 * s) := by
  obtain ⟨s, h⟩ := exists_isLeastScale hS
  have g_pos : 0 < g := by omega
  refine ⟨s, ?_, h.twoScales hS g_pos g.le_succ⟩
  simpa using h.twoScales hS one_pos (Nat.mul_pos g_pos g.succ_pos)

/-! ## The computation from the output of the algorithm of Theorem 31.1 -/

variable {G : Matrix (Fin m) (Fin m) ℚ} {U : Blocks m}

private theorem isScale_gramBlock (hG : G.PosDef) (i : Fin m) (ne_bot : U.span i ≠ ⊥) :
    IsScale G (U.span i) (entryGcd (gramBlock G U i)) := by
  let columns (j : Fin m) : Fin m → ℚ := if U.2 j = U.2 i then ratV (U.1.col j) else 0
  have span_eq : Submodule.span ℤ (Set.range columns) = U.span i := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨j, rfl⟩
      unfold columns
      split_ifs with same
      · exact Submodule.subset_span ⟨j, same, rfl⟩
      · exact zero_mem _
    · rintro _ ⟨j, same, rfl⟩
      exact ⟨j, ite_eq_left same⟩
  have gram_eq : gramOn G.bilin columns = gramBlock G U i := by
    ext j k
    rw [gramBlock, of_apply, Pair.conj_ratM_apply]
    by_cases hj : U.2 j = U.2 i <;> by_cases hk : U.2 k = U.2 i <;> simp [gramOn, columns, bilin_apply, hj, hk]
  rw [← gram_eq, ← span_eq]
  exact isScale_entryGcd hG (span_eq ▸ ne_bot)

private theorem exists_first (i : Fin m) : ∃ j ∈ firstColumns U, gramBlock G U j = gramBlock G U i := by
  obtain ⟨j, same, least⟩ := (wellFounded_lt (α := Fin m)).has_min {j | U.2 j = U.2 i} ⟨i, rfl⟩
  refine ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, decide_eq_true fun k lt e => least k (e.trans same) lt⟩, ?_⟩
  simp only [gramBlock, show U.2 j = U.2 i from same]

/-- PAPER. Section 31.4: the least `s(P)` is computed from the output of the algorithm of Theorem 31.1, … -/
theorem isLeastScale_argmin (hm : 1 ≤ m) (hG : G.PosDef) (h : U.Good G) :
    IsLeastScale G ((((firstColumns U).map fun i => entryGcd (gramBlock G U i)).argmin id).getD 0) := by
  have mem (i) : U.span i ∈ components G := (h _).2 ⟨i, rfl⟩
  have scales_eq : scales G = Set.range fun i => entryGcd (gramBlock G U i) := by
    refine Set.ext fun s => ⟨fun ⟨P, hP, hs⟩ => ?_, fun ⟨i, hi⟩ => ⟨_, mem i, hi ▸ isScale_gramBlock hG i (mem i).2.1⟩⟩
    obtain ⟨i, rfl⟩ := (h P).1 hP
    exact ⟨i, (isScale_gramBlock hG i hP.2.1).unique hs⟩
  rw [IsLeastScale, scales_eq]
  have listed (i) : entryGcd (gramBlock G U i) ∈ (firstColumns U).map fun i => entryGcd (gramBlock G U i) :=
    have ⟨j, first, same⟩ := exists_first (G := G) (U := U) i
    List.mem_map.2 ⟨j, first, congrArg _ same⟩
  obtain ⟨s, mem_list, hs, least⟩ := List.exists_argmin id (List.ne_nil_of_mem (listed ⟨0, hm⟩))
  rw [hs, Option.getD_some]
  exact ⟨(List.mem_map.1 mem_list).imp fun _ => And.right, Set.forall_mem_range.2 fun i => least _ (listed i)⟩

/-- … except with probability at most `ε`, … -/
theorem prob_leastScale {q : GramQuery} (hq : q.Valid) :
    (leastScale q).prob blocksTask.laws (fun s => ¬IsLeastScale q.G s) ≤ .ofReal q.ε :=
  calc (leastScale q).prob blocksTask.laws (fun s => ¬IsLeastScale q.G s)
      ≤ (Alg.ask (S := blocksSig) q).prob blocksTask.laws fun U => ¬blocksTask.Good q U :=
        Alg.prob_mono (t := Alg.ask (S := blocksSig) q) fun _ _ =>
          mt fun good => isLeastScale_argmin hq.pos hq.posDef good.1
    _ ≤ .ofReal q.ε := blocksTask.prob_ask hq

private theorem poly_entryGcd {Γ : Ctx} {m : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} (hA : Poly Γ A) :
    Poly Γ fun i => entryGcd (A i) := by
  have numerators : Poly Γ fun i => (A i).num := by poly
  poly [entryGcd]

/-- The numbers `s(P)` for the blocks. -/
theorem poly_scales {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} {U : ∀ i, Blocks (m i)}
    (hm : PolyU Γ m) (hG : Poly Γ G) (hU : Poly Γ U) :
    Poly Γ fun i => (firstColumns (U i)).map fun k => entryGcd (gramBlock (G i) (U i) k) := by
  have form : Poly Γ fun i => (ratM (U i).1)ᵀ * G i * ratM (U i).1 := by poly
  poly [poly_entryGcd, gramBlock, firstColumns]

/-- … and, apart from the call, in polynomial time (Section 31.4). -/
theorem feas_leastScale {Γ : Ctx} {c : ℕ} {q : Γ.ι → GramQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid) :
    Feas Γ (fun _ => blocksTask.small c) fun i => leastScale (q i) := by
  refine (Task.feas_ask (T := blocksTask) hq valid).bind (.bind (.step _ ?_) (.step _ ?_))
  · enter U hU out
    exact poly_scales (by poly) (by poly) hU
  · poly

end QL.Sharp
