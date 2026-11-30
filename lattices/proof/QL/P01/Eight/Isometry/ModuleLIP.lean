/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.ZModule.Size
import QL.P01.Eight.Isometry.Solved
import QL.Algo.Field.Order.TablePoly
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
public import QL.P01.Eight.Isometry.Standard
public import QL.Algo.Field.Order.Table

/-! # Corollary 39.8 and the module lattice isomorphism problem (Remark 39.9)

`K` is a CM field and `b` a basis of its ring of integers `A`. An element of `K` is given by its rational coordinates,
an element of `K^u` by a vector with the indices `Fin u × Fin n`. A module with its Hermitian form `h` is given by the
matrix `H` of `h` on `K^u` and by generators `g` of a full `A`-submodule of `K^u`. A submodule of `K^u` with the
standard form is the case `H = 1`; a pseudo-basis gives the generators `pseudoGens`. -/

public section

namespace QL.Eight

open Matrix QL.Pair Module NumberField Submodule
open scoped ComplexOrder Pointwise

variable {n u v : ℕ} {κ : Type}

/-! ## The data, from coordinates -/

section
variable (table : Fin n → Matrix (Fin n) (Fin n) ℤ) (bar : Matrix (Fin n) (Fin n) ℤ)
  (H : Matrix (Fin u) (Fin u) (Fin n → ℚ)) (g : κ → Fin u × Fin n → ℚ)

/-- The coordinates in the basis `genBasis`. -/
@[expose] noncomputable def genCoords : Matrix (Fin (finrank ℤ (genLattice table g))) (Fin u × Fin n) ℚ :=
  ((genBasis table g)ᵀ * genBasis table g)⁻¹ * (genBasis table g)ᵀ

private theorem genFrame_eq : genFrame table g = (genBasis table g, genCoords table g) := rfl

private theorem htOn_copies : HtOn (leafCount table) fun x => ∃ k p q, x = copies u _ (ratM (table k)) p q := by
  refine ((HtOn.mul (Ht.one (μ := Fin u)) (LS.htOn_tab_rat table)).mono ?_).of_le (zero_add _).le
  rintro _ ⟨k, p, q, rfl⟩
  exact ⟨_, _, ⟨p.1, q.1, rfl⟩, ⟨k, p.2, q.2, rfl⟩, rfl⟩

private theorem coordHt_gens [Enumeration κ] [Enc κ] : CoordHt (leafCount table + leafCount g + u * n)
    (Set.range fun p : Fin n × κ => copies u _ (ratM (table p.1)) *ᵥ g p.2) := by
  refine coordHt_vec.2 (((htOn_copies (u := u) table).dot (Ht.of_leafCount (of g))
    ((by simp : Fintype.card (Fin u × Fin n) = u * n).trans_le Nat.lt_two_pow_self.le)).mono ?_)
  rintro _ ⟨_, ⟨p, rfl⟩, j, rfl⟩
  exact ⟨_, _, fun l => ⟨p.1, j, l, rfl⟩, fun l => ⟨p.2, l, rfl⟩, rfl⟩

private theorem ht_genBasis [Enumeration κ] [Enc κ] :
    Ht (basisBits (u * n) (leafCount table + leafCount g + u * n)) (genBasis table g) := by
  classical
  have : Finite κ := (Fintype.ofList _ Enumeration.complete).finite
  have dim : QCoord.dim (Fin u × Fin n → ℚ) = u * n := by simp [QCoord.dim, Enumeration.card_eq]
  refine dim ▸ (coordHt_vec.1 ((coordHt_gens table g).basis (fg_span (Set.finite_range _)) rfl)).mono ?_
  rintro _ ⟨p, j, rfl⟩
  exact ⟨_, ⟨j, rfl⟩, p, rfl⟩

private theorem htOn_mulBy {m : ℕ} {S : ℚ → Prop} (h : HtOn m S) :
    HtOn (m + leafCount table + n) fun x => ∃ a, (∀ k, S (a k)) ∧ ∃ i j, x = mulBy table a i j := by
  refine (h.dot (LS.htOn_tab_rat table) ((Fintype.card_fin n).trans_le Nat.lt_two_pow_self.le)).mono ?_
  rintro _ ⟨a, ha, i, j, rfl⟩
  exact ⟨a, fun k => table k i j, ha, fun k => ⟨k, i, j, rfl⟩, by simp [mulBy, Matrix.sum_apply, dotProduct]⟩

/-- An entry is the trace of a product of three matrices. -/
private theorem ht_traceGram :
    Ht (leafCount table + (leafCount H + leafCount table + n) + n + (leafCount (ratM bar) + leafCount table + n) +
      n + 0 + n)
      (traceGram table bar H) := by
  have card : Fintype.card (Fin n) ≤ 2 ^ n := (Fintype.card_fin n).trans_le Nat.lt_two_pow_self.le
  have form :=
    (HtOn.entries (Enumeration.list.map fun i => of (H i))).of_le (leafCount_values_le (δ := Fin u → Fin n → ℚ) H)
  have left := (LS.htOn_tab_rat table).dot (htOn_mulBy table form) card
  refine ((left.dot (htOn_mulBy table (Ht.of_leafCount (ratM bar))) card).dot .one card).ht fun p q =>
    ⟨fun i => (ratM (table p.2) * mulBy table (H p.1 q.1) * mulBy table fun l => bar l q.2) i i, 1, fun i =>
      ⟨_, _, fun j => ⟨_, _, fun k => ⟨p.2, i, k, rfl⟩, fun k => ⟨_, fun l => ?_, k, j, rfl⟩, rfl⟩,
        fun j => ⟨_, fun l => ⟨l, q.2, rfl⟩, j, i, rfl⟩, rfl⟩, fun _ => rfl, by rw [dotProduct_one]; rfl⟩
  exact ⟨_, List.mem_map_of_mem (Enumeration.complete p.1), q.1, l, rfl⟩

private theorem mul_le_leafCount : u * n ≤ leafCount H := by
  obtain rfl | pos := u.eq_zero_or_pos
  · simp
  · have cells := card_mul_card_le (of (H ⟨0, pos⟩))
    rw [Enumeration.card_fin, Enumeration.card_fin] at cells
    exact cells.trans (leafCount_apply_le (δ := fun _ => Fin u → Fin n → ℚ) H _)

end

section
variable {Γ : Ctx} {n u : Γ.ι → ℕ} {κ r : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)]
  [∀ i, Enc.Injective (κ i)] [∀ i, Enumeration (r i)] [∀ i, Enc (r i)] [∀ i, Enc.Injective (r i)]
  {table : ∀ i, Fin (n i) → Matrix (Fin (n i)) (Fin (n i)) ℤ} (ht : Poly Γ table)

private theorem pbd_dim {H : ∀ i, Matrix (Fin (u i)) (Fin (u i)) (Fin (n i) → ℚ)} (hH : Poly Γ H) :
    PBd Γ fun i => u i * n i := hH.leafCount.of_le fun i => mul_le_leafCount (H i)

private theorem poly_copies (hu : PolyEnum Γ fun i => Fin (u i)) {X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    (hX : Poly Γ X) : Poly Γ fun i => copies (u i) _ (X i) :=
  .kronecker (.const 1) hu hX.enum_of_matrix ((Poly.const 1).matrix_one hu) hX

include ht

private theorem poly_ratM {k : ∀ i, Fin (n i)} (hk : Poly Γ k) : Poly Γ fun i => ratM (table i (k i)) := by poly

private derive_poly mulBy

section
variable {g : ∀ i, κ i → Fin (u i) × Fin (n i) → ℚ} (hu : PolyEnum Γ fun i => Fin (u i))
include hu

private theorem poly_genLattice (hg : Poly Γ g) : Poly Γ fun i => genLattice (table i) (g i) :=
  have hn := ht.enum_of_fun
  .zspan_range (.pi_zero (hu.prod hn) (.const 0))
    (.lam (hn.prod hg.enum_of_fun) ((Poly.const 1).mulVec (poly_copies hu.weaken (poly_ratM ht.weaken Poly.var₁))
      (hg.weaken.app Poly.var₂)))

variable (hd : PBd Γ fun i => u i * n i) (hg : Poly Γ g)
include hd hg

omit ht hu hg [∀ i, Enumeration (κ i)] [∀ i, Enc.Injective (κ i)] [∀ i, Enc (κ i)] in
private theorem pbd_rank : PBd Γ fun i => finrank ℤ (genLattice (table i) (g i)) :=
  hd.of_le fun _ => (finrank_le_qdim _).trans_eq (by simp [QCoord.dim, Enumeration.card_eq])

omit hu [∀ i, Enc.Injective (κ i)] in
private theorem low_genBasis : Low Γ fun i => genBasis (table i) (g i) :=
  ⟨_, by poly, fun i => ht_genBasis (table i) (g i)⟩

omit hu [∀ i, Enc.Injective (κ i)] in
private theorem low_genCoords : Low Γ fun i => genCoords (table i) (g i) :=
  have low := low_genBasis ht hd hg
  have rank : PBd Γ fun i => Fintype.card (Fin (finrank ℤ (genLattice (table i) (g i)))) :=
    (pbd_rank hd).of_le fun _ => (Fintype.card_fin _).le
  ((low.transpose.mul low (hd.of_le (by simp))).inv rank).mul low.transpose rank

/-- The lattice, its basis and the coordinates are computed in turn. -/
private theorem poly_genBasis_genCoords : Poly Γ fun i => (genBasis (table i) (g i), genCoords (table i) (g i)) := by
  have hι := hu.prod ht.enum_of_fun
  have low := low_genBasis ht hd hg
  obtain ⟨_, height, coords⟩ := low_genCoords ht hd hg
  have hL := poly_genLattice ht hu hg
  refine hL.share ?_
  keep hL
  have rank : PolyU Γ fun i => finrank ℤ (genLattice (table i) (g i)) :=
    (hL.enum_zrank (.pi_zero hι (.const 0))).un.resize (pbd_rank hd).leafCount_un
  have hr := PolyEnum.fin rank
  have hB : Poly Γ fun i => genBasis (table i) (g i) :=
    low.resize (.const 1) hι hr (.transpose hι hL.zBasis.matrix_of)
  refine hB.share ?_
  keep hB
  have gram := (Poly.const 1).matrix_mul hr (.transpose hr hB) hB
  exact hB.mk (.resize_ht (.const 1) hr hι height coords
    ((Poly.const 1).matrix_mul hι gram.matrix_inv (.transpose hr hB)))

end

/-- Remark 39.9: the data are computed in polynomial time from the basis and the matrix of the coordinates. -/
theorem poly_cmDataOf {bar : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ}
    {H : ∀ i, Matrix (Fin (u i)) (Fin (u i)) (Fin (n i) → ℚ)} {m : Γ.ι → ℕ}
    {B : ∀ i, Matrix (Fin (u i) × Fin (n i)) (Fin (m i)) ℚ} {T : ∀ i, Matrix (Fin (m i)) (Fin (u i) × Fin (n i)) ℚ}
    (hb : Poly Γ bar) (hH : Poly Γ H) (hB : Poly Γ B) (hT : Poly Γ T) (hm : PBd Γ m) (lowB : Low Γ B)
    (lowT : Low Γ T) : Poly Γ fun i => cmDataOf (table i) (bar i) (H i) (B i) (T i) := by
  have entries : Poly Γ fun i => (H i).map (mulBy (table i)) := hH.matrix_map (mulBy.poly ht.weaken .var)
  have conjugates : Poly Γ fun i k => mulBy (table i) fun l => bar i l k :=
    .lam ht.enum_of_fun (mulBy.poly ht.weaken (hb.matrix_intCast.weaken.col .var))
  have hn := ht.enum_of_fun
  have hu := hH.enum_of_matrix
  have hι := hu.prod hn
  have dim : PBd Γ fun i => Fintype.card (Fin (u i) × Fin (n i)) := (pbd_dim hH).of_le (by simp)
  have rank : PolyU Γ m := hT.enum_of_matrix.un.resize hm.leafCount_un
  have hr := PolyEnum.fin rank
  have hS : Poly Γ fun i => traceGram (table i) (bar i) (H i) := .matrix_ext hι hι ((Poly.const 1).trace
    ((Poly.const 1).matrix_mul hn.weaken ((Poly.const 1).matrix_mul hn.weaken
      (poly_ratM ht.weaken Poly.var₁.snd)
      (entries.weaken.mapp Poly.var₁.fst Poly.var₂.fst)) (conjugates.weaken.app Poly.var₂.snd)))
  have lowS : Low Γ fun i => traceGram (table i) (bar i) (H i) := ⟨_, by poly, fun i => ht_traceGram ..⟩
  have form := ((lowB.transpose.mul lowS dim).mul lowB dim).resize (.const 1) hr hr
    ((Poly.const 1).matrix_mul hr ((Poly.const 1).matrix_mul hι (.transpose hr hB) hS) hB)
  have lowM : Low (Γ.all fun i => Fin (n i)) fun p => copies (u p.1) _ (ratM (table p.1 p.2.1)) :=
    ⟨_, ht.leafCount.weaken, fun p => (htOn_copies (table p.1)).ht fun j k => ⟨_, j, k, rfl⟩⟩
  have action := (((lowT.le Ctx.Le.refl.ext).mul lowM dim.weaken).mul (lowB.le Ctx.Le.refl.ext) dim.weaken).resize
    (.const 1) hr.weaken hr.weaken ((Poly.const 1).matrix_mul hr.weaken
      ((Poly.const 1).matrix_mul hι.weaken hT.weaken (poly_copies hu.weaken (poly_ratM ht.weaken .var))) hB.weaken)
  exact (hn.un.mk (ht.mk (hb.mk (rank.mk ((form.matrix_map Poly.var.rat_num).mk
    (.lam hn (action.matrix_map Poly.var.rat_num))))))).of_enc fun _ => rfl

/-- Remark 39.9, last sentence, for a module that is given by a pseudo-basis: generators, the input of `moduleLip`, are
computed from it in polynomial time. -/
theorem poly_pseudoGens (hu : PolyU Γ u) {a : ∀ i, r i → κ i → Fin (n i) → ℚ} {e : ∀ i, r i → Fin (u i) × Fin (n i) → ℚ}
    (hκ : PolyEnum Γ κ) (ha : Poly Γ a) (he : Poly Γ e) : Poly Γ fun i => pseudoGens (table i) (a i) (e i) := by
  poly [mulBy.poly, poly_copies, pseudoGens]

end

/-! ## Modules over the ring of integers of a CM field -/

variable {K : Type} [Field K] [NumberField K] [IsCMField K]

/-- `h(x, y) = ∑ x_i H_ij ȳ_j` -/
@[expose] noncomputable def hermK (H : Matrix (Fin u) (Fin u) K) (x y : Fin u → K) : K :=
  ∑ i, ∑ j, x i * H i j * IsCMField.complexConj K (y j)

/-- Complex conjugation on `A`. -/
noncomputable abbrev conjInt (K : Type) [Field K] [NumberField K] [IsCMField K] : 𝓞 K ≃+* 𝓞 K :=
  (IsCMField.ringOfIntegersComplexConj K).toRingEquiv

/-- A solution of the module lattice isomorphism problem for `(M, h)` and `A^v` with the form `∑ x_i ȳ_i`. -/
@[expose]
def IsModuleIso (H : Matrix (Fin u) (Fin u) K) (M : Submodule (𝓞 K) (Fin u → K)) (e : M ≃ₗ[𝓞 K] (Fin v → 𝓞 K)) : Prop :=
  ∀ x y : M, ∑ i, (e x i : K) * IsCMField.complexConj K (e y i) = hermK H x y

/-- `Tr h` has integer values on `M`. -/
@[expose] def IsTraceInt (H : Matrix (Fin u) (Fin u) K) (M : Submodule (𝓞 K) (Fin u → K)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∃ z : ℤ, Algebra.trace ℚ K (hermK H x y) = z

variable (b : Basis (Fin n) ℤ (𝓞 K)) (H : Matrix (Fin u) (Fin u) K) (g : κ → Fin u → K)

/-- `b` as a basis of `K` over `ℚ`. -/
@[expose] noncomputable def fieldBasis : Basis (Fin n) ℚ K := b.localizationLocalization ℚ (nonZeroDivisors ℤ) K

/-- The coordinates of a vector. -/
@[expose] noncomputable def vecCoord : (Fin u → K) ≃ₗ[ℚ] (Fin u × Fin n → ℚ) :=
  .piCongrRight (fun _ => (fieldBasis b).equivFun) ≪≫ₗ (LinearEquiv.curry ℚ ℚ _ _).symm

/-- The data of the module with the generators `g` and the form with the matrix `H`. -/
noncomputable abbrev moduleData : CMData :=
  cmDataOf (LS.tab b) (LS.conjM (conjInt K) b) (H.map (fieldBasis b).equivFun)
    (genBasis (LS.tab b) fun j => vecCoord b (g j)) (genCoords (LS.tab b) fun j => vecCoord b (g j))

/-- The coordinates of `x` in the basis of `Λ`. -/
@[expose] noncomputable def moduleCoord : span (𝓞 K) (Set.range g) →+ Fin (moduleData b H g).m → ℚ :=
  ((genCoords (LS.tab b) fun j => vecCoord b (g j)).mulVecLin ∘ₗ (vecCoord b).toLinearMap).toAddMonoidHom.comp
    (span ..).subtype.toAddMonoidHom

variable {b H g}

section
omit [IsCMField K]

theorem fieldBasis_apply (k) : fieldBasis b k = b k := b.localizationLocalization_apply ..

theorem repr_int (a : 𝓞 K) (k) : (fieldBasis b).repr a k = b.repr a k :=
  b.localizationLocalization_repr_algebraMap ..

private theorem vecCoord_apply (x : Fin u → K) (p) : vecCoord b x p = (fieldBasis b).repr (x p.1) p.2 := rfl

private theorem leftMul_int (a : 𝓞 K) : Algebra.leftMulMatrix (fieldBasis b) a = regular b a := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, fieldBasis_apply, ← map_mul (algebraMap _ K)]
  exact (repr_int ..).trans (congrArg _ (Algebra.leftMulMatrix_eq_repr_mul ..).symm)

private theorem mulBy_eq (c : K) :
    mulBy (LS.tab b) ((fieldBasis b).equivFun c) = Algebra.leftMulMatrix (fieldBasis b) c := by
  conv_rhs => rw [← (fieldBasis b).sum_repr c]
  simp only [map_sum, map_smul, fieldBasis_apply, leftMul_int]
  rfl

private theorem vecCoord_smul (c : K) (x : Fin u → K) :
    vecCoord b (c • x) = copies u _ (Algebra.leftMulMatrix (fieldBasis b) c) *ᵥ vecCoord b x := funext fun p =>
  (congrFun ((copies_mulVec _ (vecCoord b x) p.1).trans (Algebra.leftMulMatrix_mulVec_repr (fieldBasis b) c (x p.1)))
    p.2).symm

private theorem vecCoord_int_smul (a : 𝓞 K) (x : Fin u → K) :
    vecCoord b (a • x) = copies u _ (regular b a) *ᵥ vecCoord b x := leftMul_int (b := b) a ▸ vecCoord_smul (a : K) x

end

private theorem bilin_traceGram (x y : Fin u → K) :
    (traceGram (LS.tab b) (LS.conjM (conjInt K) b) (H.map (fieldBasis b).equivFun)).bilin
      (vecCoord b x) (vecCoord b y) = Algebra.trace ℚ K (hermK H x y) := by
  have e (p q : Fin u × Fin n) :
      traceGram (LS.tab b) (LS.conjM (conjInt K) b) (H.map (fieldBasis b).equivFun) p q =
      Algebra.trace ℚ K (fieldBasis b p.2 * H p.1 q.1 * IsCMField.complexConj K (fieldBasis b q.2)) := by
    rw [Algebra.trace_eq_matrix_trace (fieldBasis b), map_mul, map_mul, ← mulBy_eq (H _ _),
      ← mulBy_eq (IsCMField.complexConj K _), fieldBasis_apply, fieldBasis_apply, leftMul_int,
      ← IsCMField.coe_ringOfIntegersComplexConj]
    exact congrArg (fun c => (regular b (b p.2) * mulBy (LS.tab b) _ * mulBy (LS.tab b) c).trace)
      (funext (repr_int (conjInt K (b q.2)))).symm
  have s (z : K) := ((fieldBasis b).sum_repr z).symm
  simp only [bilin_apply, dotProduct, mulVec, e, hermK, Fintype.sum_prod_type, vecCoord_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
  conv_rhs => rw [s (x i), s (y j)]
  simp only [map_sum, map_rat_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

/-- The case of a submodule of `K^u` with the standard form. -/
theorem hermK_one (x y : Fin u → K) : hermK 1 x y = ∑ i, x i * IsCMField.complexConj K (y i) := by
  simp [hermK, one_apply]

omit [IsCMField K] in
/-- Remark 39.9, last sentence: the generators for a pseudo-basis `(𝔞_i, e_i)` generate `∑ 𝔞_i e_i`. -/
theorem span_pseudoGens {r : Type} (a : r → κ → K) (e : r → Fin u → K) :
    (pseudoGens (LS.tab b) (fun i j => (fieldBasis b).equivFun (a i j)) fun i => vecCoord b (e i)) =
      (fun p => vecCoord b (a p.1 p.2 • e p.1)) ∧
    span (𝓞 K) (Set.range fun p : r × κ => a p.1 p.2 • e p.1) =
      ⨆ i, (span (𝓞 K) (Set.range (a i))).map ((LinearMap.toSpanSingleton K _ (e i)).restrictScalars (𝓞 K)) := by
  refine ⟨funext fun p => by rw [vecCoord_smul, ← mulBy_eq, pseudoGens], ?_⟩
  simp only [Submodule.map_span, ← span_iUnion]
  exact congrArg _ (Set.ext fun _ => by simp)

omit [IsCMField K] in
private theorem range_gens : (Set.range fun p : Fin n × κ => copies u _ (ratM (LS.tab b p.1)) *ᵥ vecCoord b (g p.2)) =
    vecCoord b '' (Set.range b • Set.range g) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨_, ⟨p.1, rfl⟩, _, ⟨p.2, rfl⟩, rfl⟩, vecCoord_int_smul ..⟩
  · rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(k, j), (vecCoord_int_smul ..).symm⟩

omit [IsCMField K] in
/-- `Λ` is `M`. -/
theorem vecCoord_mem_genLattice {x : Fin u → K} :
    vecCoord b x ∈ genLattice (LS.tab b) (fun j => vecCoord b (g j)) ↔ x ∈ span (𝓞 K) (Set.range g) := by
  rw [genLattice, range_gens, ← restrictScalars_mem ℤ _ x, ← span_smul_of_span_eq_top b.span_eq]
  exact Submodule.apply_mem_span_image_iff_mem_span (f := (vecCoord b).toLinearMap.restrictScalars ℤ)
    (vecCoord b).injective

omit [IsCMField K] in
private theorem intCoord_eq (w : Fin v → 𝓞 K) : vecCoord b (fun i => (w i : K)) = intCoord b w :=
  funext fun _ => repr_int ..

private theorem cast_trace (w w' : Fin v → 𝓞 K) : ((∑ i, Algebra.trace ℤ _ (w i * conjInt K (w' i)) : ℤ) : ℚ) =
    Algebra.trace ℚ K (∑ i, (w i : K) * IsCMField.complexConj K (w' i)) :=
  (bilin_intCoord (b := finBasis ℤ _) w w').symm.trans (bilin_copies_traceForm _ w w')

theorem IsModuleIso.isTraceInt {M : Submodule (𝓞 K) (Fin u → K)} {e : M ≃ₗ[𝓞 K] (Fin v → 𝓞 K)}
    (he : IsModuleIso H M e) : IsTraceInt H M :=
  fun x hx y hy => ⟨_, (congrArg _ (he ⟨x, hx⟩ ⟨y, hy⟩).symm).trans (cast_trace ..).symm⟩

/-- `h(·, y)` -/
private noncomputable def hermLin (H : Matrix (Fin u) (Fin u) K) (y : Fin u → K) : (Fin u → K) →ₗ[𝓞 K] K where
  toFun x := hermK H x y
  map_add' _ _ := by simp [hermK, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [hermK, Finset.smul_sum]

/-- The isomorphisms that preserve `Tr h` are those that preserve `h`. -/
private theorem exists_isIsoOnto_iff {ι : Type} [Fintype ι] {M : Submodule (𝓞 K) (Fin u → K)} {c : M →+ ι → ℚ}
    {S : Matrix ι ι ℚ} (form : ∀ x y : M, S.bilin (c x) (c y) = Algebra.trace ℚ K (hermK H x y))
    {p : (M → Fin v → 𝓞 K) → Prop} :
    (∃ e, IsIsoOnto (conjInt K) S (· • ·) c e ∧ p e) ↔ ∃ e : M ≃ₗ[𝓞 K] (Fin v → 𝓞 K), IsModuleIso H M e ∧ p e := by
  refine ⟨fun ⟨e, ⟨bij, additive, lin, tr⟩, he⟩ => ?_,
    fun ⟨e, iso, he⟩ => ⟨e, ⟨e.bijective, e.map_add, e.map_smul, fun x y => by rw [cast_trace, iso, form]⟩, he⟩⟩
  let F : M →ₗ[𝓞 K] Fin v → 𝓞 K := ⟨⟨e, additive⟩, lin⟩
  let j : (Fin v → 𝓞 K) →ₗ[𝓞 K] Fin v → K := (Algebra.linearMap _ K).compLeft _
  exact ⟨.ofBijective F bij, fun x y => (hermK_one ..).symm.trans (eq_of_trace_eq
    (h := fun y : M => hermLin H y ∘ₗ M.subtype) (h' := fun w => hermLin 1 (j w) ∘ₗ j) F (fun x y =>
      (congrArg _ (hermK_one ..)).trans ((cast_trace ..).symm.trans ((tr x y).trans (form x y)))) x y), he⟩

variable [Finite κ] (full : span K (Set.range g) = ⊤)

local notation "Λ" => genLattice (LS.tab b) fun j => vecCoord b (g j)
local notation "ρ" => RingHom.comp (copies u _) (regular b)

omit [IsCMField K] [Finite κ] in
private theorem exists_mem {y} (hy : y ∈ Λ) : ∃ x : span (𝓞 K) (Set.range g), vecCoord b x = y :=
  have ⟨x, e⟩ := (vecCoord b).surjective y
  ⟨⟨x, vecCoord_mem_genLattice.1 (e ▸ hy)⟩, e⟩

omit [IsCMField K] in
private theorem inBasis :
    InBasis ρ Λ (genBasis (LS.tab b) fun j => vecCoord b (g j)) (genCoords (LS.tab b) fun j => vecCoord b (g j)) := by
  have sub : IsSub ρ Λ := fun a y hy => by
    obtain ⟨x, rfl⟩ := exists_mem hy
    exact vecCoord_int_smul (b := b) a x.1 ▸ vecCoord_mem_genLattice.2 (smul_mem _ a x.2)
  simpa only [Matrix.mul_one] using! inBasis_zBasis .one (fg_span (Set.finite_range _)) sub rfl

omit [Finite κ] in
private theorem moduleCoord_apply (x) :
    moduleCoord b H g x = genCoords (LS.tab b) (fun j => vecCoord b (g j)) *ᵥ vecCoord b x := rfl

private theorem basis_mulVec (x) :
    genBasis (LS.tab b) (fun j => vecCoord b (g j)) *ᵥ moduleCoord b H g x = vecCoord b x :=
  (inBasis.back (vecCoord_mem_genLattice.2 x.2)).2

private theorem coords : Coords inBasis.action (· • ·) (moduleCoord b H g) := by
  refine ⟨fun x y same => Subtype.ext ((vecCoord b).injective ?_), ⟨fun hy => ?_, ?_⟩, fun a x => ?_⟩
  · rw [← basis_mulVec (H := H), same, basis_mulVec]
  · obtain ⟨x, hx⟩ := exists_mem (inBasis.onto.le (mulVec_mem_act hy))
    exact ⟨x, by rw [moduleCoord_apply, hx, mulVec_mulVec, inBasis.inv, one_mulVec]⟩
  · rintro ⟨x, rfl⟩
    exact (inBasis.back (vecCoord_mem_genLattice.2 x.2)).1
  · rw [moduleCoord_apply (a • x), Submodule.coe_smul, vecCoord_int_smul, ← basis_mulVec (H := H) x, mulVec_mulVec,
      mulVec_mulVec]
    rfl

include full

omit [IsCMField K] in
private theorem isLattice : Submodule.IsLattice ℚ Λ := by
  refine ⟨fg_span (Set.finite_range _), eq_top_iff'.2 ((vecCoord b).surjective.forall.2 fun x => ?_)⟩
  have := mem_map_of_mem (f := (vecCoord b).toLinearMap)
    ((span_smul_of_span_eq_top (fieldBasis b).span_eq _).ge (full.ge (mem_top (x := x))))
  rw [Submodule.map_span] at this
  refine span_mono ?_ this
  rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, rfl⟩
  exact vecCoord_mem_genLattice.2 (fieldBasis_apply (b := b) k ▸ smul_mem _ (b k) (subset_span ⟨j, rfl⟩))

theorem moduleData_m : (moduleData b H g).m = u * n := by
  have := isLattice (b := b) full
  simpa using! square_of_invertible _ _ inBasis.inv (ext_of_lattice (L := Λ) fun y hy => by
    rw [← mulVec_mulVec, (inBasis.back hy).2, one_mulVec])

theorem moduleData_u (ε : ℚ) : (CMQuery.mk (moduleData b H g) ε).u = u :=
  Nat.div_eq_of_eq_mul_left (Fin.pos_iff_nonempty.2 b.index_nonempty) (moduleData_m full)

variable (pos : ∀ ψ : K →+* ℂ, (H.map ψ).PosDef)
include pos

variable (int : IsTraceInt H (span (𝓞 K) (Set.range g)))
include int

private theorem isALattice :
    IsALattice (conjInt K) (traceGram (LS.tab b) (LS.conjM (conjInt K) b) (H.map (fieldBasis b).equivFun)) Λ ρ := by
  have ψc := IsCMField.complexEmbedding_complexConj K
  have tr (z : K) : ((Algebra.trace ℚ K z : ℚ) : ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ z := trace_eq_sum_embeddings ℂ (K := ℚ)
  have e (ψ : K →+* ℂ) (x y) : ψ (hermK H x y) = star (star (ψ ∘ x)) ⬝ᵥ H.map ψ *ᵥ star (ψ ∘ y) := by
    simp [hermK, dotProduct, mulVec, ψc, Finset.mul_sum, mul_assoc]
  refine ⟨posDef_iff_quad.2 ⟨ext_bilin fun x _ y _ => ?_, fun x hx => ?_⟩, isLattice full,
    fun y hy => Pair.mem_sharp.2 fun x hx => ?_, inBasis.sub, fun a x y => ?_⟩
  · obtain ⟨x, rfl⟩ := (vecCoord b).surjective x
    obtain ⟨y, rfl⟩ := (vecCoord b).surjective y
    rw [bilin_apply, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, ← bilin_apply, bilin_traceGram,
      bilin_traceGram,
      ← Rat.cast_inj (α := ℂ), ← map_ratCast (starRingEnd ℂ), tr, tr, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ((congrArg _ (e σ y x)).trans ?_).trans (e σ x y).symm
    rw [starRingEnd_apply, ← star_dotProduct, star_star, star_mulVec, (pos σ).1.eq, ← dotProduct_mulVec, star_star]
  · obtain ⟨x, rfl⟩ := (vecCoord b).surjective x
    rw [← bilin_self, bilin_traceGram, ← Rat.cast_pos (K := ℝ), ← Complex.zero_lt_real, Complex.ofReal_ratCast, tr]
    refine Finset.sum_pos (fun σ _ => ((pos σ).dotProduct_mulVec_pos fun e => hx ?_).trans_eq (e σ x x).symm)
      ⟨IsAlgClosed.lift, Finset.mem_univ _⟩
    exact (vecCoord b).map_eq_zero_iff.2 (funext fun i => by simpa using congrFun e i)
  · obtain ⟨x, rfl⟩ := exists_mem hx
    obtain ⟨y, rfl⟩ := exists_mem hy
    rw [bilin_traceGram]
    exact int _ y.2 _ x.2
  · obtain ⟨x, rfl⟩ := (vecCoord b).surjective x
    obtain ⟨y, rfl⟩ := (vecCoord b).surjective y
    simp [← vecCoord_int_smul, bilin_traceGram, hermK, Algebra.smul_def, mul_comm, mul_left_comm, mul_assoc]

/-- Remark 39.9: the data describe `M` with the form `Tr h`, as an `A`-lattice. -/
private theorem gives_moduleData : (moduleData b H g).Gives (conjInt K) b inBasis.action ∧ ∀ x y,
    (ratM (moduleData b H g).G).bilin (moduleCoord b H g x) (moduleCoord b H g y) =
      Algebra.trace ℚ K (hermK H x y) := by
  have order := (isCMOrder_ringOfIntegers K).1
  rw [← RingOfIntegers.rank, finrank_eq_card_basis b, Fintype.card_fin] at order
  obtain ⟨gram, gives⟩ := (inBasis.isALattice (isALattice full pos int) le_rfl).gives order (table := LS.tab b)
    (conj := LS.conjM (conjInt K) b) (fun _ => rfl) (fun k => (b.sum_repr _).symm) fun _ => rfl
  refine ⟨gives, fun x y => ?_⟩
  rw [show ratM _ = _ from gram]
  refine (sesq_mulVec (.id ℚ) _ (genBasis _ _) ..).symm.trans ?_
  rw [basis_mulVec, basis_mulVec, bilin_traceGram]

/-- Remark 39.9: the isomorphisms of `Λ` onto `A^v` are the isometries of `(M, h)` onto `A^v`. -/
private theorem isStdIso_iff (φ : Matrix (Fin v × Fin n) (Fin (moduleData b H g).m) ℚ) :
    IsStdIso (conjInt K) b v (ratM (moduleData b H g).G) (integerVectors _) inBasis.action φ ↔
      ∃ e : span (𝓞 K) (Set.range g) ≃ₗ[𝓞 K] (Fin v → 𝓞 K), IsModuleIso H _ e ∧
        ∀ x, vecCoord b (fun i => (e x i : K)) = φ *ᵥ moduleCoord b H g x := by
  obtain ⟨gives, form⟩ := gives_moduleData (b := b) full pos int
  simp only [intCoord_eq]
  exact ((coords (H := H)).iso_iff gives.lattice.posDef).trans (exists_isIsoOnto_iff form)

omit int

variable {ε : ℚ}

/-- Remark 39.9: the promise of Corollary 39.8 is that of the module lattice isomorphism problem. -/
theorem valid_moduleData_iff (hε : SmallEps ε) (hu : 1 ≤ u) :
    IsTraceInt H (span (𝓞 K) (Set.range g)) ∧ standardTask.Valid ⟨moduleData b H g, ε⟩ ↔
      ∃ e : span (𝓞 K) (Set.range g) ≃ₗ[𝓞 K] (Fin u → 𝓞 K), IsModuleIso H _ e := by
  have eu := moduleData_u (b := b) (H := H) full ε
  refine ⟨fun ⟨int, _, _, A, _, bar, b', _, hG', _, φ, hφ⟩ => ?_, fun ⟨e, he⟩ => ⟨he.isTraceInt, hε, eu.symm ▸ hu, ?_⟩⟩
  · obtain ⟨e, he, -⟩ := (isStdIso_iff full pos int φ).1 (hG'.isStdIso (gives_moduleData full pos int).1 hφ)
    generalize CMQuery.u _ = v at e he eu
    exact ⟨eu ▸ e, by subst eu; exact he⟩
  · obtain ⟨gives, form⟩ := gives_moduleData (b := b) full pos he.isTraceInt
    obtain ⟨e, iso, -⟩ := (exists_isIsoOnto_iff form (p := fun _ => True)).2 ⟨e, he, trivial⟩
    refine ⟨_, _, _, b, _, gives, (isCMOrder_ringOfIntegers K).2, ?_⟩
    rw [eu]
    exact coords.exists_isStdIso gives.lattice.posDef iso

/-- Remark 39.9: a good answer is a solution of the module lattice isomorphism problem. -/
theorem exists_isModuleIso_of_good (int : IsTraceInt H (span (𝓞 K) (Set.range g))) {φ}
    (hφ : standardTask.Good ⟨moduleData b H g, ε⟩ φ) :
    ∃ e : span (𝓞 K) (Set.range g) ≃ₗ[𝓞 K] (Fin (CMQuery.mk (moduleData b H g) ε).u → 𝓞 K), IsModuleIso H _ e ∧
      ∀ x, vecCoord b (fun i => (e x i : K)) = φ *ᵥ moduleCoord b H g x :=
  (isStdIso_iff full pos int φ).1 (hφ _ _ b _ (gives_moduleData full pos int).1)

omit full pos

/-! ## The algorithm -/

attribute [fields] encModuleQuery encPseudoBasis

/-- These are the data of a full module with the generators `g` and a positive definite form with the matrix `H`. -/
structure ModuleQuery.Gives (q : ModuleQuery) (b : Basis (Fin q.n) ℤ (𝓞 K)) (H : Matrix (Fin q.u) (Fin q.u) K)
    (g : Fin q.k → Fin q.u → K) : Prop where
  table : q.table = LS.tab b
  bar : q.bar = LS.conjM (conjInt K) b
  form : q.H = H.map (fieldBasis b).equivFun
  gens : q.g = fun j => vecCoord b (g j)
  full : span K (Set.range g) = ⊤
  pos : ∀ ψ : K →+* ℂ, (H.map ψ).PosDef

/-- Remark 39.9, last sentence: the data are the Gram matrix of `Tr h` and the matrices of the action. -/
theorem ModuleQuery.Gives.exists_coords {q : ModuleQuery} {b : Basis (Fin q.n) ℤ (𝓞 K)} {H g} (h : q.Gives b H g)
    (int : IsTraceInt H (span (𝓞 K) (Set.range g))) :
    ∃ c : span (𝓞 K) (Set.range g) →+ Fin q.call.m → ℚ, Function.Injective c ∧
      (∀ y, y ∈ integerVectors _ ↔ ∃ x, c x = y) ∧
      (∀ x y, (ratM q.call.G).bilin (c x) (c y) = Algebra.trace ℚ K (hermK H x y)) ∧
      ∀ k x, ratM (q.call.mul k) *ᵥ c x = c (b k • x) := by
  obtain ⟨n, u, k, table, bar, H', g', ε⟩ := q
  obtain ⟨e₁, e₂, e₃, e₄, full, pos⟩ := h
  dsimp only at b H g
  obtain ⟨rfl, rfl, rfl, rfl⟩ : table = LS.tab b ∧ bar = (moduleData b H g).bar ∧
    H' = H.map (fieldBasis b).equivFun ∧ g' = fun j => vecCoord b (g j) := ⟨e₁, e₂, e₃, e₄⟩
  obtain ⟨gives, form⟩ := gives_moduleData (b := b) full pos int
  exact ⟨moduleCoord b H g, coords.inj, fun _ => coords.mem, form, fun k x => gives.mul k ▸ coords.smul (b k) x⟩

/-- The module lattice isomorphism problem for `A^u` with the standard form. -/
@[expose] def moduleTask : Task moduleSig where
  Valid q := SmallEps q.ε ∧ 1 ≤ q.u ∧ ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsCMField K)
    (b : Basis _ ℤ (𝓞 K)) (H : _) (g : _), q.Gives b H g ∧
      ∃ e : span (𝓞 K) (Set.range g) ≃ₗ[𝓞 K] (Fin q.u → 𝓞 K), IsModuleIso H _ e
  Ok _ _ := True
  Good q Y := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (b : Basis _ ℤ (𝓞 K)) H g, q.Gives b H g →
    IsTraceInt H (span (𝓞 K) (Set.range g)) →
    ∃ e : span (𝓞 K) (Set.range g) ≃ₗ[𝓞 K] (Fin q.call.u → 𝓞 K), IsModuleIso H _ e ∧
      ∀ j, vecCoord b (fun i => (e ⟨g j, subset_span ⟨j, rfl⟩⟩ i : K)) = Y.col j
  eps q := q.ε

theorem valid_call {q : ModuleQuery} (h : moduleTask.Valid q) :
    standardTask.Valid q.call ∧ q.call.u = q.u ∧ q.call.m = q.u * q.n := by
  obtain ⟨n, u, k, table, bar, H', g', ε⟩ := q
  dsimp only [moduleTask] at h
  obtain ⟨hε, hu, K, _, _, _, b, H, g, ⟨e₁, e₂, e₃, e₄, full, pos⟩, iso⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ : table = LS.tab b ∧ bar = (moduleData b H g).bar ∧
    H' = H.map (fieldBasis b).equivFun ∧ g' = fun j => vecCoord b (g j) := ⟨e₁, e₂, e₃, e₄⟩
  exact ⟨((valid_moduleData_iff full pos hε hu).2 iso).2, moduleData_u full ε, moduleData_m full⟩

private theorem good_moduleLip {q : ModuleQuery} {φ} (good : standardTask.Good q.call φ) :
    moduleTask.Good q (φ * (genCoords q.table q.g * (of q.g)ᵀ)) := by
  obtain ⟨n, u, k, table, bar, H', g', ε⟩ := q
  dsimp only [moduleTask]
  rintro K _ _ _ b H g ⟨e₁, e₂, e₃, e₄, full, pos⟩ int
  obtain ⟨rfl, rfl, rfl, rfl⟩ : table = LS.tab b ∧ bar = (moduleData b H g).bar ∧
    H' = H.map (fieldBasis b).equivFun ∧ g' = fun j => vecCoord b (g j) := ⟨e₁, e₂, e₃, e₄⟩
  obtain ⟨e, iso, image⟩ := exists_isModuleIso_of_good full pos int good
  exact ⟨e, iso, fun j => image _⟩

section
variable {Γ : Ctx} {q : Γ.ι → ModuleQuery} (hq : Poly Γ q)
include hq

private theorem poly_frame : Poly Γ fun i => genFrame (q i).table (q i).g :=
  have form := ModuleQuery.poly_H hq
  poly_genBasis_genCoords (ModuleQuery.poly_table hq) form.enum_of_matrix (pbd_dim form) (ModuleQuery.poly_g hq)

private theorem poly_call (frame : Poly Γ fun i => genFrame (q i).table (q i).g) : Poly Γ fun i => (q i).call :=
  have table := ModuleQuery.poly_table hq
  have form := ModuleQuery.poly_H hq
  have gens := ModuleQuery.poly_g hq
  have basis := frame.congr fun _ => genFrame_eq ..
  ((poly_cmDataOf table (ModuleQuery.poly_bar hq) form basis.fst basis.snd (pbd_rank (pbd_dim form))
    (low_genBasis table (pbd_dim form) gens) (low_genCoords table (pbd_dim form) gens)).mk
    (ModuleQuery.poly_ε hq)).of_enc fun _ => rfl

/-- Remark 39.9, last sentence: the conversion of the input takes polynomial time. -/
theorem brisk_convert : Brisk Γ (fun _ => ⊤) fun i => (q i).convert := by
  unfold ModuleQuery.convert
  keep frame := poly_frame hq
  exact .step _ (poly_call hq frame)

private theorem feas_moduleLip {c : ℕ} (valid : ∀ i, moduleTask.Valid (q i)) :
    Feas Γ (fun _ => standardTask.small c) fun i => moduleLip (q i) := by
  have gens := ModuleQuery.poly_g hq
  unfold moduleLip
  keep frame := poly_frame hq
  keep call := poly_call hq frame
  have coords := (frame.congr fun _ => genFrame_eq ..).snd
  exact .bind (Task.feas_ask call fun i => (valid_call (valid i)).1) (.step _ (by poly))

end

/-- Remark 39.9: the algorithm `t` of Corollary 39.8 solves the module lattice isomorphism problem for `A^u`, within the
same bounds. -/
theorem solves_moduleLip {t} (h : standardTask.Solves t (fun q => Iso.T 0 q.u q.m 1) fun q => Iso.T 0 1 q.m 1) :
    moduleTask.Solves (Alg.answeredBy (S₂ := moduleSig) moduleLip t) (fun q => Iso.T 0 q.u (q.u * q.n) 1)
      fun q => Iso.T 0 1 (q.u * q.n) 1 := by
  have output : moduleTask.Implements standardTask.ans standardTask.laws moduleLip :=
    ⟨fun _ _ _ _ => trivial, fun q v =>
    (Alg.prob_mono (t := Alg.ask (S := standardSig) q.call) fun _ _ => mt good_moduleLip).trans
      (standardTask.prob_ask (valid_call v).1)⟩
  refine .of_text h.served h.refines (fun _ _ _ => Task.ans_of_small) output
    (fun _ => feas_moduleLip (by exact poly_asked) (·.2)) (.const 1)
    (fun q => (Alg.events_ask ..).trans_eq Nat.cast_one.symm) (.const 1)
    (fun q => .step_bind <| .step_bind (.bind (.ask ?_) fun _ _ => .step)) fun _ v => v.1.lt_one
  obtain ⟨valid, copies, rank⟩ := valid_call q.2
  rw [Nat.cast_one, one_mul, one_mul, copies, rank]
  exact ⟨valid, le_rfl, le_rfl⟩

end QL.Eight
