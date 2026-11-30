/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Matrix.Det
public import Mathlib.LinearAlgebra.Matrix.Rank
public import QL.LinAlg.Field.KeepIndep
import QL.Data.Basic.Grow
public import QL.Data.Read.Decode
public import QL.LinAlg.Field.Pinv
public import QL.LinAlg.Field.BasisOf

/-! # Polynomial time: independence, rank, subspaces, linear systems -/

public section

namespace QL

open Matrix Module Submodule

instance {K ι : Type} [Field K] [IsFormallyReal K] [Enc K] [Enc.Injective K] [Fintype ι] [Enumeration ι] [Enc ι] :
    Enc.Injective (Submodule K (ι → K)) := ⟨fun _ _ h => by classical exact projOf_injective (Enc.Injective.inj h)⟩

private theorem ht_proj {R ι κ : Type} [CommRing R] [Enc R] [Height R] [Fintype ι] [Enumeration ι] [Enc ι] [Fintype κ]
    [DecidableEq κ] [Enumeration κ] [Enc κ] (A : Matrix κ ι R) (hr : Enumeration.card κ ≤ Enumeration.card ι) :
    Ht (8 * leafCount A) (Aᵀ * (A * Aᵀ).adjugate * A) := by
  have card_le : Fintype.card κ ≤ 2 ^ leafCount A := card_le_two_pow_leafCount A.row
  have adjugate : Ht (4 * leafCount A) (A * Aᵀ).adjugate :=
    (HtOn.gram_minors A hr).ht fun j k => ⟨_, .updateRow_single _ k j, adjugate_apply ..⟩
  exact (((Ht.of_leafCount A).transpose.mul_of_le adjugate card_le).mul_of_le (.of_leafCount A) card_le).mono (by omega)

variable {Γ : Ctx} {ι κ : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
  [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
  {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, Enc (K i)] [∀ i, IsFormallyReal (K i)] {v : ∀ i, κ i → ι i → K i}
  {A : ∀ i, Matrix (κ i) (ι i) (K i)} {x : ∀ i, ι i → K i} {W W' : ∀ i, Submodule (K i) (ι i → K i)}

open scoped PRing

namespace Poly

private theorem enum_mem {s : ∀ i, Finset (κ i)} (hκ : PolyEnum Γ κ) (hs : Poly Γ s) :
    PolyEnum Γ fun i => {j // j ∈ s i} := by
  classical
  exact .subtype hκ (finset_mem var hs.weaken)

@[poly] theorem projOf (hW : Poly Γ W) : Poly Γ fun i => projOf (W i) := hW

@[poly low] theorem _root_.QL.Low.projOf [∀ i, Height (K i)] (hW : Poly Γ W) : Low Γ fun i => QL.projOf (W i) :=
  .of_poly hW.projOf

theorem of_projOf {P : ∀ i, Matrix (ι i) (ι i) (K i)} (hP : Poly Γ P) (h : ∀ i, QL.projOf (W i) = P i) : Poly Γ W :=
  hP.of_enc fun i => h i ▸ rfl

variable [PField K] (h1 : Poly Γ fun i => (1 : K i))
include h1

/-! ## Families of vectors -/

/-- Independence, from a bound for the height of the Gram matrix. -/
private theorem linearIndependent_of [∀ i, Fintype (κ i)] [∀ i, Height (K i)] {g : Γ.ι → ℕ} (hκ : PolyEnum Γ κ)
    (hv : Poly Γ v) (hg : PBd Γ g) (gram : ∀ i, Ht (g i) (of (v i) * (of (v i))ᵀ)) :
    Poly Γ fun i => LinearIndependent (K i) (v i) := by
  classical
  exact ((det_of_ht h1 hκ (resize_ht h1 hκ hκ hg gram (mul_transpose h1 hv.matrix_of hκ)) hg gram).ring_eq
    h1.ring_zero).not.congr_iff fun _ => Matrix.det_mul_transpose_ne_zero

@[poly] theorem linearIndependent [∀ i, Fintype (κ i)] (hv : Poly Γ v) (hκ : Known hv.enum_of_fun := by poly) :
    Poly Γ fun i => LinearIndependent (K i) (v i) :=
  linearIndependent_of h1 hκ hv ((PBd.const 3).mul hv.leafCount) fun i => .mul_transpose (of (v i))

private theorem indepRows_of [∀ i, DecidableEq (κ i)] [∀ i, Height (K i)] {g : Γ.ι → ℕ} (hκ : PolyEnum Γ κ)
    (hv : Poly Γ v) (hg : PBd Γ g) (gram : ∀ i, Ht (g i) (of (v i) * (of (v i))ᵀ)) :
    Poly Γ fun i => indepRows (K i) (v i) := by
  classical
  have test {Δ : Ctx} {φ : Δ.ι → Γ.ι} (o : Δ.Le Γ φ) {s : ∀ j, Finset (κ (φ j))} (hs : Poly Δ s) :
      Poly Δ fun j => LinearIndepOn (K (φ j)) (v (φ j)) (s j) :=
    have chosen := enum_mem (hκ.le o) hs
    linearIndependent_of (v := fun j (k : s j) => v (φ j) k) (h1.le o) chosen ((hv.le o).restrict chosen) (hg.le o)
      fun j => (gram (φ j)).sub fun a c => ⟨a, c, rfl⟩
  refine list_toFinset (foldl hκ nil (ite' ?_ var.fst (var.fst.list_append (var.snd.cons nil)))
    ((Small.sublist hκ).mono fun i L ⟨u, _, split, state⟩ =>
      state ▸ split ▸ (keepIndep_sublist (l := u)).trans (List.sublist_append_left ..)))
  refine (((list_mem var.snd var.fst).or (test Ctx.Le.refl.ext
    (finset_insert var.snd var.fst.list_toFinset)).not)).congr_iff ?_
  rintro ⟨i, ⟨L, j⟩, u, -, -, rfl : L = keepIndep (K i) (v i) u⟩
  simp only [Finset.coe_insert, List.coe_toFinset, linearIndepOn_insert_iff, linearIndepOn_keepIndep, true_and]
  exact ⟨fun h => h.elim (subset_span ⟨j, ·, rfl⟩) fun h => (not_imp.1 h).1, fun h => (em _).imp_right fun new all =>
    new (all h)⟩

@[poly] theorem indepRows [∀ i, DecidableEq (κ i)] (hv : Poly Γ v) (hκ : Known hv.enum_of_fun := by poly) :
    Poly Γ fun i => indepRows (K i) (v i) :=
  indepRows_of h1 hκ hv ((PBd.const 3).mul hv.leafCount) fun i => .mul_transpose (of (v i))

/-- Ranks. -/
@[poly] theorem un_finrank_span (hv : Poly Γ v) (hκ : Known hv.enum_of_fun := by poly) :
    PolyU Γ fun i => finrank (K i) (span (K i) (Set.range (v i))) := by
  classical
  exact (indepRows h1 hv hκ).finset_card.congr fun _ => congrArg _ (card_indepRows _)

@[poly] theorem indepIdx [∀ i, DecidableEq (κ i)] (hv : Poly Γ v) (hκ : Known hv.enum_of_fun := by poly) :
    Poly Γ fun i => indepIdx (K i) (v i) := by
  have chosen := enum_mem hκ (indepRows h1 hv hκ)
  exact lam (.fin (un_finrank_span h1 hv hκ)) (val (enumEquiv chosen.weaken (fin_cast var)))

@[poly] theorem un_rank [∀ i, Fintype (κ i)] (hA : Poly Γ A) (hκ : Known hA.enum_of_matrix := by poly) :
    PolyU Γ fun i => (A i).rank :=
  (un_finrank_span h1 hA.rows hκ).congr fun _ => congrArg _ (rank_eq_finrank_span_row _).symm

/-! ## Subspaces -/

variable [∀ i, Enc.Injective (ι i)]

omit [∀ i, IsFormallyReal (K i)] [∀ i, Fintype (ι i)] in
/-- A multiple of a matrix, entry by entry: the sizes of the entries are bounded through the height. -/
private theorem smul_ht [∀ i, Height (K i)] {c : ∀ i, K i} {B : ∀ i, Matrix (ι i) (κ i) (K i)} {m : Γ.ι → ℕ}
    (hι : PolyEnum Γ ι) (hκ : PolyEnum Γ κ) (hc : Poly Γ c) (hB : Poly Γ B) (hm : PBd Γ m) (h : ∀ i, Ht (m i) (B i)) :
    Poly Γ fun i => c i • B i :=
  hc.share fun hc => (resize_ht h1 hι hκ hm h hB).weaken.share fun hB => matrix_ext hι.weaken⁺ hκ.weaken⁺
    (ring_mul hc.weaken.weaken (resize_htOn h1.weaken⁺ hm.weaken⁺ (fun _ => HtOn.mono (h _) fun _ e => ⟨_, _, e⟩)
      (hB.weaken.mapp var.fst var.snd)) h1.weaken.weaken.weaken)

omit [∀ i, IsFormallyReal (K i)] in
/-- The projector onto the span of independent rows, from bounds for the heights of the Gram matrix, of its minors
and of the numerator. -/
private theorem proj [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Height (K i)] {g d p : Γ.ι → ℕ}
    (hι : PolyEnum Γ ι) (hκ : PolyEnum Γ κ) (hA : Poly Γ A) (hg : PBd Γ g) (eg : ∀ i, Ht (g i) (A i * (A i)ᵀ))
    (hd : PBd Γ d) (ed : ∀ i, HtOn (d i) fun x => ∃ B, Patched (A i * (A i)ᵀ) B ∧ x = B.det) (hp : PBd Γ p)
    (ep : ∀ i, Ht (p i) ((A i)ᵀ * (A i * (A i)ᵀ).adjugate * A i)) :
    Poly Γ fun i => (A i)ᵀ * (A i * (A i)ᵀ)⁻¹ * A i := by
  have gram := resize_ht h1 hκ hκ hg eg (mul_transpose h1 hA hκ)
  have minors := Small.htOn h1 hd ed
  have det := (det_of_ht h1 hκ gram hg eg).resize_small minors fun _ => ⟨_, .refl _, rfl⟩
  have adjugate : Poly Γ fun i => (A i * (A i)ᵀ).adjugate := by
    refine matrix_ext hκ hκ (congr (resize_small ?_ minors.weaken fun _ => ⟨_, .updateRow_single _ _ _, rfl⟩)
      fun _ => (adjugate_apply ..).symm)
    exact det_of_ht h1.weaken hκ.weaken
      (gram.weaken.updateRow var.snd (pi_single hκ.weaken var.fst h1.weaken h1.ring_zero.weaken)) hg.weaken
      fun _ => (eg _).patched (.updateRow_single _ _ _)
  have numerator := matrix_mul h1 hι (matrix_mul h1 hκ (transpose hι hA) adjugate hι) hA hι
  refine (smul_ht h1 hι hι (det.field_inv h1) numerator hp ep).congr fun i => ?_
  rw [inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul]

omit h1 [∀ i, Enc (ι i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] [∀ i, Enc (K i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, IsFormallyReal (K i)] [PField K] in
private theorem card_indepRows_le [∀ i, DecidableEq (κ i)] (i) :
    Enumeration.card (QL.indepRows (K i) (v i)) ≤ Enumeration.card (ι i) :=
  (enum_card_indepRows _).trans_le
    ((finrank_le _).trans_eq ((finrank_fintype_fun_eq_card _).trans (Enumeration.card_eq _).symm))

/-- The minors of the Gram matrix are bounded through the size of the chosen rows and through their height. -/
@[poly] theorem span_range [∀ i, Height (K i)] (hι : PolyEnum Γ ι) (hv : Poly Γ v)
    (hκ : Known hv.enum_of_fun := by poly) (low : Known (Low.of_poly hv.matrix_of) := by poly) :
    Poly Γ fun i => span (K i) (Set.range (v i)) := by
  classical
  obtain ⟨m, hm, height⟩ := low
  have dim := hι.card_bd
  have hg := (hm.add hm).add dim
  have chosen := enum_mem hκ (indepRows_of h1 hκ hv (hg.min ((PBd.const 3).mul hv.leafCount)) fun i =>
    ((height i).mul (height i).transpose).min (.mul_transpose (of (v i))))
  have kept := (hv.restrict chosen).matrix_of
  have few i : Fintype.card (QL.indepRows (K i) (v i)) ≤ Fintype.card (ι i) := by
    simpa only [Enumeration.card_eq] using card_indepRows_le (v := v) i
  have rows i : Ht (m i) (of fun j : QL.indepRows (K i) (v i) => v i j) := (height i).sub fun j k => ⟨j, k, rfl⟩
  have minors i := (((rows i).mul (rows i).transpose).dets).of_le
    (Nat.mul_le_mul (few i) (Nat.add_le_add_left (few i) _))
  have hd := dim.mul (hg.add dim)
  exact (proj h1 hι chosen kept (hg.min ((PBd.const 3).mul kept.leafCount))
    (fun i => ((rows i).mul (rows i).transpose).min (.mul_transpose _)) (hd.min ((PBd.const 4).mul kept.leafCount))
    (fun i => (minors i).min (.gram_minors _ (card_indepRows_le i)))
    (((((hm.add hd).add dim).add hm).add dim).min ((PBd.const 8).mul kept.leafCount)) fun i =>
      ((((rows i).transpose.mul ((minors i).ht fun j k => ⟨_, .updateRow_single _ k j, adjugate_apply ..⟩)).mul
        (rows i)).mono (by have := few i; omega)).min (ht_proj _ (card_indepRows_le i))).of_projOf
    fun i => projOf_span (of (v i))

@[poly] theorem span_list {l : ∀ i, List (ι i → K i)} (hι : PolyEnum Γ ι) (hl : Poly Γ l) :
    Poly Γ fun i => span (K i) {y | y ∈ l i} :=
  (span_range h1 hι hl.list_get).congr fun _ => congrArg _ (Set.range_list_get _)

@[poly] theorem span_singleton (hx : Poly Γ x) : Poly Γ fun i => span (K i) {x i} :=
  (span_list h1 hx.enum_of_fun (hx.cons nil)).congr fun _ => by simp

omit [∀ i, Enc.Injective (ι i)] in
@[poly] theorem sub_bot (hι : PolyEnum Γ ι) : Poly Γ fun i => (⊥ : Submodule (K i) (ι i → K i)) :=
  (matrix_zero hι hι h1.ring_zero).of_projOf fun _ => projOf_bot

@[poly] theorem sub_top (hι : PolyEnum Γ ι) : Poly Γ fun i => (⊤ : Submodule (K i) (ι i → K i)) := by
  classical
  exact (matrix_one h1 hι).of_projOf fun _ => projOf_top

/-- Kernels. -/
@[poly] theorem ker_mulVecLin [∀ i, Height (K i)] (hι : PolyEnum Γ ι) (hA : Poly Γ A)
    (hκ : Known hA.enum_of_matrix := by poly) (low : Known (Low.of_poly hA) := by poly) :
    Poly Γ fun i => LinearMap.ker (A i).mulVecLin := by
  classical
  exact ((matrix_one h1 hι).matrix_sub (span_range h1 hι hA.rows hκ low).projOf).of_projOf fun _ => projOf_ker _

@[poly] theorem range_mulVecLin [∀ i, Height (K i)] [∀ i, Fintype (κ i)] (hι : PolyEnum Γ ι) (hA : Poly Γ A)
    (hκ : Known hA.enum_of_matrix := by poly) (low : Known (Low.of_poly hA) := by poly) :
    Poly Γ fun i => LinearMap.range (A i).mulVecLin :=
  (span_range h1 hκ (cols hι hA) hι (Low.transpose low)).congr fun _ => (Matrix.range_mulVecLin _).symm

@[poly] theorem sub_inf (hW : Poly Γ W) (hW' : Poly Γ W') (hι : Known hW.projOf.enum_of_matrix := by poly) :
    Poly Γ fun i => W i ⊓ W' i := by
  classical
  have one : Poly Γ fun i => (1 : Matrix (ι i) (ι i) (K i)) := matrix_one h1 hι
  refine congr (ker_mulVecLin h1 hι ?_ (.sum hι hι)) fun _ => ker_fromRows_one_sub_projOf ..
  exact (one.matrix_sub hW.projOf).fromRows (one.matrix_sub hW'.projOf)

@[poly] theorem sub_map_mulVecLin [∀ i, Fintype (κ i)] (hA : Poly Γ A) (hW : Poly Γ W) :
    Poly Γ fun i => (W i).map (A i).mulVecLin := by
  refine (span_range h1 hA.enum_of_matrix (mul_transpose₂ h1 hW.projOf.transpose_sq hA).rows).congr fun _ => ?_
  rw [map_eq_range_mul_projOf, Matrix.range_mulVecLin, ← transpose_mul]
  rfl

omit [∀ i, Enc.Injective (ι i)] in
@[poly] theorem sub_mem (hx : Poly Γ x) (hW : Poly Γ W) : Poly Γ fun i => x i ∈ W i := by
  classical
  have : ∀ i, Enc.Injective (K i) := PRing.inj
  exact ((mulVec h1 hW.projOf hx).eq hx).congr_iff fun _ => mem_iff_projOf.symm

@[poly] theorem un_finrank (hW : Poly Γ W) (hι : Known hW.projOf.enum_of_matrix := by poly) :
    PolyU Γ fun i => finrank (K i) (W i) :=
  (un_finrank_span h1 hW.projOf.rows hι).congr fun i =>
    congrArg (fun X : Submodule (K i) (ι i → K i) => UnaryNumber.mk (finrank (K i) X)) (span_projOf _)

@[poly] theorem basisOf [∀ i, DecidableEq (ι i)] (hW : Poly Γ W) (hι : Known hW.projOf.enum_of_matrix := by poly) :
    Poly Γ fun i => basisOf (W i) := by
  have indices := indepIdx h1 hW.projOf.rows hι
  exact lam (.fin (un_finrank h1 hW hι)) (hW.projOf.weaken.matrix_app (indices.weaken.app (fin_cast var)))

/-! ## Linear systems -/

/-- The pseudoinverse is computed by the normal equations. -/
theorem pinv_normal [∀ i, Height (K i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ι i)] (hι : PolyEnum Γ ι)
    (hκ : PolyEnum Γ κ) (hA : Poly Γ A) (low : Low Γ A) : Poly Γ fun i => QL.pinv (A i) := by
  have transposed := transpose hι hA hκ
  have normal := (mul_transpose h1 transposed hι).matrix_add (ker_mulVecLin h1 hι hA hκ).projOf h1.weaken
  have minors : Low Γ fun i => ((A i)ᵀ * (A i)ᵀᵀ + QL.projOf (LinearMap.ker (A i).mulVecLin)).adjugate :=
    ⟨_, (PBd.const 2).mul normal.leafCount, fun i => .adjugate _⟩
  obtain ⟨_, bits, height⟩ := minors.mul low.transpose hι.card_bd
  refine (smul_ht h1 hι hκ ((det h1 normal hι).field_inv h1)
    (mul_transpose₂ h1 (normal.adjugate h1.weaken hι) hA hι hκ) bits height).congr fun i => ?_
  rw [← Matrix.smul_mul, ← Ring.inverse_eq_inv', ← inv_def]
  rfl

@[poly] theorem pinv [∀ i, Height (K i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ι i)] (hι : PolyEnum Γ ι)
    (hA : Poly Γ A) (hκ : Known hA.enum_of_matrix := by poly) (low : Known (Low.of_poly hA) := by poly)
    (value : Known (Low.of_poly (pinv_normal h1 hι hκ hA low)) := by poly) : Poly Γ fun i => pinv (A i) :=
  Low.resize value h1 hι hκ (pinv_normal h1 hι hκ hA low)

@[poly] theorem solve [∀ i, Height (K i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ι i)] {b : ∀ i, κ i → K i}
    (hι : PolyEnum Γ ι) (hA : Poly Γ A) (hb : Poly Γ b) (hκ : Known hA.enum_of_matrix := by poly)
    (low : Known (Low.of_poly hA) := by poly)
    (inverse : Known (Low.of_poly (pinv_normal h1 hι hκ hA low)) := by poly) : Poly Γ fun i => solve (A i) (b i) :=
  mulVec h1 (pinv h1 hι hA hκ low inverse) hb hι

end Poly

section
variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Fintype (ι i)] {Δ : ∀ i, List (ι i → ℚ)}

@[poly] theorem poly_pickBasis (hι : PolyEnum Γ ι) (hΔ : Poly Γ Δ) : Poly Γ fun i => pickBasis (Δ i) := by
  simp only [keepIndep_eq_keepNew]
  refine @Poly.keepNew _ _ _ _ (_) _ hΔ ?_
  simp only [id, Set.image_id']
  poly

end

/-! ## Heights over the rational numbers -/

section
variable {Γ : Ctx} {ι κ : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, Enumeration (κ i)] {A : ∀ i, Matrix (κ i) (ι i) ℚ}
  (hA : Low Γ A) (hι : PBd Γ fun i => Fintype.card (ι i))
include hA hι

/-- The projector onto the span of the rows of a matrix. -/
@[poly] theorem Low.projOf_span : Low Γ fun i => QL.projOf (span ℚ (Set.range (A i).row)) := by
  classical
  have rows : Low Γ fun i => (A i).submatrix (Subtype.val : indepRows ℚ (A i) → _) id := hA.submatrix
  have rank : PBd Γ fun i => Fintype.card (indepRows ℚ (A i)) := hι.of_le fun i =>
    ((Fintype.card_coe _).trans (card_indepRows (A i).row)).trans_le ((Submodule.finrank_le _).trans_eq (by simp))
  simpa only [QL.projOf_span, rowProj]
    using! (rows.transpose.mul ((rows.mul rows.transpose hι).inv rank) rank).mul rows rank

@[poly] theorem Low.projOf_ker : Low Γ fun i => QL.projOf (LinearMap.ker (A i).mulVecLin) := by
  classical
  simpa only [QL.projOf_ker] using Low.one.matrix_sub (hA.projOf_span hι)

@[poly] theorem Low.pinv [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ι i)] (hκ : PBd Γ fun i => Fintype.card (κ i)) :
    Low Γ fun i => pinv (A i) :=
  (((hA.transpose.mul hA hκ).add (hA.projOf_ker hι)).inv hι).mul hA.transpose hι

end

end QL
