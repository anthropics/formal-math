/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Spec
public import QL.Algo.Lattice.Near
import QL.LinAlg.Positive.Factor
import Mathlib.GroupTheory.IndexNSmul
import QL.Data.ZModule.Size
import QL.P01.Pair.Basic
import QL.Algo.Lattice.Rat.Sizes

/-! # Heights of lattices

The size of a lattice is read off its distance from `ℤ^ι`; distances add under the operations on lattices. -/

public section

namespace QL

open Matrix Submodule
open LinearMap.BilinForm (isGramSchmidt_gramSchmidt sub_gramSchmidt_mem)
open scoped Pointwise

namespace Pair

variable {ι : Type} {S : Matrix ι ι ℚ} {L L' N N' : Submodule ℤ (ι → ℚ)} {a b m : ℕ}

@[poly_side] theorem isLattice_two_smul (h : L.IsLattice ℚ) : ((2 : ℤ) • L).IsLattice ℚ :=
  isLattice_zsmul two_ne_zero

/-- Vectors of a lattice have its denominator. -/
theorem _root_.QL.ZNear.ht {κ : Type} {v : κ → ι → ℚ} (h : ZNear a L (integerVectors ι)) (mem : ∀ i, v i ∈ L)
    (abs : ∀ i j, |v i j| ≤ 2 ^ b) : Ht (a + b) (of v) := by
  obtain ⟨d, pos, le, den, -⟩ := h
  exact ht_rat.2 ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)), fun i j =>
    ⟨by simpa using den _ (mem i) j, (abs i j).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))⟩⟩

/-- The coordinates `qcoord` of a vector are its entries, in the order of the enumeration. -/
theorem qcoord_index [Enumeration ι] (x : ι → ℚ) (k : ι) :
    qcoord x (finProdFinEquiv ((Enumeration.equiv ι).symm k, ⟨0, Nat.one_pos⟩)) = x k := by
  change x (Enumeration.equiv ι (finProdFinEquiv.symm (finProdFinEquiv _)).1) = x k
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem _root_.QL.abs_le_of_qcoord [Enumeration ι] {x : ι → ℚ} {c : ℚ} (h : ∀ l, |qcoord x l| ≤ c) (i : ι) :
    |x i| ≤ c :=
  qcoord_index x i ▸ h _

private theorem zDiv_one_mem_std [Enumeration ι] (z) : zDiv (ι → ℚ) 1 z ∈ integerVectors ι :=
  fun _ => ⟨_, (inv_mul_eq_div ..).trans (div_one _)⟩

theorem coordHt_matrix {ι' : Type} [Enumeration ι] [Enumeration ι'] {s : Set (Matrix ι ι' ℚ)} :
    CoordHt a s ↔ HtOn a fun x => ∃ A ∈ s, ∃ j k, x = A j k := coordHt_vec₂

variable [Fintype ι]

theorem _root_.QL.ZNear.nn (h : ZNear a L L') (h' : ZNear b N N') : ZNear (a + b) (Pair.nn L N) (Pair.nn L' N') :=
  have key {L L' N N' : Submodule ℤ (ι → ℚ)} (d d' : ℕ) (hL : ∀ y ∈ L', d • y ∈ L) (hN : ∀ y ∈ N, d' • y ∈ N') :
      ∀ X ∈ Pair.nn L N, d • d' • X ∈ Pair.nn L' N' := fun X hX y hy => by
    simpa [smul_mulVec, mulVec_smul, smul_comm d d', -nsmul_eq_mul] using hN _ (hX _ (hL y hy))
  h.combine h' (fun d d' hL _ => key d d' hL) fun d d' hL _ => key d d' hL

theorem _root_.QL.ZNear.rr (h : ZNear a L L') (h' : ZNear b N N') (Ω : EndStr ι) :
    ZNear (a + b) (rr L N Ω) (rr L' N' Ω) :=
  (h.nn h').imp fun d ⟨pos, le, left, right⟩ =>
    ⟨pos, le, fun X hX => ⟨left X hX.1, fun ω hω => by rw [smul_mul_assoc, mul_smul_comm, hX.2 ω hω]⟩,
      fun X hX => ⟨right X hX.1, fun ω hω => by rw [smul_mul_assoc, mul_smul_comm, hX.2 ω hω]⟩⟩

section
variable {J : Type} {r : ℕ} {v : Fin r → ι → ℚ}

/-- `Gram(v) = v S vᵀ`: two products, each with a sum over the coordinates. -/
theorem _root_.QL.Ht.gram {v : J → ι → ℚ} (hS : Ht a S) (hv : Ht b (of v)) :
    Ht (a + 2 * (b + Fintype.card ι)) (gramOn S.bilin v) :=
  (gramQ_eq S (of v) ▸ ((hv.mul hS).mul hv.transpose).mono (by omega) : Ht _ (gramQ S (of v)))

theorem _root_.QL.Ht.quad_le {v : J → ι → ℚ} (h : Ht a (gramOn S.bilin v)) (i : J) : quad S (v i) ≤ 2 ^ a :=
  (le_abs_self _).trans (h.abs_le i i)

/-- The normal equations for `ṽ_i`, in a basis `w` of the span of the `v_j`, `j < i`, that is chosen among them:
`ṽ_i = v_i - u Gram(w)⁻¹ w`. The inverse costs the factor `r`. -/
theorem _root_.QL.Ht.gs (pos : S.PosDef) (hS : Ht a S) (hv : Ht b (of v)) (i : Fin r) :
    Ht ((r + 1) * (2 * (a + 2 * (b + Fintype.card ι)) + r) + 2 * b + r + 1)
      (of fun _ : Unit => S.bilin.gramSchmidt v i) := by
  classical
  obtain ⟨s, earlier, -, spans, indep⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℚ v) (Set.Iio i).empty_subset
  let w (j : s) := v j
  obtain ⟨x, hx⟩ : ∃ x : s → ℚ, ∑ j, x j • w j = v i - S.bilin.gramSchmidt v i :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).1
      (Set.image_eq_range v _ ▸ Submodule.span_le.2 spans (sub_gramSchmidt_mem v i))
  let u : Matrix Unit s ℚ := of fun _ k => gramOn S.bilin v i k
  have normal : (of fun _ => x) * gramOn S.bilin w = u := by
    ext _ k
    have := congrArg (S.bilin · (w k)) hx
    simp only [LinearMap.map_sum₂, LinearMap.map_smul₂, LinearMap.map_sub₂] at this
    rw [pos.isSymm.bilin_comm (S.bilin.gramSchmidt v i),
      (isGramSchmidt_gramSchmidt pos.isInner.isAnisotropic v).apply_of_lt (earlier k.2), sub_zero] at this
    simpa only [u, mul_apply, of_apply, gramOn_apply, smul_eq_mul] using this
  have regular : IsUnit (gramOn S.bilin w).det := (pos.isInner.posDef indep).isUnit_det
  have formula :
      (of fun _ : Unit => S.bilin.gramSchmidt v i) = (of fun _ => v i) + u * (gramOn S.bilin w)⁻¹ * -of w := by
    rw [← normal, mul_nonsing_inv_cancel_right _ _ regular]
    ext _ k
    simpa [mul_apply, eq_sub_iff_add_eq', ← sub_eq_add_neg, add_comm] using congrFun hx k
  have few : Fintype.card s ≤ r := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin r)
  have rows : Ht b (of w) := hv.sub fun j k => ⟨j, k, rfl⟩
  have row : Ht b (of fun _ : Unit => v i) := hv.sub fun _ k => ⟨i, k, rfl⟩
  have products : Ht _ u := (hS.gram hv).sub fun _ k => ⟨i, k, rfl⟩
  refine formula ▸ (row.add ((products.mul (hS.gram rows).inv).mul rows.neg)).mono ?_
  generalize a + 2 * (b + Fintype.card ι) = g, Fintype.card s = n at *
  nlinarith [Nat.mul_le_mul few few, Nat.mul_le_mul_right g few]

end

theorem _root_.QL.ZNear.relIndex_le [L.IsLattice ℚ] (h : ZNear a L N) :
    N.toAddSubgroup.relIndex L.toAddSubgroup ≤ 2 ^ (a * Fintype.card ι) := by
  obtain ⟨d, pos, le, LN, -⟩ := h
  have : Module.Free ℤ L.toAddSubgroup.toIntSubmodule := inferInstanceAs (Module.Free ℤ L)
  have : Module.Finite ℤ L.toAddSubgroup.toIntSubmodule := inferInstanceAs (Module.Finite ℤ L)
  have index := AddSubgroup.relIndex_map_nsmul d L.toAddSubgroup
  rw [show Module.finrank ℤ L.toAddSubgroup = _ from IsLattice.finrank_of_pi ℚ L] at index
  have dvd := (AddSubgroup.relIndex_dvd_of_le_left _ (AddSubgroup.map_le_iff_le_comap.2 LN :
    _ ≤ N.toAddSubgroup)).trans index.dvd
  exact (Nat.le_of_dvd (pow_pos pos _) dvd).trans (by grw [le, pow_mul])

/-- The height of the basis in Hermite normal form: `abs_zBasis_le_of_span` gives `r + 2 r a + r (r + 2 a)` bits in
dimension `r`. -/
theorem _root_.QL.ZHt.ht_zBasis [Enumeration ι] (h : ZHt a L) :
    Ht ((Fintype.card ι + 1) * (Fintype.card ι + 4 * a)) (of (zBasis L)) := by
  obtain ⟨fg, den, s, sub, spans, abs⟩ := h
  have dim : QCoord.dim (ι → ℚ) = Fintype.card ι := (mul_one _).trans (Enumeration.card_eq ι)
  refine ht_rat.2 ⟨zDen L, zDen_pos fg, den.trans (Nat.pow_le_pow_right two_pos (by nlinarith)), fun j k => ⟨?_, ?_⟩⟩
  · exact ((zDen_spec fg).2 _ ((isBasis_zBasis fg).mem j) _).imp fun _ e =>
      (congrArg _ (qcoord_index ..)).symm.trans e
  · refine (abs_le_of_qcoord (abs_zBasis_le_of_span fg den sub spans abs j) k).trans ?_
    rw [dim]
    exact pow_le_pow_right₀ one_le_two (by nlinarith)

private theorem smul_mulVec_mem_std {ι' : Type} {d : ℕ} {g : Matrix ι' ι ℚ} (h : ∀ j k, ∃ z : ℤ, d * g j k = z)
    {y} (hy : y ∈ integerVectors ι) : d • g *ᵥ y ∈ integerVectors ι' := by
  choose Z hZ using h
  rw [← smul_mulVec, show d • g = ratM (of Z) from Matrix.ext fun j k => by simpa using hZ j k]
  exact map_mulVec_mem_std _ hy

/-- The operators of `Ω` are among its members. -/
theorem htOn_isOp [Enumeration ι] [Enc ι] (Ω : List (List (Matrix ι ι ℚ))) :
    HtOn (leafCount Ω) fun x => ∃ ω, (endStr Ω).IsOp ω ∧ ∃ j k, x = ω j k := by
  refine ((HtOn.entries Ω.flatten).mono ?_).of_le (by simpa using leafCount_flatMap_le (g := id) (fun _ => le_rfl) Ω)
  rintro _ ⟨ω, hω, entry⟩
  obtain ⟨l, hl, single⟩ := List.mem_map.1 hω
  exact ⟨ω, List.mem_flatten.2 ⟨l, hl, List.mem_toFinset.1 (single ▸ Finset.mem_singleton_self ω)⟩, entry⟩

variable [DecidableEq ι]

theorem mem_nn_std {X : Matrix ι ι ℚ} : X ∈ nn (integerVectors ι) (integerVectors ι) ↔ ∀ j k, ∃ z : ℤ, X j k = z := by
  refine ⟨fun hX j k => by simpa using hX _ (single_mem_integerVectors k) j, fun hX y hy => ?_⟩
  choose Z hZ using hX
  exact (Matrix.ext hZ : X = ratM (of Z)) ▸ map_mulVec_mem_std _ hy

private theorem zDiv_one_mem_nn [Enumeration ι] (z) :
    zDiv (Matrix ι ι ℚ) 1 z ∈ nn (integerVectors ι) (integerVectors ι) :=
  mem_nn_std.2 fun _ _ => ⟨_, (inv_mul_eq_div ..).trans (div_one _)⟩

omit [DecidableEq ι] in
/-- The HNF basis of a lattice between `d ℤ^ι` and `d⁻¹ ℤ^ι` has entries at most `d`. -/
theorem _root_.QL.ZNear.ht_zBasis [Enumeration ι] (near : ZNear a L (integerVectors ι)) : Ht a (of (zBasis L)) := by
  have fg := near.fg (IsLattice.fg (A := ℚ))
  have entry := near.abs_zBasis_le (IsLattice.fg (A := ℚ)) zDiv_one_mem_std
  obtain ⟨d, pos, le, outOf, -⟩ := near
  exact ht_rat.2 ⟨d, pos, le, fun j k => ⟨by simpa using outOf _ ((isBasis_zBasis fg).mem j) k,
    abs_le_of_qcoord (entry j) k⟩⟩

omit [DecidableEq ι] in
theorem _root_.QL.ZNear.sharp (h : ZNear a L L') : ZNear a (sharp S L) (sharp S L') :=
  have key {L L' : Submodule ℤ (ι → ℚ)} {d : ℕ} (hL : ∀ y ∈ L', d • y ∈ L) :
      ∀ x ∈ Pair.sharp S L, d • x ∈ Pair.sharp S L' :=
    fun x hx => mem_sharp.2 fun y hy => by simpa [-nsmul_eq_mul] using mem_sharp.1 hx _ (hL y hy)
  h.imp fun _ ⟨pos, le, left, right⟩ => ⟨pos, le, key right, key left⟩

theorem near_act_std {g g' : Matrix ι ι ℚ} (h : Ht a g) (h' : Ht b g') (e : g * g' = 1) :
    ZNear (a + b) (act g (integerVectors ι)) (integerVectors ι) := by
  obtain ⟨d, pos, le, h⟩ := ht_rat.1 h
  obtain ⟨d', pos', le', h'⟩ := ht_rat.1 h'
  refine ⟨d * d', mul_pos pos pos', (Nat.mul_le_mul le le').trans_eq (pow_add ..).symm, ?_, fun y hy => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mul_comm d d' ▸ mul_smul d' d (g *ᵥ y) ▸ nsmul_mem (smul_mulVec_mem_std (h · · |>.1) hy) _
  · refine ⟨_, nsmul_mem (smul_mulVec_mem_std (h' · · |>.1) hy) d, ?_⟩
    simp [e, mul_smul, -nsmul_eq_mul]

theorem near_sharp_std (hS : S.PosDef) (h : Ht a S⁻¹) (h' : Ht b S) :
    ZNear (a + b) (sharp S (integerVectors ι)) (integerVectors ι) :=
  sharp_std hS ▸ near_act_std h h' (nonsing_inv_mul S hS.isUnit_det)

variable [Enumeration ι]

theorem coordHt_of_near_nn {X : Submodule ℤ (Matrix ι ι ℚ)}
    (h : ZNear a X (nn (integerVectors ι) (integerVectors ι))) : CoordHt a (Set.range (zBasis X)) :=
  h.coordHt (IsLattice.fg (A := ℚ)) (fun _ hx _ => mem_nn_std.1 hx _ _) zDiv_one_mem_nn

/-- The matrices that commute with the operators are the solutions of a system of small height. -/
theorem _root_.QL.ZNear.abs_zBasis_le_of_rr {Ω : EndStr ι} {X}
    (near : ZNear a X (rr (integerVectors ι) (integerVectors ι) Ω))
    (h : HtOn m fun x => ∃ ω, Ω.IsOp ω ∧ ∃ j k, x = ω j k) (i p) : |qcoord (zBasis X i) p| ≤
      2 ^ (a + 2 * kerHt (QCoord.dim (Matrix ι ι ℚ)) (m + 1) + QCoord.dim (Matrix ι ι ℚ)) := by
  obtain ⟨ops, mem⟩ : ∃ ops : List (Matrix ι ι ℚ), ∀ ω, ω ∈ ops ↔ Ω.IsOp ω := by
    classical
    exact ⟨(Ω.flatMap Finset.toList).filter Ω.IsOp, fun ω => by
      simpa using fun h : Ω.IsOp ω => ⟨_, h, Finset.mem_singleton_self ω⟩⟩
  let A : Matrix (Fin ops.length × ι × ι) (ι × ι) ℚ := of fun r s =>
    (if s.1 = r.2.1 then ops.get r.1 s.2 r.2.2 else 0) - if s.2 = r.2.2 then ops.get r.1 r.2.1 s.1 else 0
  have ker (Y : Matrix ι ι ℚ) : A *ᵥ Y.uncurry = 0 ↔ ∀ ω, Ω.IsOp ω → Y * ω = ω * Y := by
    simp only [← mem, List.mem_iff_get, forall_exists_index, forall_apply_eq_imp_iff]
    simp [A, funext_iff, mulVec, dotProduct, Fintype.sum_prod_type, mul_sub, sub_eq_zero, ← Matrix.ext_iff, mul_apply,
      mul_comm, Function.uncurry]
  have commutators : Ht (m + 1) A := by
    obtain ⟨d, pos, le, tame⟩ := h
    have entry (k a b) (c : Prop) [Decidable c] : Tame d (2 ^ m) (if c then ops.get k a b else 0) := by
      split
      exacts [tame _ ⟨_, (mem _).1 (ops.get_mem k), a, b, rfl⟩, .zero]
    exact ht_iff.2 ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos m.le_succ), fun _ _ =>
      ((entry ..).sub (entry ..)).mono dvd_rfl (by omega)⟩
  let place : Fin (QCoord.dim (Matrix ι ι ℚ)) ≃ ι × ι := finProdFinEquiv.symm.trans
    ((Enumeration.equiv ι).prodCongr
      ((finProdFinEquiv (n := 1)).symm.trans ((Equiv.prodUnique ..).trans (Enumeration.equiv ι))))
  refine near.abs_zBasis_le_of_ker ((IsLattice.fg (A := ℚ)).of_le rr_le_nn) (A := A.submatrix id place)
    (commutators.sub fun r s => ⟨r, place s, rfl⟩)
    (fun Y => and_congr (mem_nn_std.trans ?_) ?_) i p
  · exact (Prod.forall (p := fun s => ∃ z : ℤ, Y s.1 s.2 = z)).symm.trans place.surjective.forall
  · rw [show qcoord Y = Y.uncurry ∘ place from rfl, submatrix_mulVec_equiv, ← ker]
    simp [Function.comp_assoc]

variable [Enc ι]

theorem _root_.QL.IsBasis.near_std {e : ι → ι → ℚ} [L.IsLattice ℚ] (basis : IsBasis e L ℚ) :
    ZNear (5 * leafCount (of e)) L (integerVectors ι) := by
  obtain ⟨E₁, -, inv⟩ := basis.exists_inv
  have back : Ht (4 * leafCount (of e)) E₁ := by
    rw [← inv_eq_right_inv inv, ← transpose_nonsing_inv]
    exact (Ht.inv_of_leafCount _).transpose
  exact (basis.act_std ▸ near_act_std (Ht.of_leafCount _).transpose back inv).mono (by omega)

/-- The same for a basis with any index set; `x` shows how the coordinates are numbered. -/
theorem _root_.QL.IsBasis.near_std_of_le {κ δ : Type} [Fintype κ] [Enc δ] {e : κ → ι → ℚ} [L.IsLattice ℚ]
    (basis : IsBasis e L ℚ) (card : Fintype.card κ = Fintype.card ι) (x : ι → δ)
    (size : ∑ j, leafCount (e j) ≤ a) : ZNear (5 * (leafCount x + a)) L (integerVectors ι) := by
  let σ : ι ≃ κ := Fintype.equivOfCardEq card.symm
  have reordered := basis.comp_equiv σ
  have rows : leafCount (of (e ∘ σ)) ≤ leafCount x + a := by
    change leafCount (e ∘ σ) ≤ _
    rw [leafCount_fun, Enumeration.sum_map_list]
    exact Nat.add_le_add (leafCount_enum_le x) ((σ.sum_comp fun j => leafCount (e j)).trans_le size)
  exact reordered.near_std.mono (by omega)

theorem near_std (L : Submodule ℤ (ι → ℚ)) [L.IsLattice ℚ] : ZNear (5 * leafCount L) L (integerVectors ι) := by
  have fg : L.FG := IsLattice.fg (A := ℚ)
  refine IsBasis.near_std_of_le (isBasis_zBasis fg)
    ((Fintype.card_fin _).trans (IsLattice.finrank_of_pi ℚ L)) (0 : ι → ℚ) (a := leafCount (List.ofFn (zBasis L))) ?_
  rw [leafCount_list, List.map_ofFn, List.sum_ofFn]
  exact Nat.le_add_right ..

/-- A lattice that is given by a form and a basis. -/
theorem _root_.QL.IsBasis.near_std_form {r : ℕ} {e : Fin r → ι → ℚ} [L.IsLattice ℚ] (basis : IsBasis e L ℚ)
    (card : Fintype.card ι = r) (S : Matrix ι ι ℚ) : ZNear (5 * (leafCount S + leafCount e)) L (integerVectors ι) :=
  basis.near_std_of_le ((Fintype.card_fin r).trans card.symm) (δ := ι → ℚ) S <| by
    rw [leafCount_fun, Enumeration.sum_map_list]
    exact Nat.le_add_left ..

/-- The denominators of a map between lattices come from the lattices, its absolute values from the forms. -/
theorem _root_.QL.ZNear.ht_of_maps {ι' : Type} [Fintype ι'] [DecidableEq ι'] [Enumeration ι'] [Enc ι']
    {S' : Matrix ι' ι' ℚ} {L' : Submodule ℤ (ι' → ℚ)} {g : Matrix ι' ι ℚ} (near : ZNear a L (integerVectors ι))
    (near' : ZNear b L' (integerVectors ι')) (maps : ∀ x ∈ L, g *ᵥ x ∈ L') (hS' : S'.PosDef)
    (short : ∀ k, quad S' (g.col k) ≤ S k k) :
    Ht (a + b + (4 * leafCount S' + leafCount S)) g := by
  obtain ⟨d, pos, le, -, into⟩ := near
  obtain ⟨d', pos', le', outOf, -⟩ := near'
  refine ht_rat.2 ⟨d * d', mul_pos pos pos', (Nat.mul_le_mul le le').trans ?_, fun j k => ⟨?_, ?_⟩⟩
  · rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)
  · simpa [mulVec_smul, mul_assoc, mul_left_comm, -nsmul_eq_mul, nsmul_eq_mul (_ : ℕ) (_ : ℚ)] using
      outOf _ (maps _ (into _ (single_mem_integerVectors k))) j
  · have short := (short k).trans ((le_abs_self _).trans ((Ht.of_leafCount S).abs_le k k))
    exact ((Ht.inv_of_leafCount S').abs_le_of_quad_le hS' short j).trans (pow_le_pow_right₀ one_le_two le_add_self)

theorem IsIsometry.ht {ι' : Type} [Fintype ι'] [DecidableEq ι'] [Enumeration ι'] [Enc ι'] {S' : Matrix ι' ι' ℚ}
    {L' : Submodule ℤ (ι' → ℚ)} {g : Matrix ι' ι ℚ} (h : IsIsometry S L S' L' g) (hS' : S'.PosDef)
    (near : ZNear a L (integerVectors ι)) (near' : ZNear b L' (integerVectors ι')) :
    Ht (a + b + (4 * leafCount S' + leafCount S)) g :=
  near.ht_of_maps near' (fun _ => h.mulVec_mem) hS' fun k => le_of_eq (by
    rw [← h.form, Matrix.mul_assoc]
    rfl)

variable {Γ : Ctx} {a b : Γ.ι → ℕ}
  {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]

instance pcoord_matrix {κ : Type} {ι ι' : κ → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
    [∀ i, Enumeration (ι' i)] [∀ i, Enc (ι' i)] [∀ i, Enc.Injective (ι' i)] : PCoord fun i => Matrix (ι i) (ι' i) ℚ :=
  inferInstanceAs (PCoord fun i => ι i → ι' i → ℚ)

variable [∀ i, Enc.Injective (ι i)]

omit [∀ i, DecidableEq (ι i)] in
/-- A lattice near `ℤ^ι` is written like a matrix of small height and of the shape of `A`. -/
theorem small_near_std {α : Γ.ι → Type} [∀ i, Enc (α i)] {A : ∀ i, Matrix (ι i) (ι i) (α i)} (shape : Poly Γ A)
    (ha : PBd Γ a) : Small Γ (fun i => Submodule ℤ (ι i → ℚ)) fun i X => ZNear (a i) X (integerVectors (ι i)) := by
  refine .of_le ((((PBd.const 9).mul shape.leafCount).add ((PBd.cells shape).mul
    (((PBd.const 12).mul ha).add (.const 8)))).add (.const 1)) fun i X near => ?_
  have fg := near.fg (IsLattice.fg (A := ℚ))
  have height := near.ht_zBasis
  have row (j) := leafCount_fun_le (zBasis X j) fun k => leafCount_rat_le_of_le (height.den_le j k) (height.abs_le j k)
  have rows := leafCount_le_mul (u := List.ofFn (zBasis X)) (List.forall_mem_ofFn_iff.2 row)
  have zero := leafCount_fun_le (0 : ι i → ℚ) (b := 8) fun _ => (by decide : leafCount (0 : ℚ) ≤ 8)
  have rank : (List.ofFn (zBasis X)).length ≤ Enumeration.card (ι i) :=
    List.length_ofFn.trans_le ((finrank_zInt fg).ge.trans ((finrank_le _).trans_eq
      ((Module.finrank_fin_fun ℤ).trans (mul_one _))))
  have card : Enumeration.card (ι i) ≤ leafCount (Enumeration.list : List (ι i)) := (length_lt_leafCount _).le
  have frame := (Nat.le_add_right ..).trans_eq ((add_assoc ..).trans (leafCount_matrix (A i)).symm)
  change leafCount (0 : ι i → ℚ) + leafCount (List.ofFn (zBasis X)) ≤ _
  grw [rows, zero, rank]
  nlinarith

variable (h0 : Poly Γ fun i => (0 : Matrix (ι i) (ι i) ℚ)) (ha : PBd Γ a)
include h0 ha

theorem small_near_nn :
    Small Γ (fun i => Submodule ℤ (Matrix (ι i) (ι i) ℚ)) fun i X =>
      ZNear (a i) X (nn (integerVectors (ι i)) (integerVectors (ι i))) :=
  .znear_whole h0 ha (fun _ => IsLattice.fg (A := ℚ)) (fun _ _ hx _ => mem_nn_std.1 hx _ _)
    fun _ => zDiv_one_mem_nn

theorem small_near_rr {Ω : ∀ i, EndStr (ι i)} (hb : PBd Γ b)
    (hΩ : ∀ i, HtOn (b i) fun x => ∃ ω, (Ω i).IsOp ω ∧ ∃ j k, x = ω j k) :
    Small Γ (fun i => Submodule ℤ (Matrix (ι i) (ι i) ℚ)) fun i X =>
      ZNear (a i) X (rr (integerVectors (ι i)) (integerVectors (ι i)) (Ω i)) := by
  have dim : PBd Γ fun i => QCoord.dim (Matrix (ι i) (ι i) ℚ) :=
    h0.leafCount.of_le fun i => (PCoord.vals_le (V := fun i => Matrix (ι i) (ι i) ℚ) i _).1
  have fg i : (rr (integerVectors (ι i)) (integerVectors (ι i)) (Ω i)).FG := (IsLattice.fg (A := ℚ)).of_le rr_le_nn
  refine (Small.of_zBasis h0 (.qdim h0) ha (by poly [kerHt])).mono fun i X near =>
    ⟨near.fg (fg i), (near.zDen_le (fg i)).trans ?_, near.abs_zBasis_le_of_rr (hΩ i)⟩
  grw [Nat.le_of_dvd one_pos (zDen_dvd (fg i) fun Y hY p =>
    (mem_nn_std.1 hY.1 _ _).imp fun _ e => (one_mul _).trans e), mul_one]

end Pair

end QL
