/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Order.Modules
public import QL.Algo.Field.Order.Subgroups
import QL.LinAlg.Det.Entries

/-! # Modules and ideals over a CM-order: polynomial time -/

public section

namespace QL.LS

open Module Matrix Submodule TableAlg
open scoped Pointwise

/-- The vectors `y_l` in each of `r` places. -/
private def copies {V : Type} [Zero V] (r : ℕ) {s : ℕ} (y : Fin s → V) (t : Fin (r * s)) : Fin r → V :=
  Pi.single (finProdFinEquiv.symm t).1 (y (finProdFinEquiv.symm t).2)

private theorem span_copies {V : Type} [AddCommGroup V] (r : ℕ) {s : ℕ} (y : Fin s → V) :
    span ℤ (Set.range (copies r y)) = .pi Set.univ fun _ => span ℤ (Set.range y) := by
  rw [← iSup_map_single]
  simp only [map_span, ← span_iUnion]
  refine congrArg _ (Set.ext fun x => ?_)
  simp [copies, finProdFinEquiv.surjective.exists, -finProdFinEquiv_symm_apply]

private theorem grp_colon {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {V : Type} [AddCommGroup V]
    [Module K V] [Module ℚ V] [QCoord V] {X Y : Submodule (order K) V} (hY : Y.FG) (hX : X.FG) :
    grp (toFrac (Y.colon X)) = span ℤ (Set.range (basisQ K)) ⊓ (span ℤ (Set.range (copies _ (zgen (grp Y))))).comap
      (LinearMap.pi fun j => (LinearMap.toSpanSingleton K V (zgen (grp X) j)).restrictScalars ℤ) := by
  rw [span_copies, show span ℤ _ = _ from (isBasis_zgen (fg_grp hY)).spannedLattice_eq]
  ext u
  refine ⟨fun ⟨a, ha, e⟩ => ⟨(CMOrder.mem_order u).1 (e ▸ a.2), fun j _ => ?_⟩, fun ⟨hu, h⟩ => ?_⟩
  · exact e ▸ mem_colon.1 ha _ ((isBasis_zgen (fg_grp hX)).mem j)
  · refine ⟨⟨u, (CMOrder.mem_order u).2 hu⟩, mem_colon.2 fun x hx => ?_, rfl⟩
    have le : grp X ≤ (grp Y).comap (DistribSMul.toLinearMap ℤ V u) :=
      (isBasis_zgen (fg_grp hX)).spannedLattice_eq.ge.trans (span_le.2 (Set.range_subset_iff.2 fun j => h j trivial))
    exact le hx

variable {Γ : Ctx}

private theorem poly_copies {V : Γ.ι → Type} [∀ i, Zero (V i)] [∀ i, Enc (V i)] {r s : Γ.ι → ℕ}
    {y : ∀ i, Fin (s i) → V i} (h0 : Poly Γ fun i => (0 : V i)) (hr : PolyU Γ r) (hs : PolyU Γ s) (hy : Poly Γ y) :
    Poly Γ fun i => copies (r i) (y i) :=
  have place : Poly (Γ.all fun i => Fin (r i * s i)) fun p => finProdFinEquiv.symm p.2.1 :=
    hs.toPoly.weaken.fin_prodEquiv_symm .var
  .lam (.fin (hr.un_mul hs)) (.pi_single (PolyEnum.fin hr).weaken place.fst (hy.weaken.app place.snd) h0.weaken)

/-! ## Subgroups -/

section Groups

variable {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [∀ i, Enc (V i)]
  [PCoord V] {r : Γ.ι → ℕ} {g : ∀ i, Fin (r i) → V i} {X N D : ∀ i, Submodule ℤ (V i)} {x v : ∀ i, V i}

@[poly] theorem poly_reduceInt {P : ∀ i, Submodule ℤ (Fin (r i) → ℤ)} {c : ∀ i, Fin (r i) → ℤ} (hP : Poly Γ P)
    (hc : Poly Γ c) : Poly Γ fun i => reduceInt (P i) (c i) :=
  hc.share fun hc => (Poly.hnfBasis hc.enum_of_fun hP.weaken).reduceByRows hc

private theorem coordHt_append {i} (fg : (N i).FG) :
    CoordHt (leafCount (g i) + leafCount (N i)) (Set.range (Fin.append (g i) (zBasis (N i)))) :=
  ((coordHt_family (g i)).union (coordHt_leafCount fg)).mono
    (Set.range_subset_iff.2 (Fin.addCases (fun t => .inl ⟨t, by simp⟩) fun t => .inr ⟨t, by simp⟩))

section
variable (h0 : Poly Γ fun i => (0 : V i)) (hr : PolyU Γ r)
include h0 hr

private theorem poly_intSolve {m : Γ.ι → ℕ} (hg : Poly Γ g) (hv : Poly Γ v) (hm : PBd Γ m)
    (ht : ∀ i, CoordHt (m i) (Set.range (g i))) : Poly Γ fun i => intSolve (g i) (v i) :=
  .intSolve_of_union h0 (.qdim h0) hr hg hv (hm.add (hv.cons .nil).leafCount) fun i =>
    ((ht i).union (coordHt_list [v i])).mono (by simp)

private theorem poly_solveUpTo (hg : Poly Γ g) (hN : Poly Γ N) (hv : Poly Γ v) (fg : ∀ i, (N i).FG) :
    Poly Γ fun i => solveUpTo (g i) (N i) (v i) :=
  have solution := poly_intSolve h0 (hr.un_add (hN.enum_zrank h0).un) (hg.fin_append hN.zBasis) hv
    (hg.leafCount.add hN.leafCount) fun i => coordHt_append (fg i)
  have joined : Poly Γ fun i => intSolve (Sum.elim (g i) (zgen (N i)) ∘ finSumFinEquiv.symm) (v i) :=
    solution.congr fun i => congrArg (intSolve · (v i)) (funext (Fin.addCases (by simp) (by simp; exact fun _ => rfl)))
  joined.share fun solution => .lam (.fin hr.weaken) (solution.weaken.app Poly.var.fin_castAdd)

private theorem poly_representZ (hg : Poly Γ g) (hN : Poly Γ N) (hv : Poly Γ v) (fg : ∀ i, (N i).FG) :
    Poly Γ fun i => representZ (g i) (N i) (v i) := by
  have solution := poly_intSolve h0 hr hg hv hg.leafCount fun i => coordHt_family (g i)
  have relations : Poly Γ fun i => (N i).comap (latticePoint (g i)) :=
    .zcomap_int (.fin hr) hN (.latPoint_fin h0.weaken hg.weaken .var) fg h0
  exact .z_sub hv (.latPoint_fin h0 hg (solution.pi_sub (poly_reduceInt relations solution) (Poly.var₁.int_sub .var₂)))
    h0

omit hr in
theorem poly_meetMod (hD : Poly Γ D) (hN : Poly Γ N) (hv : Poly Γ v) (fg : ∀ i, (N i).FG) :
    Poly Γ fun i => meetMod (D i) (N i) (v i) :=
  .latPoint_fin h0 hD.zBasis (poly_solveUpTo h0 (hD.enum_zrank h0).un hD.zBasis hN hv fg)

end

theorem poly_rankBasis (hX : Poly Γ X) : Poly Γ fun i => rankBasis (QCoord.dim (V i)) (X i) := by poly

@[poly] theorem poly_latticeCoords (hX : Poly Γ X) (hx : Poly Γ x) : Poly Γ fun i => latticeCoords (X i) (x i) := by
  poly [latticeCoords]

end Groups

variable {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)] [∀ i, CMOrder (K i)]

/-! ## Sizes -/

/-- The unit, with the smaller of two bounds. -/
theorem poly_one_of_two (h h' : Poly Γ fun i => (1 : K i)) : Poly Γ fun i => (1 : K i) :=
  h.resize (h.leafCount.better h'.leafCount)

/-- The coordinates of the HNF basis of an ideal, as rows. -/
private noncomputable def idealMat {i} (𝔞 : Ideal (order (K i))) : Matrix (Fin (rank (K i))) (Fin (rank (K i))) ℚ :=
  of fun j => coordQ (fracBasis (toFrac 𝔞) j)

private theorem cardQuot_eq_abs_det {i} (𝔞 : Ideal (order (K i))) : (cardQuot 𝔞 : ℚ) = |(idealMat 𝔞).det| := by
  by_cases indep : LinearIndependent ℚ (fracBasis (toFrac 𝔞))
  · let b := basisOfLinearIndependentOfCardEqFinrank' _ indep (finrank_eq_card_basis (basisQ (K i))).symm
    have index := AddSubgroup.relIndex_eq_abs_det (toFrac 𝔞).toAddSubgroup
      (1 : Submodule (order (K i)) (K i)).toAddSubgroup (fun _ ⟨a, _, e⟩ => mem_one.2 ⟨a, e⟩) b (basisQ (K i))
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank', ← span_int_eq_addSubgroupClosure,
        span_rankBasis_dim (fg_grp (fg_toFrac 𝔞))]; rfl)
      (AddSubgroup.ext fun x => by
        rw [← span_int_eq_addSubgroupClosure]; exact mem_one_iff.trans (CMOrder.mem_order x))
    rw [cardQuot_eq_relIndex, index, Basis.det_apply, ← det_transpose, coe_basisOfLinearIndependentOfCardEqFinrank']
    rfl
  have infinite : cardQuot 𝔞 = 0 := by_contra fun finite =>
    have : Full (toFrac 𝔞) := full_one.of_nsmul_mem (fg_toFrac 𝔞) finite fun x hx =>
      ⟨_, 𝔞.mul_mem_right ⟨x, mem_one_iff.1 hx⟩ (natCast_cardQuot_mem 𝔞), (nsmul_eq_mul ..).symm⟩
    indep linearIndependent_rankBasis_dim
  have singular : (idealMat 𝔞).det = 0 := by_contra fun ne =>
    indep (.of_comp (basisQ (K i)).equivFun.toLinearMap (linearIndependent_rows_of_det_ne_zero ne))
  simp [infinite, singular]

private theorem finrank_grp_eq_rank {i} (I : Submodule (order (K i)) (K i)) (indep : LinearIndependent ℚ (fracBasis I))
    (fg : I.FG) : finrank ℤ (grp I) = rank (K i) := by
  rw [← span_rankBasis_dim (fg_grp fg), finrank_span_eq_card (indep.restrict_scalars' ℤ), Fintype.card_fin]

private theorem sum_leafCount_fracBasis_le {i} (I : Submodule (order (K i)) (K i))
    (indep : LinearIndependent ℚ (fracBasis I)) (fg : I.FG) : ∑ j, leafCount (fracBasis I j) ≤ leafCount I := by
  have rank := finrank_grp_eq_rank I indep fg
  refine le_trans ?_ (Nat.le_add_left (leafCount (List.ofFn (zgen (grp I)))) (leafCount (0 : K i)))
  rw [leafCount_list, List.map_ofFn, List.sum_ofFn, ← (finCongr rank).sum_comp]
  exact le_add_right (Finset.sum_congr rfl fun j _ => by simp [rankBasis, padRows]).le

/-- Hadamard's inequality for the index. -/
theorem cardQuot_le {i} (𝔞 : Ideal (order (K i))) : cardQuot 𝔞 ≤ 2 ^ (2 * leafCount 𝔞) := by
  have rows (j) : ∑ l, |idealMat 𝔞 j l| ≤ 2 ^ (2 * leafCount (fracBasis (toFrac 𝔞) j)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun l _ => abs_qcoord_le (V := K) _ l).trans ?_
    rw [Finset.card_fin, nsmul_eq_mul, two_mul, pow_add]
    gcongr
    exact_mod_cast ((TableAlg.dim_le_leafCount _).trans Nat.lt_two_pow_self.le)
  rw [← Nat.cast_le (α := ℚ), cardQuot_eq_abs_det]
  obtain singular | ne := eq_or_ne (idealMat 𝔞).det 0
  · simp [singular]
  have total := sum_leafCount_fracBasis_le (toFrac 𝔞)
    (.of_comp (basisQ (K i)).equivFun.toLinearMap (linearIndependent_rows_of_det_ne_zero ne)) (fg_toFrac 𝔞)
  refine (abs_det_le_two_pow_sum rows).trans ?_
  rw [← Finset.mul_sum]
  exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left 2 total)

theorem orderGrp_eq {i} : orderGrp (K i) = grp (1 : Submodule (order (K i)) (K i)) :=
  Submodule.ext fun _ => mem_one_iff.symm

/-- A fractional ideal is small if it is near `A`. -/
theorem small_frac (h1 : Poly Γ fun i => (1 : K i)) {m : Γ.ι → ℕ} (dim : PBd Γ fun i => rank (K i))
    (cells : PBd Γ fun i => rank (K i) ^ 2 * (m i + 1)) :
    Small Γ (fun i => Submodule (order (K i)) (K i)) fun i I => ZNear (m i) (grp I) (orderGrp (K i)) :=
  (small_near h1 dim cells).of_leafCount_le fun _ I h => ⟨grp I, h, le_rfl⟩

/-! ## Modules -/

attribute [scoped poly] PolySMul.self
attribute [scoped poly low] PolySMul.smul

section Modules

variable {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)]
  [∀ i, Enc (V i)] {X Y : ∀ i, Submodule (order (K i)) (V i)} {x y : ∀ i, V i} {u : ∀ i, K i}
  {𝔞 : ∀ i, Ideal (order (K i))}

@[poly] theorem poly_grp (hX : Poly Γ X) : Poly Γ fun i => grp (X i) := hX

theorem poly_of_grp (hX : Poly Γ fun i => grp (X i)) : Poly Γ X := hX

@[poly] theorem poly_toFrac (h𝔞 : Poly Γ 𝔞) : Poly Γ fun i => toFrac (𝔞 i) := h𝔞

theorem poly_of_toFrac (h𝔞 : Poly Γ fun i => toFrac (𝔞 i)) : Poly Γ 𝔞 := h𝔞

@[poly_fwd] theorem poly_zero_of_module (hX : Poly Γ X) : Poly Γ fun i => (0 : V i) := (poly_grp hX).zsub_zero

@[poly_fwd] theorem poly_one_of_frac {I : ∀ i, Submodule (order (K i)) (K i)} (hI : Poly Γ I) :
    Poly Γ fun i => (1 : K i) := (poly_zero_of_module hI).ring_one_of

@[poly_fwd] theorem poly_one_of_ideal (h𝔞 : Poly Γ 𝔞) : Poly Γ fun i => (1 : K i) := poly_one_of_frac (poly_toFrac h𝔞)

@[poly] theorem poly_frac_one (h1 : Poly Γ fun i => (1 : K i)) :
    Poly Γ fun i => (1 : Submodule (order (K i)) (K i)) :=
  (poly_of_grp ((Poly.zspan_range h1.ring_zero (poly_basis h1)).congr fun _ => span_basisQ)).resize_small
    (small_frac h1 (bd_dim h1) (bd_cells h1 (.const 0))) fun i => orderGrp_eq (K := K) (i := i) ▸ .refl

variable [PCoord V]

@[poly] theorem poly_module_mem (hx : Poly Γ x) (hX : Poly Γ X) (fg : ∀ i, (X i).FG) : Poly Γ fun i => x i ∈ X i :=
  .zmem hx (poly_grp hX) (fun i => fg_grp (fg i)) (poly_zero_of_module hX)

section
variable (hX : Poly Γ X) (hY : Poly Γ Y) (fgX : ∀ i, (X i).FG) (fgY : ∀ i, (Y i).FG)
include hX hY fgX fgY

@[poly] theorem poly_module_le : Poly Γ fun i => X i ≤ Y i := by
  exact ((Poly.zsup (poly_grp hX) (poly_grp hY) (fun i => fg_grp (fgX i))
    fun i => fg_grp (fgY i)).zeq (poly_grp hY) (fun i => (fg_grp (fgX i)).sup (fg_grp (fgY i)))
    fun i => fg_grp (fgY i)).congr_iff fun _ => sup_eq_right

@[poly] theorem poly_module_eq : Poly Γ fun i => X i = Y i :=
  ((poly_grp hX).zeq (poly_grp hY) (fun i => fg_grp (fgX i)) fun i => fg_grp (fgY i)).congr_iff
    fun _ => grp_injective.eq_iff

@[poly] theorem poly_module_sup : Poly Γ fun i => X i ⊔ Y i :=
  poly_of_grp (((poly_grp hX).zsup (poly_grp hY) (fun i => fg_grp (fgX i)) fun i => fg_grp (fgY i)).congr
    fun _ => (restrictScalars_sup ..).symm)

@[poly] theorem poly_module_relIndex : Poly Γ fun i => (X i).toAddSubgroup.relIndex (Y i).toAddSubgroup :=
  ((poly_grp hX).zrelIndex (poly_grp hY) (fun i => fg_grp (fgX i)) fun i => fg_grp (fgY i)).congr fun _ => rfl

end

theorem poly_reduceIn {r : Γ.ι → ℕ} {b : ∀ i, Fin (r i) → V i} (h0 : Poly Γ fun i => (0 : V i)) (hr : PolyU Γ r)
    (hb : Poly Γ b) (hX : Poly Γ X) (hx : Poly Γ x) (fg : ∀ i, (X i).FG) :
    Poly Γ fun i => reduceIn (b i) (X i) (x i) := poly_representZ h0 hr hb (poly_grp hX) hx fun i => fg_grp (fg i)

variable (act : PolySMul Γ K V)
include act

@[poly] theorem poly_pointwise_smul (hu : Poly Γ u) (hX : Poly Γ X) (fg : ∀ i, (X i).FG) :
    Poly Γ fun i => u i • X i := by
  exact poly_of_grp ((poly_grp hX).zsmul (by poly) fun i => fg_grp (fg i))

private theorem poly_frac_smul_module {I : ∀ i, Submodule (order (K i)) (K i)} (h0 : Poly Γ fun i => (0 : V i))
    (hI : Poly Γ I) (hX : Poly Γ X) (fgI : ∀ i, (I i).FG) (fgX : ∀ i, (X i).FG) : Poly Γ fun i => I i • X i :=
  poly_of_grp (act.grp_smul h0 (poly_grp hI).zBasis (poly_grp hX).zBasis
    (fun _ => (isBasis_zBasis (fg_grp (fgI _))).spannedLattice_eq) fun _ => span_eq_of_span_int
      (isBasis_zBasis (fg_grp (fgX _))).spannedLattice_eq)

@[poly] theorem poly_ideal_smul (h𝔞 : Poly Γ 𝔞) (hX : Poly Γ X) (fg : ∀ i, (X i).FG) : Poly Γ fun i => 𝔞 i • X i := by
  exact (poly_frac_smul_module act (poly_zero_of_module hX) (poly_toFrac h𝔞) hX (fun _ => fg_toFrac _) fg).congr
    fun _ => coeSubmodule_smul _

variable (h1 : Poly Γ fun i => (1 : K i))
include h1

@[poly] theorem poly_span_range {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
    {g : ∀ i, J i → V i} (h0 : Poly Γ fun i => (0 : V i)) (hg : Poly Γ g) :
    Poly Γ fun i => span (order (K i)) (Set.range (g i)) := by
  exact poly_of_grp (act.grp_span h0 (TableAlg.poly_basis h1) hg fun _ => span_basisQ)

@[poly] theorem poly_span_list {l : ∀ i, List (V i)} (h0 : Poly Γ fun i => (0 : V i)) (hl : Poly Γ l) :
    Poly Γ fun i => span (order (K i)) {y | y ∈ l i} :=
  (poly_span_range act h1 h0 hl.list_get).congr fun _ => congrArg _ (Set.range_list_get _)

omit [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [PCoord V] in
theorem poly_basisQ_smul (hx : Poly Γ x) : Poly Γ fun i k => basisQ (K i) k • x i := by
  have basis := TableAlg.poly_basis h1
  exact .lam basis.enum_of_fun ((act.le Ctx.Le.refl.ext).smul ((basis.weaken.app .var).resize
    (((PBd.const 9).mul h1.leafCount).weaken.of_le fun _ => TableAlg.leafCount_basis_le _)) hx.weaken)

theorem poly_divMod (h0 : Poly Γ fun i => (0 : V i)) (hX : Poly Γ X) (hx : Poly Γ x) (hy : Poly Γ y)
    (fg : ∀ i, (X i).FG) : Poly Γ fun i => divMod (X i) (x i) (y i) := by
  have multiples := poly_basisQ_smul act h1 hx
  exact poly_el h1 (poly_reduceInt (.zcomap_int (enum_dim h1) (poly_grp hX)
    (.latPoint_fin h0.weaken multiples.weaken .var) (fun i => fg_grp (fg i)) h0)
    (poly_solveUpTo h0 (enum_dim h1).un multiples (poly_grp hX) hy fun i => fg_grp (fg i)))

/-- The fractional ideal of all `a` with `a x ∈ X`, for a regular `x`. -/
@[poly] theorem poly_comap_toSpanSingleton (hX : Poly Γ X) (hx : Poly Γ x) (fg : ∀ i, (X i).FG)
    (regular : ∀ i, Function.Injective fun a : K i => a • x i) :
    Poly Γ fun i => (X i).comap ((LinearMap.toSpanSingleton (K i) _ (x i)).restrictScalars (order (K i))) := by
  exact poly_of_grp ((Poly.zcomap_rat (f := fun i => (LinearMap.toSpanSingleton (K i) _ (x i)).restrictScalars ℤ)
    h1.ring_zero (poly_zero_of_module hX) (poly_grp hX) ((act.le Ctx.Le.refl.ext).smul .var hx.weaken) regular
    fun i => fg_grp (fg i)).congr fun _ => Submodule.ext fun _ => .rfl)

@[poly] theorem poly_colon (hY : Poly Γ Y) (hX : Poly Γ X) (fgY : ∀ i, (Y i).FG) (fgX : ∀ i, (X i).FG) :
    Poly Γ fun i => (Y i).colon (X i) := by
  have h0 := poly_zero_of_module hX
  have count : PolyU Γ fun i => finrank ℤ (grp (X i)) := ((poly_grp hX).enum_zrank h0).un
  have count' : PolyU Γ fun i => finrank ℤ (grp (Y i)) := ((poly_grp hY).enum_zrank h0).un
  have zero : Poly Γ fun i => (0 : Fin (finrank ℤ (grp (X i))) → V i) := .pi_zero (.fin count) h0
  have basis : Poly Γ fun i => zgen (grp (X i)) := (poly_grp hX).zBasis
  have basis' : Poly Γ fun i => zgen (grp (Y i)) := (poly_grp hY).zBasis
  have image : Poly (Γ.all K) fun p j => p.2.1 • zgen (grp (X p.1)) j := by poly
  have copies := poly_copies h0 count count' basis'
  let f i : K i →ₗ[ℤ] Fin (finrank ℤ (grp (X i))) → V i :=
    .pi fun j => (LinearMap.toSpanSingleton (K i) (V i) (zgen (grp (X i)) j)).restrictScalars ℤ
  have preimage := Poly.zinf_comap (f := f) ((poly_grp (poly_frac_one h1)).congr fun _ => span_basisQ.symm)
    (zero.zspan_range copies (.fin (count.un_mul count'))) image (fun _ => fg_span (Set.finite_range _))
    (fun _ => fg_span (Set.finite_range _)) h1.ring_zero zero
  exact poly_of_toFrac (poly_of_grp (preimage.congr fun i => (grp_colon (fgY i) (fgX i)).symm))

end Modules

/-! ## Fractional ideals and lattices -/

section Fractional

variable {I J : ∀ i, Submodule (order (K i)) (K i)} {L L' : ∀ i, IdealLattice (K i)} {u x y : ∀ i, K i}

@[poly] theorem poly_frac_mul (hI : Poly Γ I) (hJ : Poly Γ J) (fgI : ∀ i, (I i).FG) (fgJ : ∀ i, (J i).FG) :
    Poly Γ fun i => I i * J i :=
  poly_grp_mul (poly_one_of_two (poly_one_of_frac hI) (poly_one_of_frac hJ)) hI hJ (fun i => fg_grp (fgI i))
    fun i => fg_grp (fgJ i)

@[poly] theorem poly_conjugate (hI : Poly Γ I) (fg : ∀ i, (I i).FG) : Poly Γ fun i => conjugate (I i) := by
  have h1 := poly_one_of_frac hI
  refine poly_of_grp (((Poly.zmap (poly_zero_of_module hI) (poly_grp hI) (poly_star .var) fun i =>
    fg_grp (fg i)).congr fun _ => (grp_conjugate _).symm).resize_small (small_generated h1
      (((poly_starMat h1).matrix_intCast.leafCount.add hI.leafCount).add (bd_dim h1))) fun i =>
        ⟨fg_grp (fg_conjugate (fg i)), star '' Set.range (zgen (grp (I i))), ?_, ?_⟩)
  · refine ((Ht.of_leafCount (ratM (starMat (K i)))).dot (ν := Fin (rank (K i)))
      (coordHt_leafCount (V := K) (fg_grp (fg i)))
      (by simpa using Nat.lt_two_pow_self.le)).mono ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, j, rfl⟩
    exact ⟨_, coordQ x, fun k => ⟨j, k, rfl⟩, fun k => ⟨x, hx, k, rfl⟩, congrFun (coordQ_star x) j⟩
  · conv_lhs => rw [grp_conjugate, ← show span ℤ _ = _ from (isBasis_zgen (fg_grp (fg i))).spannedLattice_eq, map_span]
    rfl

@[poly high] theorem poly_frac_smul (hu : Poly Γ u) (hI : Poly Γ I) (fg : ∀ i, (I i).FG) :
    Poly Γ fun i => u i • I i := by
  have h1 := poly_one_of_two hu.ring_one_of (poly_one_of_frac hI)
  refine poly_of_grp ((poly_grp (poly_pointwise_smul (V := K) (.self h1.weaken) hu hI fg)).resize_small
    (small_span h1 (hu.leafCount.add hI.leafCount))
    fun i => ⟨fg_grp (fg_pointwise_smul _ (fg i)), (u i * ·) '' Set.range (zgen (grp (I i))), ?_, ?_⟩)
  · exact ((HtOn.elem (u i)).mul (htOn_zBasis (grp (I i)))).mono fun _ ⟨y, hy, e⟩ => ⟨_, y, rfl, hy, e.symm⟩
  · change (grp (I i)).map (DistribSMul.toLinearMap ℤ (K i) (u i)) = _
    conv_lhs => rw [← show span ℤ _ = _ from (isBasis_zgen (fg_grp (fg i))).spannedLattice_eq, map_span]
    rfl

@[poly high] theorem poly_ideal_smul_frac {𝔞 : ∀ i, Ideal (order (K i))} (h𝔞 : Poly Γ 𝔞) (hI : Poly Γ I)
    (fg : ∀ i, (I i).FG) : Poly Γ fun i => 𝔞 i • I i :=
  (poly_frac_mul (poly_toFrac h𝔞) hI (fun _ => fg_toFrac _) fg).congr fun _ => coeSubmodule_smul _

@[poly high] theorem poly_frac_sup (hI : Poly Γ I) (hJ : Poly Γ J) (fgI : ∀ i, (I i).FG) (fgJ : ∀ i, (J i).FG) :
    Poly Γ fun i => I i ⊔ J i := by
  refine poly_of_grp ((poly_grp (poly_module_sup hI hJ fgI fgJ)).resize_small (small_generated (poly_one_of_two
    (poly_one_of_frac hI) (poly_one_of_frac hJ)) (hI.leafCount.add hJ.leafCount))
        fun i => ⟨fg_grp ((fgI i).sup (fgJ i)), _,
      (coordHt_leafCount (V := K) (fg_grp (fgI i))).union (coordHt_leafCount (V := K) (fg_grp (fgJ i))), ?_⟩)
  rw [span_union, show span ℤ _ = _ from (isBasis_zBasis (fg_grp (fgI i))).spannedLattice_eq,
    show span ℤ _ = _ from (isBasis_zBasis (fg_grp (fgJ i))).spannedLattice_eq, grp, restrictScalars_sup]

@[poly high] theorem poly_frac_span (hx : Poly Γ x) : Poly Γ fun i => span (order (K i)) {x i} := by
  exact poly_of_grp ((poly_grp_span hx.ring_one_of (hx.vecCons .vecEmpty) fun _ => orderGrp_eq).congr fun _ => by simp)

private theorem poly_parts (hL : Poly Γ L) :
    Poly Γ fun i => ((L i).ideal, (L i).weight, Ring.inverse (L i).weight) := hL.of_enc fun _ => rfl

@[poly] theorem poly_ideal (hL : Poly Γ L) : Poly Γ fun i => (L i).ideal := (poly_parts hL).fst

@[poly] theorem poly_weight (hL : Poly Γ L) : Poly Γ fun i => (L i).weight := (poly_parts hL).snd.fst

@[poly high] theorem poly_inverse_weight (hL : Poly Γ L) : Poly Γ fun i => Ring.inverse (L i).weight :=
  (poly_parts hL).snd.snd

theorem poly_idealLattice (hI : Poly Γ fun i => (L i).ideal) (hw : Poly Γ fun i => (L i).weight)
    (inverse : Poly Γ fun i => Ring.inverse (L i).weight) : Poly Γ L :=
  (hI.mk (hw.mk inverse)).of_enc fun _ => rfl

@[poly_fwd] theorem poly_one_of_idealLattice (hL : Poly Γ L) : Poly Γ fun i => (1 : K i) := (poly_weight hL).ring_one_of

@[poly] theorem poly_lattice_mul (hL : Poly Γ L) (hL' : Poly Γ L') (fg : ∀ i, (L i).ideal.FG)
    (fg' : ∀ i, (L' i).ideal.FG) : Poly Γ fun i => L i * L' i := by
  exact poly_idealLattice (poly_frac_mul (poly_ideal hL) (poly_ideal hL') fg fg')
    ((poly_weight hL).ring_mul (poly_weight hL'))
    (((poly_inverse_weight hL').ring_mul (poly_inverse_weight hL)).congr fun _ => (Ring.mul_inverse_rev ..).symm)

/-- The lattice `u⁻¹ L` for a unit `u`; its weight is `w / (u ū)`. -/
theorem poly_scale_inverse (hL : Poly Γ L) (hu : Poly Γ u) (inverse : Poly Γ fun i => Ring.inverse (u i))
    (unit : ∀ i, IsUnit (u i)) (fg : ∀ i, (L i).ideal.FG) : Poly Γ fun i => (L i).scale (Ring.inverse (u i)) :=
  poly_idealLattice (poly_frac_smul inverse (poly_ideal hL) fg)
    ((inverse.ring_mul (poly_star inverse)).ring_mul (poly_weight hL))
    (((poly_inverse_weight hL).ring_mul ((poly_star hu).ring_mul hu)).congr fun i => by
      rw [IdealLattice.weight_scale, Ring.mul_inverse_rev, Ring.mul_inverse_rev, Ring.inverse_star,
        Ring.inverse_inverse (unit i)])

@[poly] theorem poly_inner (hL : Poly Γ L) (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => (L i).inner (x i) (y i) :=
  TableAlg.poly_trace ((hx.ring_mul (poly_star hy)).ring_mul (poly_inverse_weight hL))

@[poly] theorem poly_short (hL : Poly Γ L) (hx : Poly Γ x) (fg : ∀ i, (L i).ideal.FG) :
    Poly Γ fun i => (L i).Short (x i) :=
  Poly.congr_iff (R := fun i => x i ∈ (L i).ideal ∧ x i * star (x i) = (L i).weight) (by poly)
    fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end Fractional

/-! ## Residue classes -/

section Residues

variable {𝔞 : ∀ i, Ideal (order (K i))} {a : ∀ i, order (K i)} {k : Γ.ι → ℕ}

theorem zDen_toFrac {i} (𝔞 : Ideal (order (K i))) : zDen (grp (toFrac 𝔞)) = 1 := by
  refine Nat.dvd_one.1 (zDen_dvd (fg_grp (fg_toFrac _)) ?_)
  rintro _ ⟨b, -, rfl⟩ j
  exact (mem_order_iff.1 b.2 j).imp fun _ e => (one_mul _).trans e

/-- The stored basis of an ideal of finite index is the HNF basis of the lattice of its coordinates. -/
private theorem num_idealMat {i} {𝔞 : Ideal (order (K i))} (finite : cardQuot 𝔞 ≠ 0) :
    (idealMat 𝔞).map Rat.num = hnfBasis (rank (K i)) (zInt 1 (grp (toFrac 𝔞))) := by
  have regular : (idealMat 𝔞).det ≠ 0 := abs_ne_zero.1 (cardQuot_eq_abs_det 𝔞 ▸ Nat.cast_ne_zero.2 finite)
  have full := finrank_grp_eq_rank (toFrac 𝔞)
    (.of_comp (basisQ (K i)).equivFun.toLinearMap (linearIndependent_rows_of_det_ne_zero regular)) (fg_toFrac 𝔞)
  have row (r) (e : r = rank (K i)) (P) (j : Fin (rank (K i))) :
      (List.ofFn fun l => zDiv (K i) 1 (hnfBasis r P l)).getD j 0 = zDiv (K i) 1 (hnfBasis (rank (K i)) P j) := by
    subst e
    simp
  ext j l
  have stored : fracBasis (toFrac 𝔞) j = zDiv (K i) 1 (hnfBasis (rank (K i)) (zInt 1 (grp (toFrac 𝔞))) j) := by
    rw [← row _ full, ← zDen_toFrac 𝔞]
    rfl
  rw [map_apply, idealMat, of_apply, stored]
  exact (congrArg Rat.num (congrFun ((qcoord (V := K i)).apply_symm_apply _) l)).trans (by simp)

/-- Modulo an ideal of finite index the coordinates are reduced by the HNF basis of the ideal. -/
private theorem reduceIdeal_eq {i} {𝔞 : Ideal (order (K i))} (finite : cardQuot 𝔞 ≠ 0) (a : order (K i)) :
    reduceIdeal 𝔞 a = el (basisZ (K i)) (reduceByRows ((idealMat 𝔞).map Rat.num) ((basisZ (K i)).repr a)) := by
  set P := (grp (toFrac 𝔞)).comap (latticePoint fun k => basisQ (K i) k • (1 : K i)) with hP
  have mem {z} : z ∈ P ↔ el (basisZ (K i)) z ∈ 𝔞 := by
    rw [mem_comap, latPoint_basisQ_smul, Subring.smul_def, smul_eq_mul, mul_one]
    exact coe_mem_toFrac
  have coords : zInt 1 (grp (toFrac 𝔞)) = P := Submodule.ext fun z => by
    have value : zDiv (K i) 1 z = el (basisZ (K i)) z :=
      (qcoord (V := K i)).symm_apply_eq.2 ((funext fun _ => by simp [ratV]).trans (coordQ_el z).symm)
    rw [mem, zInt, mem_comap, value]
    exact coe_mem_toFrac
  obtain ⟨hnf, basis⟩ := hnfBasis_spec_of_smul_mem (P := P) (Int.natCast_ne_zero.2 finite) fun z => mem.2 (by
    rw [map_zsmul, natCast_zsmul, nsmul_eq_mul]
    exact 𝔞.mul_mem_right _ (natCast_cardQuot_mem 𝔞))
  rw [num_idealMat finite, coords, reduceIdeal, divMod]
  refine congrArg _ ((hnf.existsUnique_rep ((basisZ (K i)).repr a)).unique
    ⟨(hnf.reduceByRows_spec _).1, basis.ge (mem.2 ?_)⟩ (hnf.reduceByRows_spec _))
  rw [map_sub, el_repr]
  exact neg_sub _ a ▸ neg_mem (reduceIdeal_sub_mem 𝔞 a)

private theorem poly_idealMat (h𝔞 : Poly Γ 𝔞) : Poly Γ fun i => idealMat (𝔞 i) :=
  ((poly_rankBasis (poly_grp (poly_toFrac h𝔞))).fun_map (φ := fun _ => coordQ) (TableAlg.poly_coord .var)).matrix_of

@[poly] theorem poly_reduceIdeal (h𝔞 : Poly Γ 𝔞) (ha : Poly Γ a) (finite : ∀ i, cardQuot (𝔞 i) ≠ 0) :
    Poly Γ fun i => reduceIdeal (𝔞 i) (a i) :=
  (poly_el_of (poly_zero_of_module (poly_toFrac h𝔞)) (.reduceByRows (by poly [poly_idealMat])
    ((poly_numV (TableAlg.poly_coord (poly_coe ha))).congr fun i => funext fun j => by
      rw [← coordQ, coordQ_coe]; exact Rat.num_intCast _))).congr fun i => (reduceIdeal_eq (finite i) _).symm

@[poly] theorem poly_cardQuot (h𝔞 : Poly Γ 𝔞) : Poly Γ fun i => cardQuot (𝔞 i) :=
  (((Poly.const 1).det (poly_idealMat h𝔞)).rat_abs.rat_num.int_natAbs.congr fun _ => by
    simp [← cardQuot_eq_abs_det]).resize_small (.nat_le_two_pow ((PBd.const 2).mul h𝔞.leafCount)) fun _ => cardQuot_le _

/-- Elements of `A` with small coordinates are small. -/
theorem small_order (h1 : Poly Γ fun i => (1 : K i)) {N : Γ.ι → ℕ} (hN : Poly Γ N) :
    Small Γ (fun i => order (K i)) fun i a => ∀ j, |(basisZ (K i)).repr a j| ≤ N i := by
  refine (TableAlg.small_coord h1 ((bd_dim h1).mul hN.leafCount)).of_leafCount_le fun i a h =>
    ⟨a, ⟨1, one_pos, Nat.one_le_two_pow, ?_⟩, le_rfl⟩
  rintro _ ⟨j, rfl⟩
  rw [← coordQ, coordQ_coe]
  exact tame_rat.2 ⟨⟨_, one_mul _⟩,
    Int.cast_abs.ge.trans (mod_cast (h j).trans (Nat.cast_le.2 (lt_two_pow_leafCount (N i)).le))⟩

private theorem small_reduced (h𝔞 : Poly Γ 𝔞) (finite : ∀ i, cardQuot (𝔞 i) ≠ 0) :
    Small Γ (fun i => order (K i)) fun i a => ∃ b, a = reduceIdeal (𝔞 i) b := by
  refine (small_order (poly_one_of_ideal h𝔞) (poly_cardQuot h𝔞)).mono ?_
  rintro i _ ⟨b, rfl⟩ j
  obtain ⟨nonneg, lt⟩ := repr_reduceIdeal_mem_Ico b (Nat.pos_of_ne_zero (finite i)) (natCast_cardQuot_mem _) j
  exact (abs_of_nonneg nonneg).trans_le lt.le

@[poly] theorem poly_powMod (h𝔞 : Poly Γ 𝔞) (ha : Poly Γ a) (hk : Poly Γ k) (finite : ∀ i, cardQuot (𝔞 i) ≠ 0) :
    Poly Γ fun i => powMod (𝔞 i) (a i) (k i) :=
  poly_binPow (mul := fun i y z => reduceIdeal (𝔞 i) (y * z)) (by poly)
    ((small_reduced h𝔞 finite).mono fun _ _ ⟨_, _, e⟩ => ⟨_, e⟩) (by poly) ha hk

@[poly] theorem poly_prodPowMod {l : ∀ i, List (order (K i) × ℕ)} (h𝔞 : Poly Γ 𝔞) (hl : Poly Γ l)
    (finite : ∀ i, cardQuot (𝔞 i) ≠ 0) : Poly Γ fun i => prodPowMod (𝔞 i) (l i) := by
  let f i (p : order (K i) × ℕ) (y : order (K i)) := reduceIdeal (𝔞 i) (powMod (𝔞 i) p.1 p.2 * y)
  have start : Poly Γ fun i => reduceIdeal (𝔞 i) 1 :=
    poly_reduceIdeal h𝔞 (poly_one_order (poly_one_of_ideal h𝔞)) finite
  have round : Poly (Γ.all fun i => (order (K i) × ℕ) × order (K i)) fun p => f p.1 p.2.1.1 p.2.1.2 :=
    poly_reduceIdeal h𝔞.weaken
      ((poly_powMod h𝔞.weaken Poly.var.fst.fst Poly.var.fst.snd fun p => finite p.1).ring_mul Poly.var.snd)
      fun p => finite p.1
  have reduced (i) (v : List (order (K i) × ℕ)) : ∃ b, v.foldr (f i) (reduceIdeal (𝔞 i) 1) = reduceIdeal (𝔞 i) b := by
    cases v
    exacts [⟨1, List.foldr_nil⟩, ⟨_, List.foldr_cons⟩]
  have product : Poly Γ fun i => (l i).foldr (f i) (reduceIdeal (𝔞 i) 1) :=
    .foldr hl start round.ofAll ((small_reduced h𝔞 finite).mono fun i _ ⟨_, v, _, e⟩ => e ▸ reduced i v)
  exact product.congr fun _ => rfl

end Residues

end QL.LS
