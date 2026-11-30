/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.Input.Bits
public import QL.P01.Data.Poly.Mod
import QL.Algo.Lattice.Given.Sizes
import QL.Algo.Lattice.Given.Enc
import QL.Lattice.Hermitian.Basic
import QL.P01.Data.Input.Entries

/-! # The encoding of saturated submodules (Definition C.2)

The programs hold a module by its HNF basis in the coordinates of `E^r`; the printed encoding is computed from it. -/

public section

namespace QL

open NumberField Module Matrix

namespace LatData

variable {E ι : Type} [Field E] [NumberField E] [QCoord E] [Fintype ι] [DecidableEq ι] [Enumeration ι] (U : LatData E ι)

theorem isZBasis_zBasis : IsZBasis U.lat.carrierModule U.zBasis := by
  have e : U.zBasis = (fun p : U.ZIdx => (Pi.single p.1 (idealBasis _ p.2) : ι → E)) ∘ Enumeration.equiv U.ZIdx := rfl
  refine ⟨e ▸ (Pi.linearIndependent_single (fun i => idealBasis (U.ideal i)) fun i =>
    (isBasis_zBasis (fg_restrictScalars (fg_coe_ideal _))).indep).comp _ (Equiv.injective _), ?_⟩
  rw [e, spannedLattice_comp_of_surjective _ (Equiv.surjective _)]
  refine .trans ?_
    (Submodule.iSup_map_single (R := ℤ) (p := fun j => (U.ideal j : Submodule (𝓞 E) E).restrictScalars ℤ))
  refine .trans ?_ (iSup_congr fun j => congrArg (Submodule.map _) (span_int_zb (fg_coe_ideal (U.ideal j))))
  simp only [Submodule.map_span, ← Submodule.span_iUnion]
  exact congrArg _ (Set.ext fun _ => by simp)

theorem card_zIdx_le : Enumeration.card U.ZIdx ≤ QCoord.dim (ι → E) := by
  have indep := U.isZBasis_zBasis.indep.map' (qcoord (V := ι → E)).toLinearMap (LinearEquiv.ker _)
  simpa using indep.fintype_card_le_finrank

variable {U} (W : U.lat.Saturated)

theorem map_relSub : (relSub W).map (latticePoint U.zBasis) = W.1.restrictScalars ℤ :=
  Submodule.map_comap_eq_self fun _ hx => U.isZBasis_zBasis.mem_iff.1 (W.2.le hx)

/-- As `W` is saturated, these are the relations between the components orthogonal to `W_E`. -/
theorem relSub_eq_relations [IsTotallyReal E] :
    relSub W = LinearMap.ker (latticePoint fun j => (1 - projOf W.span) *ᵥ U.zBasis j) := Submodule.ext fun z => by
  have mem : latticePoint U.zBasis z ∈ U.lat.carrierModule := U.isZBasis_zBasis.mem_iff.2 ⟨z, rfl⟩
  have value : (1 - projOf W.span).mulVecLin (latticePoint U.zBasis z) =
      latticePoint (fun j => (1 - projOf W.span) *ᵥ U.zBasis j) z :=
    map_latticePoint ((1 - projOf W.span).mulVecLin.restrictScalars ℤ) U.zBasis z
  rw [LinearMap.mem_ker, ← value, ← LinearMap.mem_ker, ker_one_sub_projOf]
  exact ⟨fun h => Submodule.subset_span h, fun h => (congrArg Subtype.val W.saturatedCut_span).le ⟨mem, h⟩⟩

theorem relHNF_spec : IsHNF (relHNF W) ∧ IsZBasis W.1 (relVec W) := by
  have h := hnfBasis_spec (P := relSub W) rfl
  refine ⟨h.1, (LinearIndependent.iff_fractionRing ℤ ℚ).1 (h.1.linearIndependent.map' (latticePoint U.zBasis)
    (LinearMap.ker_eq_bot.2 (U.isZBasis_zBasis.indep.restrict_scalars' ℤ).fintypeLinearCombination_injective)), ?_⟩
  rw [← map_relSub]
  exact (map_eq_span_zgen (Submodule.FG.of_finite) _).symm

theorem span_relVec : Submodule.span E (Set.range (relVec W)) = W.span := by
  rw [← linearSpan_spannedLattice, (relHNF_spec W).2.spannedLattice_eq]
  rfl

section
variable (U) (S : Submodule E (ι → E))

theorem mem_rows_written : {x | x ∈ U.rows (U.written S)} = Set.range (relVec (U.lat.saturatedCut S)) := by
  ext x
  simp [rows, written, relVec, List.getD_eq_getElem?_getD]

theorem length_rows_written : (U.rows (U.written S)).length ≤ Enumeration.card U.ZIdx := by
  rw [rows, List.length_map, written, List.length_ofFn]
  exact finrank_le_dim _

theorem written_bot : U.written ⊥ = [] :=
  List.map_eq_nil_iff.1 (List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    obtain ⟨j, rfl⟩ := (U.mem_rows_written ⊥).le hx
    have mem : relVec (U.lat.saturatedCut ⊥) j ∈ (U.lat.saturatedCut ⊥).span :=
      (span_relVec _).le (Submodule.subset_span ⟨j, rfl⟩)
    exact (relHNF_spec _).2.indep.ne_zero j ((U.lat.span_saturatedCut ⊥).le mem))

theorem relSub_top : relSub (U.lat.saturatedCut ⊤) = ⊤ := eq_top_iff.2 fun z _ =>
  ⟨U.isZBasis_zBasis.mem_iff.2 ⟨z, rfl⟩, trivial⟩

theorem getD_written (j : Fin (finrank ℤ (relSub (U.lat.saturatedCut S)))) (l : Fin (Enumeration.card U.ZIdx)) :
    ((U.written S).getD j []).getD l 0 = relHNF (U.lat.saturatedCut S) j l := by
  rw [written]
  generalize relHNF (U.lat.saturatedCut S) = H
  simp [List.getD_eq_getElem?_getD]

/-- A returned submodule is read back. -/
@[simp] theorem read_written : U.read (U.written S) = S := by
  rw [read, mem_rows_written, span_relVec, HermitianLattice.span_saturatedCut]

instance : Enc.Injective U.Sub := ⟨fun S S' e =>
  (U.read_written S).symm.trans ((congrArg U.read (Enc.Injective.inj e)).trans (U.read_written S'))⟩

theorem span_rows_written : Submodule.span (𝓞 E) {x | x ∈ U.rows (U.written S)} = U.lat.intersection S := by
  rw [mem_rows_written, ← linearSpan_spannedLattice, (relHNF_spec _).2.spannedLattice_eq]
  exact Submodule.span_eq _

/-- The first vector of the HNF basis. -/
theorem head_rows_written (ne : S ≠ ⊥) :
    (U.rows (U.written S)).headD 0 ∈ S ∧ (U.rows (U.written S)).headD 0 ≠ 0 := by
  have span : Submodule.span E _ = S := U.read_written S
  have first : (U.rows (U.written S)).headD 0 ∈ {x | x ∈ U.rows (U.written S)} := by
    rcases e : U.rows (U.written S) with _ | ⟨y, l⟩
    · exact (ne (span.symm.trans (by simp [e]))).elim
    · simp
  refine ⟨span.le (Submodule.subset_span first), ?_⟩
  obtain ⟨j, e⟩ := (U.mem_rows_written S).le first
  exact e ▸ (relHNF_spec _).2.indep.ne_zero j

end

theorem relBasis_spec : LinearIndependent E (relBasis W) ∧ Submodule.span E (Set.range (relBasis W)) = W.span :=
  ⟨linearIndepOn_indepRows _,
    ((congrArg _ (Set.image_eq_range ..).symm).trans (span_indepRows _)).trans (span_relVec W)⟩

theorem basisOf_spec (S : Submodule E (ι → E)) :
    LinearIndependent E (U.basisOf S).get ∧ Submodule.span E {x | x ∈ U.basisOf S} = S := by
  have ⟨indep, span⟩ := relBasis_spec (U.lat.saturatedCut S)
  refine ⟨?_, ?_⟩
  · have order := List.nodup_iff_injective_get.1 (Enumeration.nodup (ι := indepRows E (relVec (U.lat.saturatedCut S))))
    have len : (U.basisOf S).length = _ := List.length_map ..
    convert indep.comp _ (order.comp (Fin.cast_injective len)) using 1
    exact funext fun j => List.getElem_map _
  · exact (congrArg _ (Set.ext fun x => by simp [basisOf, Enumeration.complete])).trans
      (span.trans (HermitianLattice.span_saturatedCut S))

/-- PAPER. (Canonical encoding) (after Definition C.2), for a saturated submodule of a lattice with a given encoding. -/
theorem bits_relHNF_eq (W : U.lat.Saturated) {n : ℕ} {H : Matrix (Fin n) (Fin (Enumeration.card U.ZIdx)) ℤ}
    (hH : IsHNF H) (e' : rowSpan H = relSub W) : bits H = bits (relHNF W) := by
  have h := hnfBasis_spec (P := relSub W) rfl
  obtain rfl : n = _ := by rw [← hH.finrank_rowSpan, e']
  rw [hH.eq_of_rowSpan_eq h.1 (e'.trans h.2.symm)]; rfl

omit [QCoord E] [DecidableEq ι] [Enumeration ι] in
/-- Definition C.2: the space `W_E` of the given submodule is spanned by `l`. -/
theorem span_given (l : List (ι → E)) : (U.given l).span = .span E {y | y ∈ l} :=
  (U.lat.span_intersection _).trans (by rw [HermitianLattice.Full.span_eq, top_inf_eq])

section
variable {k : ℕ} {U : LatData (EN k) ι}

/-- The HNF basis as a basis of the group `W`. -/
@[expose] noncomputable def hnfZBasis (W : U.lat.Saturated) :
    Basis (Fin (finrank ℤ (relSub W))) ℤ (W.1.restrictScalars ℤ) :=
  (relHNF_spec W).2.toBasis

/-- Proof of C.6 (b), (c): the `ℤ`-basis of `M` identifies `W` with a subgroup of rank `g N` of `ℤ^l`. -/
theorem finrank_relSub (W : U.lat.Saturated) : finrank ℤ (relSub W) = moduleRank W.1 * 2 ^ k :=
  ((finrank_eq_card_basis (hnfZBasis W)).trans (Fintype.card_fin _)).symm.trans
    ((zrk_eq (U.lat.fg_of_le W.2.le)).trans (by rw [finrank_EN]))

variable (U) in
theorem length_written_div (S : Submodule (EN k) (ι → EN k)) : (U.written S).length / 2 ^ k = finrank (EN k) S := by
  rw [written, List.length_ofFn, finrank_relSub, HermitianLattice.rk_saturatedCut, Nat.mul_div_cancel _ k.two_pow_pos]

end

/-- The height of the `ℤ`-basis of `M`, whose entries are zero or members of the bases of the `𝔞_i`. -/
theorem ht_zBasis {k : ℕ} [Enc ι] (U : LatData (EN k) ι) : Ht (2 ^ k + bits U) (of U.zBasis) := by
  refine (((piNear_bits U.ne).htOn.of_le (Nat.add_le_add_left (Nat.le_add_right ..) _)).or_one_or_zero).ht fun p a => ?_
  refine ⟨_, ⟨_, (Enumeration.equiv U.ZIdx p).2, rfl⟩, ?_⟩
  rw [of_apply, zBasis, Pi.single_apply]
  split <;> simp

/-- The entries of the vectors of the HNF basis. -/
theorem ht_relVec {k : ℕ} [Enc ι] {U : LatData (EN k) ι} (W : U.lat.Saturated) :
    Ht (leafCount (relHNF W) + (2 ^ k + bits U) + Enumeration.card U.ZIdx) (of (relVec W)) :=
  ((Ht.intCast (abs_entry_le_leafCount (relHNF W))).mul' U.ht_zBasis).sub fun j a =>
    ⟨j, a, by simp [relVec, latticePoint_apply, mul_apply]⟩

/-- The entries of the vectors that a table of integers names. -/
theorem ht_rows {k : ℕ} [Enc ι] (U : LatData (EN k) ι) (H : List (List ℤ)) :
    Ht (leafCount H + (2 ^ k + bits U) + Enumeration.card U.ZIdx) (of (U.rows H).get) := by
  have entries (r) (hr : r ∈ H) (l : ℕ) : |r.getD l 0| ≤ 2 ^ leafCount H := by
    obtain short | long := lt_or_ge l r.length
    · rw [List.getD_eq_getElem _ _ short]
      exact abs_le_of_leafCount ((leafCount_le_of_mem (List.getElem_mem _)).trans (leafCount_le_of_mem hr))
    · rw [List.getD_eq_default _ _ long]
      positivity
  have table :
      Ht (leafCount H) ((of fun (j : Fin H.length) (l : Fin (Enumeration.card U.ZIdx)) => (H.get j).getD l 0).map
      (Int.cast : ℤ → EN k)) := .intCast fun j l => entries _ (H.get_mem j) l
  refine (table.mul' U.ht_zBasis).sub fun j a =>
    ⟨j.cast (List.length_map ..), a, (congrFun (List.getElem_map _) a).trans ?_⟩
  simp only [latticePoint_apply, Finset.sum_apply, zsmul_eq_mul, mul_apply]
  rfl

end LatData

variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι κ : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Enumeration (κ i)]
  [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] {U : ∀ i, LatData (EN (k i)) (ι i)} {W : ∀ i, (U i).lat.Saturated}
  (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ ι)
include hk hι

theorem PBd.card_zIdx : PBd Γ fun i => Enumeration.card (U i).ZIdx :=
  (PBd.vec_dim hk hι).of_le fun i => (U i).card_zIdx_le

namespace Poly

variable [∀ i, Enc.Injective (ι i)] (hU : Poly Γ U)
include hU

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
private theorem enum_zIdx : PolyEnum Γ fun i => (U i).ZIdx := by poly [enum_idealBasis]

/-- The positions in the `ℤ`-basis of `M`. -/
theorem enum_zBasis : PolyEnum Γ fun i => Fin (Enumeration.card (U i).ZIdx) :=
  .fin (resize (enum_zIdx hk hι hU).enumCard (PBd.card_zIdx hk hι).leafCount_un)

theorem data_zBasis : Poly Γ fun i => (U i).zBasis := by
  have bases : Poly Γ fun i j => QL.idealBasis ((U i).ideal j) :=
    lam hι (idealBasis hk.weaken ((LatData.poly_ideal hU).weaken.app var))
  have computed := fun_equiv (lam
    (f := fun i (p : (U i).ZIdx) => (Pi.single p.1 (QL.idealBasis _ p.2) : ι i → EN (k i))) (enum_zIdx hk hι hU)
    (pi_single hι.weaken var.sigma_fst ((bases.weaken.app var.sigma_fst).app (PolyT.tl var))
      (en_one hk).ring_zero.weaken))
  have entries := Small.htOn (en_one hk) (hk.bd.add hU.bits_bd) fun i => (U i).ht_zBasis
  exact computed.resize_small (.finPi (.card_zIdx hk hι) (.pi hι entries)) fun _ p a => ⟨p, a, rfl⟩

section Basis
variable (basis : Poly Γ fun i => (U i).zBasis) {S : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))}
include basis

/-- Definition C.2: the HNF basis by which an algorithm returns the saturated submodule `M ∩ S` is computed from its
span `S`. -/
private theorem relHNF_cut (hS : Poly Γ S) : Poly Γ fun i => LatData.relHNF ((U i).lat.saturatedCut (S i)) := by
  have hJ := enum_zBasis hk hι hU
  have hc := hι.card_bd
  have size := hS.leafCount
  have components : Poly Γ fun i j => (1 - QL.projOf (S i)) *ᵥ (U i).zBasis j :=
    ((matrix_one (en_one hk) hι).matrix_sub hS.projOf).share fun away => lam hJ.weaken
      (mulVec (.en_one hk.weaken⁺) away.weaken (basis.weaken.weaken.app var))
  have height i := (Ht.of_leafCount (QL.projOf (S i))).one_sub.coordHt_mulVec (U i).ht_zBasis
  refine ((vec_relations hk hι hJ (.card_zIdx hk hι) components (by poly) height).congr fun i => ?_).hnfOf
  rw [LatData.relSub_eq_relations, HermitianLattice.span_saturatedCut]

private theorem relVec (hH : Poly Γ fun i => LatData.relHNF (W i)) : Poly Γ fun i => LatData.relVec (W i) := by
  have count := PBd.card_zIdx (U := U) hk hι
  have digits := hk.bd.add hU.bits_bd
  have vectors : Poly Γ fun i => LatData.relVec (W i) :=
    lam hH.enum_of_matrix (latPoint_fin (vec_zero hk hι).weaken basis.weaken
      (hH.weaken.matrix_app var))
  exact resize_small vectors (.finPi (count.of_le fun _ => finrank_le_dim _)
    (.pi hι (.htOn (en_one hk) (by poly) fun i => LatData.ht_relVec (W i)))) fun _ j a => ⟨j, a, rfl⟩

/-- Definition C.2: the basis of `W_E` by which a returned submodule is given to an algorithm. -/
private theorem relBasis (hH : Poly Γ fun i => LatData.relHNF (W i)) : Poly Γ fun i => LatData.relBasis (W i) := by
  have h := relVec hk hι hU basis hH
  have rows := indepRows (en_one hk) h
  exact h.restrict (.subtype h.enum_of_fun (finset_mem var rows.weaken))

/-- The basis of `S` is selected from the HNF basis. -/
private theorem basisOf_of_relHNF (hH : Poly Γ fun i => LatData.relHNF ((U i).lat.saturatedCut (S i))) :
    Poly Γ fun i => (U i).basisOf (S i) := by
  have selected := relBasis hk hι hU basis hH
  have height := (hH.leafCount.add (hk.bd.add hU.bits_bd)).add (PBd.card_zIdx (U := U) hk hι)
  have entries := Small.htOn (en_one hk) height fun i => LatData.ht_relVec ((U i).lat.saturatedCut (S i))
  have few i : ((U i).basisOf (S i)).length ≤ Fintype.card (ι i) := by
    simpa using ((U i).basisOf_spec (S i)).1.fintype_card_le_finrank
  refine (selected.enum_of_fun.list_map (selected.weaken.app var)).resize_small
    ((Small.pi hι entries).list hι.card_bd) fun i => ⟨few i, fun x hx a => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨j, a, rfl⟩

theorem data_written_of (hS : Poly Γ S) : Poly Γ fun i => (U i).written (S i) :=
  ((relHNF_cut hk hι hU basis hS).rows.fun_map (φ := fun _ => List.ofFn) var.ofFn_fun).ofFn_fun

end Basis

@[poly] theorem data_written {S : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))} (hS : Poly Γ S) :
    Poly Γ fun i => (U i).written (S i) := by
  exact (data_zBasis hk hι hU).share fun basis => data_written_of hk.weaken hι.weaken hU.weaken basis hS.weaken

@[poly] theorem data_rows {H : Γ.ι → List (List ℤ)} (hH : Poly Γ H) : Poly Γ fun i => (U i).rows (H i) := by
  have basis := data_zBasis hk hι hU
  exact hH.list_map (latPoint_fin (vec_zero hk hι).weaken basis.weaken
    (lam (enum_zBasis hk hι hU).weaken (by poly)))

omit hU in
@[poly] theorem mod_span_list {l : ∀ i, List (ι i → EN (k i))} (hl : Poly Γ l) :
    Poly Γ fun i => Submodule.span (ON (k i)) {x | x ∈ l i} :=
  (mod_span_range hk hι hl.list_get).congr fun i => by rw [Set.range_list_get]

omit [∀ i, Enc.Injective (ι i)] in
/-- The height in `LatData.ht_rows`. -/
private theorem rows_height {H : Γ.ι → List (List ℤ)} (hH : Poly Γ H) :
    PBd Γ fun i => QL.leafCount (H i) + (2 ^ k i + bits (U i)) + Enumeration.card (U i).ZIdx := by poly [PBd.card_zIdx]

private theorem read_of_rows {H : Γ.ι → List (List ℤ)} (hH : Poly Γ H) (rows : Poly Γ fun i => (U i).rows (H i))
    (count : PolyU Γ fun i => ((U i).rows (H i)).length) : Poly Γ fun i => (U i).read (H i) :=
  (span_rows hk hι (.fin count) rows.list_get (rows_height hk hι hU hH) fun i => (U i).ht_rows (H i)).congr
    fun i => by rw [Set.range_list_get, LatData.read]

@[poly] theorem data_read {H : Γ.ι → List (List ℤ)} (hH : Poly Γ H) : Poly Γ fun i => (U i).read (H i) :=
  read_of_rows hk hι hU hH (data_rows hk hι hU hH) (hH.un_length.congr fun _ => congrArg _ (List.length_map _).symm)

@[poly] theorem data_basisOf {S : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))} (hS : Poly Γ S) :
    Poly Γ fun i => (U i).basisOf (S i) := by
  exact (data_zBasis hk hι hU).share fun basis => basisOf_of_relHNF hk.weaken hι.weaken hU.weaken basis
    (relHNF_cut hk.weaken hι.weaken hU.weaken basis hS.weaken)

/-- The HNF basis is computed from the span. -/
theorem data_hold {S : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))} (hS : Poly Γ S) :
    Poly Γ fun i => (U i).hold (S i) := (data_written hk hι hU hS).of_enc fun _ => rfl

omit hk hι hU [∀ i, Enc.Injective (ι i)] [∀ i, Enc (ι i)] in
/-- The HNF basis of `0` is empty. -/
theorem data_hold_bot : Poly Γ fun i => (U i).hold ⊥ :=
  (nil (α := fun _ => List ℤ)).of_enc fun i => congrArg enc (U i).written_bot.symm

/-- The HNF basis of `M` is that of the group of all coordinate vectors. -/
theorem data_hold_top : Poly Γ fun i => (U i).hold ⊤ :=
  have basis := ((ztop (enum_zBasis hk hι hU)).congr fun i => (U i).relSub_top.symm).hnfOf
  (basis.rows.fun_map (φ := fun _ => List.ofFn) var.ofFn_fun).ofFn_fun.of_enc fun _ => rfl

section
variable {S : ∀ i, (U i).Sub} (hS : Poly Γ S)
include hS

omit hk hι hU [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] in
/-- The HNF basis is the string that is held. -/
theorem sub_written : Poly Γ fun i => (U i).written (S i) := hS.of_enc fun _ => rfl

omit hU [∀ i, Enc.Injective (ι i)] in
/-- The rank is read off the number of rows. -/
theorem sub_rank : PolyU Γ fun i => finrank (EN (k i)) (S i).span :=
  ((hS.sub_written.un_length.un_div hk.toPoly).congr fun i => congrArg _ ((U i).length_written_div _)).resize
    (hι.card_bd.of_le fun _ => (Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card _)).leafCount_un

/-- The vectors of the HNF basis. -/
theorem sub_rows : Poly Γ fun i => (U i).rows ((U i).written (S i)) := by
  have entries := Small.htOn (en_one hk) (rows_height hk hι hU hS.sub_written) fun i => (U i).ht_rows _
  refine (data_rows hk hι hU hS.sub_written).resize_small ((Small.pi hι entries).list (.card_zIdx hk hι))
    fun i => ⟨(U i).length_rows_written _, fun x hx a => ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hx
  exact ⟨j, a, rfl⟩

/-- The space that the vectors of the HNF basis span. -/
theorem sub_span_of (rows : Poly Γ fun i => (U i).rows ((U i).written (S i))) : Poly Γ fun i => (S i).span :=
  have count := (PBd.card_zIdx hk hι).of_le fun i => (U i).length_rows_written (S i)
  (read_of_rows hk hι hU hS.sub_written rows (rows.un_length.resize count.leafCount_un)).congr
    fun i => (U i).read_written _

@[poly] theorem sub_span : Poly Γ fun i => (S i).span :=
  (sub_rows hk hι hU hS).share fun rows => sub_span_of hk.weaken hι.weaken hU.weaken hS.weaken rows

private theorem sub_relHNF : Poly Γ fun i => LatData.relHNF ((U i).lat.saturatedCut (S i)) := by
  have rows := hS.sub_written
  have count : PolyU Γ fun i => finrank ℤ (LatData.relSub ((U i).lat.saturatedCut (S i))) :=
    (rows.un_length.congr fun _ => congrArg _ List.length_ofFn).resize
      ((PBd.card_zIdx hk hι).of_le fun _ => finrank_le_dim _).leafCount_un
  have entries : Poly Γ fun i (j : Fin (finrank ℤ (LatData.relSub ((U i).lat.saturatedCut (S i)))))
      (l : Fin (Enumeration.card (U i).ZIdx)) => (((U i).written (S i)).getD j []).getD l 0 :=
    lam (.fin count) (lam (enum_zBasis hk hι hU).weaken
      ((rows.weaken.weaken.list_getD var.weaken.fin_val nil).list_getD var.fin_val (const 0)))
  have short : Small Γ (fun _ => ℤ) fun i z => QL.leafCount z ≤ QL.leafCount ((U i).written (S i)) :=
    .of_le rows.leafCount fun _ _ => id
  refine (entries.matrix_of.congr fun i => Matrix.ext ((U i).getD_written _)).resize_small
    (short.matrix (.fin count) (enum_zBasis hk hι hU)) fun i j l => ?_
  exact (leafCount_le_of_mem (List.mem_ofFn.2 ⟨l, rfl⟩)).trans (leafCount_le_of_mem (List.mem_ofFn.2 ⟨j, rfl⟩))

omit hU hS in
/-- The module that the vectors of the HNF basis generate. -/
theorem sub_cut_of (rows : Poly Γ fun i => (U i).rows ((U i).written (S i))) :
    Poly Γ fun i => (U i).lat.intersection (S i).span :=
  (mod_span_list hk hι rows).congr fun i => (U i).span_rows_written _

end

/-- Definition C.2: the bases by which returned submodules are given to an algorithm. -/
theorem sub_basesOf {l : ∀ i, List (U i).Sub} (hl : Poly Γ l) : Poly Γ fun i => (l i).map (U i).basisOf :=
  (data_zBasis hk hι hU).share fun basis => hl.weaken.list_map (basisOf_of_relHNF hk.weaken⁺ hι.weaken⁺ hU.weaken⁺
    basis.weaken (sub_relHNF hk.weaken⁺ hι.weaken⁺ hU.weaken⁺ var))

omit hU in
/-- Definition C.2: a saturated submodule that is given by a basis, or by generators, of `W_E`; the module `M` is at
hand. -/
theorem data_given {l : ∀ i, List (ι i → EN (k i))} (whole : Poly Γ fun i => (U i).lat.carrierModule) (hl : Poly Γ l) :
    Poly Γ fun i => (U i).given (l i) :=
  have height i : Ht _ (of (l i).get) := (htOn_entries (l i)).ht fun j a => ⟨_, List.get_mem .., a, rfl⟩
  have card := hι.card_bd
  (mod_inf_of_ht hk hι (fun i => (height i).one_sub_projOf_span) whole
    (span_rows hk hι (.fin hl.un_length) hl.list_get hl.leafCount height) (by poly)).of_enc
      fun i => by rw [LatData.given, ← Set.range_list_get]; rfl

end Poly

end QL
