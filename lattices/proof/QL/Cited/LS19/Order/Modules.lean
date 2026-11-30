/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.ZModule.Size
public import QL.Cited.LS19.Order.Compute
import QL.LinAlg.Matrix.Inverse

/-! # Computing with modules and ideals over a CM-order

A finitely generated `A`-submodule of a `K`-module `V` is given by the HNF basis of its additive group, an ideal of
`A` by its image in `K`. This is the "linear algebra over `ℤ`" of LS19. -/

public section

namespace QL.LS

open Module Matrix Submodule
open scoped Pointwise

/-! ## Subgroups of a rational vector space -/

section Groups

variable {M : Type} [AddCommGroup M] {r : ℕ}

/-- Coefficients `z` with `∑ z l • g l - v ∈ N`, if there are any. -/
@[expose] noncomputable def solveUpTo [ZGen M] [LawfulZGen M] (g : Fin r → M) (N : Submodule ℤ M) (v : M) : Fin r → ℤ :=
  fun l => intSolve (Sum.elim g (zgen N) ∘ finSumFinEquiv.symm) v (.castAdd _ l)

theorem latPoint_solveUpTo_sub_mem [ZGen M] [LawfulZGen M] {g : Fin r → M} {N : Submodule ℤ M} (hN : N.FG) {v : M}
    (h : ∃ z, latticePoint g z - v ∈ N) : latticePoint g (solveUpTo g N v) - v ∈ N := by
  obtain ⟨z, hz⟩ := h
  rw [← N.neg_mem_iff, neg_sub] at hz ⊢
  exact (isBasis_zgen hN).spannedLattice_eq.le (sub_latticePoint_intSolve_mem finSumFinEquiv.symm (mem_sup.2
    ⟨_, mem_span_iff_latticePoint.2 ⟨z, rfl⟩, _, (isBasis_zgen hN).spannedLattice_eq.ge hz, add_sub_cancel ..⟩))

/-- An element of `D` that is `v` modulo `J`, if there is one. -/
@[expose] noncomputable def meetMod [ZGen M] [LawfulZGen M] (D J : Submodule ℤ M) (v : M) : M := latticePoint (zgen D)
    (solveUpTo (zgen D) J v)

theorem meetMod_mem [ZGen M] [LawfulZGen M] {D : Submodule ℤ M} (hD : D.FG) (J v) : meetMod D J v ∈ D :=
  (isBasis_zgen hD).latticePoint_mem _

theorem meetMod_sub_mem [ZGen M] [LawfulZGen M] {D J : Submodule ℤ M} (hD : D.FG) (hJ : J.FG) {v : M}
    (h : ∃ x ∈ D, x - v ∈ J) : meetMod D J v - v ∈ J :=
  have ⟨x, hx, mem⟩ := h
  latPoint_solveUpTo_sub_mem hJ ⟨zCoord D x, by rwa [(isBasis_zgen hD).latticePoint_intSolve hx]⟩

variable {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] {X : Submodule ℤ V}

theorem span_rankBasis_dim (hX : X.FG) : span ℤ (Set.range (rankBasis (QCoord.dim V) X)) = X :=
  span_rankBasis hX (finrank_le_qdim X)

theorem span_rat_rankBasis [X.IsLattice ℚ] : span ℚ (Set.range (rankBasis (QCoord.dim V) X)) = ⊤ := by
  rw [← span_span_of_tower ℤ, span_rankBasis_dim IsLattice.fg, IsLattice.span_eq_top]

theorem linearIndependent_rankBasis_dim [X.IsLattice ℚ] : LinearIndependent ℚ (rankBasis (QCoord.dim V) X) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank span_rat_rankBasis.ge
    (by rw [(qcoord (V := V)).finrank_eq, finrank_fin_fun, Fintype.card_fin])

/-- The coordinates of `x` in the HNF basis of the lattice `X`. -/
@[expose] noncomputable def latticeCoords (X : Submodule ℤ V) (x : V) : Fin (QCoord.dim V) → ℚ :=
  qcoord x ᵥ* (of fun i => qcoord (rankBasis _ X i))⁻¹

theorem sum_latticeCoords [X.IsLattice ℚ] (x : V) : ∑ i, latticeCoords X x i • rankBasis _ X i = x := by
  have unit : IsUnit (of fun i => qcoord (rankBasis _ X i)) := linearIndependent_rows_iff_isUnit.1
    (linearIndependent_rankBasis_dim.map' qcoord.toLinearMap (LinearEquiv.ker _))
  refine qcoord.injective ?_
  calc _ = latticeCoords X x ᵥ* of fun i => qcoord (rankBasis _ X i) := by
        ext j
        simp [vecMul, dotProduct]
    _ = qcoord x := by
      rw [latticeCoords, inv_vecMul_cancel _ ((isUnit_iff_isUnit_det _).1 unit)]

/-- The representative of `c` modulo `P` that is reduced by the HNF basis of `P`. -/
@[expose]
noncomputable def reduceInt (P : Submodule ℤ (Fin r → ℤ)) (c : Fin r → ℤ) : Fin r → ℤ := reduceByRows (hnfBasis r P) c

theorem sub_reduceInt_mem (P : Submodule ℤ (Fin r → ℤ)) (c : Fin r → ℤ) : c - reduceInt P c ∈ P := by
  by_cases full : finrank ℤ P = r
  · obtain ⟨hnf, span⟩ := hnfBasis_spec full
    exact span.le (hnf.reduceByRows_spec c).2
  · simp [reduceInt, reduceByRows, hnfBasis_of_ne full]

theorem reduceInt_mem_Ico {P : Submodule ℤ (Fin r → ℤ)} {N : ℤ} (pos : 0 < N) (hP : ∀ z, N • z ∈ P)
    (c : Fin r → ℤ) (i) :
    reduceInt P c i ∈ Set.Ico 0 N := by
  obtain ⟨hnf, span⟩ := hnfBasis_spec_of_smul_mem pos.ne' hP
  obtain ⟨nonneg, lt⟩ := (hnf.reduceByRows_spec c).1 i
  exact ⟨nonneg, lt.trans_le (hnf.entry_mem pos (span.symm ▸ hP) i i).2⟩

theorem latPoint_smul_mem {g : Fin r → M} {N : Submodule ℤ M} {d : ℤ} (h : ∀ l, d • g l ∈ N) (z : Fin r → ℤ) :
    d • z ∈ N.comap (latticePoint g) := by
  simp only [mem_comap, latticePoint_apply, Pi.smul_apply, smul_eq_mul, mul_comm d, mul_smul]
  exact N.sum_mem fun l _ => N.smul_mem _ (h l)

/-- The representative of `x` modulo `N` whose coefficients in the family `g` are reduced. -/
@[expose] noncomputable def representZ (g : Fin r → M) (N : Submodule ℤ M) (x : M) : M :=
  x - latticePoint g (intSolve g x - reduceInt (N.comap (latticePoint g)) (intSolve g x))

theorem representZ_sub_mem (g : Fin r → M) (N : Submodule ℤ M) (x : M) : representZ g N x - x ∈ N := by
  rw [representZ, sub_sub_cancel_left, N.neg_mem_iff]
  exact sub_reduceInt_mem (N.comap (latticePoint g)) _

theorem representZ_eq {g : Fin r → M} (N : Submodule ℤ M) {x : M} (hx : x ∈ span ℤ (Set.range g)) :
    representZ g N x = latticePoint g (reduceInt (N.comap (latticePoint g)) (intSolve g x)) := by
  rw [representZ, map_sub, latticePoint_intSolve hx, sub_sub_cancel]

end Groups

/-! ## Modules over the order -/

section Modules

variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K] {V : Type} [AddCommGroup V] [Module K V]
  {X Y : Submodule (order K) V} {𝔞 : Ideal (order K)}

instance : IsNoetherianRing (order K) := .of_finite ℤ _

/-- The additive group of a module. -/
abbrev grp (X : Submodule (order K) V) : Submodule ℤ V := X.restrictScalars ℤ

theorem grp_injective : Function.Injective (grp (K := K) (V := V)) := restrictScalars_injective ℤ _ _

@[poly_side] theorem fg_grp (hX : X.FG) : (grp X).FG := hX.restrictScalars (R := ℤ)

@[poly_side] theorem fg_toFrac (𝔞 : Ideal (order K)) : (toFrac 𝔞).FG := (IsNoetherian.noetherian 𝔞).map _

@[poly_side] theorem fg_one : (1 : Submodule (order K) K).FG :=
  one_eq_span (R := order K) (A := K) ▸ fg_span_singleton 1

@[poly_side] theorem fg_smul (𝔞 : Ideal (order K)) (hX : X.FG) : (𝔞 • X).FG :=
  smul_eq_map₂ (I := 𝔞) (N := X) ▸ (IsNoetherian.noetherian 𝔞).map₂ _ hX

@[poly_side] theorem fg_pointwise_smul (u : K) (hX : X.FG) : (u • X).FG := hX.map _

theorem grp_conjugate (I : Submodule (order K) K) :
    grp (conjugate I) = (grp I).map (starAddEquiv (R := K)).toIntLinearEquiv.toLinearMap :=
  Submodule.ext fun x => ⟨fun h => ⟨star x, mem_conjugate.1 h, star_star x⟩, fun ⟨y, h, e⟩ => by simpa [← e] using h⟩

@[poly_side] theorem fg_conjugate {I : Submodule (order K) K} (hI : I.FG) : (conjugate I).FG := by
  have group_fg : (grp (conjugate I)).FG := grp_conjugate I ▸ (fg_grp hI).map _
  exact .of_restrictScalars ℤ group_fg

@[simp] theorem coe_mem_toFrac {a : order K} : (a : K) ∈ toFrac 𝔞 ↔ a ∈ 𝔞 :=
  ⟨fun ⟨_, h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨a, h, rfl⟩⟩

theorem toFrac_le_toFrac {𝔟 : Ideal (order K)} : toFrac 𝔞 ≤ toFrac 𝔟 ↔ 𝔞 ≤ 𝔟 :=
  map_le_map_iff_of_injective Subtype.val_injective ..

theorem toFrac_injective : Function.Injective (toFrac (K := K)) := map_injective_of_injective Subtype.val_injective

theorem span_basisQ : span ℤ (Set.range (basisQ K)) = grp (1 : Submodule (order K) K) :=
  Submodule.ext fun x => (CMOrder.mem_order x).symm.trans mem_one_iff.symm

theorem cardQuot_eq_relIndex :
    cardQuot 𝔞 = (toFrac 𝔞).toAddSubgroup.relIndex (1 : Submodule (order K) K).toAddSubgroup := by
  rw [← IsLocalization.coeSubmodule_top, cardQuot, ← AddSubgroup.relIndex_top_right]
  exact (AddSubgroup.relIndex_map_map_of_injective (f := (order K).subtype.toAddMonoidHom) _ _
    Subtype.val_injective).symm

theorem latPoint_basisQ_smul (e : V) (z) : latticePoint (fun k => basisQ K k • e) z = el (basisZ K) z • e := by
  simp [latticePoint_apply, el, Finset.sum_smul, Subring.smul_def, -zsmul_eq_mul]

/-- The representative of the coset `x + X` whose coefficients in `b` are reduced. -/
@[expose]
noncomputable def reduceIn {r : ℕ} (b : Fin r → V) (X : Submodule (order K) V) (x : V) : V := representZ b (grp X) x

theorem reduceIn_sub_mem {r : ℕ} (b : Fin r → V) (X : Submodule (order K) V) (x : V) : reduceIn b X x - x ∈ X :=
  representZ_sub_mem b (grp X) x

theorem reduceIn_eq {r : ℕ} {b : Fin r → V} {x : V} {N : ℕ} (pos : 0 < N) (mem : ∀ i, N • b i ∈ X)
    (hx : x ∈ span ℤ (Set.range b)) : ∃ c : Fin r → ℤ, (∀ i, 0 ≤ c i ∧ c i < N) ∧ reduceIn b X x = ∑ i, c i • b i :=
  ⟨_, reduceInt_mem_Ico (Int.natCast_pos.2 pos) (latPoint_smul_mem fun i => by simpa using mem i) _, representZ_eq _ hx⟩

variable [Module ℚ V]

scoped instance : Enc.Injective (Ideal (order K)) := ⟨fun 𝔞 𝔟 h => toFrac_injective (grp_injective
  ((enc_zsub_inj (fg_grp (fg_toFrac 𝔞)) (fg_grp (fg_toFrac 𝔟))).1 h))⟩

/-- The additive group of `X` is a lattice in `V`. -/
abbrev Full (X : Submodule (order K) V) : Prop := (grp X).IsLattice ℚ

@[poly_side] theorem Full.fg (h : Full X) : X.FG := .of_restrictScalars ℤ (IsLattice.fg (self := h))

theorem Full.of_nsmul_mem (h : Full X) (hY : Y.FG) {d : ℕ} (hd : d ≠ 0) (mem : ∀ x ∈ X, d • x ∈ Y) : Full Y := by
  refine ⟨fg_grp hY, top_unique (h.span_eq_top.ge.trans (span_le.2 fun x hx => ?_))⟩
  rw [SetLike.mem_coe, ← smul_mem_iff _ (Nat.cast_ne_zero.2 hd : (d : ℚ) ≠ 0), Nat.cast_smul_eq_nsmul]
  exact subset_span (mem x hx)

@[poly_side] theorem full_one : Full (1 : Submodule (order K) K) :=
  ⟨fg_grp fg_one, top_unique ((basisQ K).span_eq.ge.trans (span_mono (Set.range_subset_iff.2 fun i =>
    mem_one_iff.2 (basisQ_apply (K := K) i ▸ (basisZ K i).2))))⟩

theorem natCast_cardQuot_mem (𝔞 : Ideal (order K)) : (cardQuot 𝔞 : order K) ∈ 𝔞 := by
  simpa [cardQuot] using 𝔞.toAddSubgroup.nsmul_index_mem 1

@[poly_side] theorem Full.smul (h : Full X) (finite : cardQuot 𝔞 ≠ 0) : Full (𝔞 • X) :=
  h.of_nsmul_mem (fg_smul 𝔞 h.fg) finite fun x hx => by
    simpa [Nat.cast_smul_eq_nsmul] using smul_mem_smul (natCast_cardQuot_mem 𝔞) hx

/-- The HNF basis of a fractional ideal. -/
noncomputable abbrev fracBasis (I : Submodule (order K) K) : Fin (rank K) → K := rankBasis (QCoord.dim K) (grp I)

variable [QCoord V]

/-- An element `a` of `A` with `a e - y ∈ X`, if there is one; its coordinates are reduced. -/
@[expose] noncomputable def divMod (X : Submodule (order K) V) (e y : V) : order K :=
  el (basisZ K)
    (reduceInt ((grp X).comap (latticePoint fun k => basisQ K k • e)) (solveUpTo (fun k => basisQ K k • e) (grp X) y))

theorem divMod_smul_sub_mem (hX : X.FG) {e y : V} (h : ∃ a : order K, a • e - y ∈ X) : divMod X e y • e - y ∈ X := by
  obtain ⟨a, ha⟩ := h
  have solution : latticePoint (fun k => basisQ K k • e) (solveUpTo (fun k => basisQ K k • e) (grp X) y) - y ∈ grp X :=
    latPoint_solveUpTo_sub_mem (fg_grp hX)
      ⟨(el (basisZ K)).symm a, by rwa [latPoint_basisQ_smul, LinearEquiv.apply_symm_apply]⟩
  have change := sub_reduceInt_mem ((grp X).comap (latticePoint fun k => basisQ K k • e))
    (solveUpTo (fun k => basisQ K k • e) (grp X) y)
  rw [mem_comap, map_sub] at change
  rw [divMod, ← latPoint_basisQ_smul]
  simpa using (grp X).sub_mem solution change

theorem repr_divMod_mem_Ico {e : V} (y : V) {N : ℕ} (pos : 0 < N) (mem : N • e ∈ X) (i) :
    (basisZ K).repr (divMod X e y) i ∈ Set.Ico 0 (N : ℤ) := by
  have multiple (k) : (N : ℤ) • basisQ K k • e ∈ grp X := by
    rw [natCast_zsmul, smul_comm, basisQ_apply]
    exact X.smul_mem (basisZ K k) mem
  rw [divMod, repr_el]
  exact reduceInt_mem_Ico (Int.natCast_pos.2 pos) (latPoint_smul_mem multiple) _ i

/-- The representative of `a` modulo `𝔞` with reduced coordinates. -/
@[expose] noncomputable def reduceIdeal (𝔞 : Ideal (order K)) (a : order K) : order K := divMod (toFrac 𝔞) (1 : K) a

theorem reduceIdeal_sub_mem (𝔞 : Ideal (order K)) (a : order K) : reduceIdeal 𝔞 a - a ∈ 𝔞 := by
  have := divMod_smul_sub_mem (fg_toFrac 𝔞) (e := 1) (y := a) ⟨a, by simp [Subring.smul_def]⟩
  rwa [Subring.smul_def, smul_eq_mul, mul_one, ← AddSubgroupClass.coe_sub, coe_mem_toFrac] at this

theorem repr_reduceIdeal_mem_Ico (a : order K) {N : ℕ} (pos : 0 < N) (mem : (N : order K) ∈ 𝔞) (i) :
    (basisZ K).repr (reduceIdeal 𝔞 a) i ∈ Set.Ico 0 (N : ℤ) :=
  repr_divMod_mem_Ico _ pos (by simpa using coe_mem_toFrac.2 mem) i

private theorem reduceIdeal_mul_sub_mem {y z u v : order K} (hy : y - u ∈ 𝔞) (hz : z - v ∈ 𝔞) :
    reduceIdeal 𝔞 (y * z) - u * v ∈ 𝔞 := by
  simpa using 𝔞.add_mem (reduceIdeal_sub_mem 𝔞 (y * z)) (𝔞.mul_sub_mul_mem hy hz)

/-- `a ^ k` modulo `𝔞`, by repeated squaring. -/
@[expose] noncomputable def powMod (𝔞 : Ideal (order K)) (a : order K) (k : ℕ) : order K :=
  binPow (fun y z => reduceIdeal 𝔞 (y * z)) 1 a k

theorem powMod_sub_mem (𝔞 : Ideal (order K)) (a : order K) (k : ℕ) : powMod 𝔞 a k - a ^ k ∈ 𝔞 :=
  binPow_spec (R := fun y i => y - a ^ i ∈ 𝔞) (by simp) (by simp)
    (fun _ i _ j hy hz => pow_add a i j ▸ reduceIdeal_mul_sub_mem hy hz) k

/-- A product of powers modulo `𝔞`. -/
@[expose] noncomputable def prodPowMod (𝔞 : Ideal (order K)) (l : List (order K × ℕ)) : order K :=
  l.foldr (fun p y => reduceIdeal 𝔞 (powMod 𝔞 p.1 p.2 * y)) (reduceIdeal 𝔞 1)

theorem prodPowMod_sub_mem (𝔞 : Ideal (order K)) (l : List (order K × ℕ)) :
    prodPowMod 𝔞 l - (l.map fun p => p.1 ^ p.2).prod ∈ 𝔞 := by
  induction l with
  | nil => exact reduceIdeal_sub_mem 𝔞 1
  | cons p l ih => exact reduceIdeal_mul_sub_mem (powMod_sub_mem ..) ih

theorem repr_prodPowMod_mem_Ico (l : List (order K × ℕ)) {N : ℕ} (pos : 0 < N) (mem : (N : order K) ∈ 𝔞) (i) :
    (basisZ K).repr (prodPowMod 𝔞 l) i ∈ Set.Ico 0 (N : ℤ) := by
  cases l <;> exact repr_reduceIdeal_mem_Ico _ pos mem i

end Modules

end QL.LS
