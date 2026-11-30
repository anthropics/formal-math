/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import QL.P01.Exact.Subspaces
public import QL.P01.Data.Input.Basic
import QL.LinAlg.Echelon.Reduced

/-! # A module over a Dedekind domain and its multiple by an ideal

The commutative algebra behind Lemma 24.3: `M/𝔭M` has the dimension `rk M`. -/

public section

namespace QL

open Module TensorProduct

section Rank
variable {O : Type*} [CommRing O] [IsDedekindDomain O] (p : Ideal O) [p.IsMaximal] (M : Type*) [AddCommGroup M]
  [Module O M] [Module.Finite O M] [IsTorsionFree O M]

/-- The dimension of `M/𝔭M` over the residue field is the rank of `M`. -/
theorem finrank_quotient_smul : finrank (O ⧸ p) (M ⧸ p • (⊤ : Submodule O M)) = finrank O M := by
  let := Ideal.Quotient.field p
  have e : ((O ⧸ p) ⊗[O] M) ≃ₗ[O ⧸ p] M ⧸ p • (⊤ : Submodule O M) :=
    (quotTensorEquivQuotSMul M p).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have loc (q : PrimeSpectrum O) : rankAtStalk M q = finrank O M :=
    (IsLocalization.finrank_eq (R := O) _ _ q.asIdeal.primeCompl_le_nonZeroDivisors).trans
      (IsLocalizedModule.finrank_eq _ (LocalizedModule.mkLinearMap _ M) q.asIdeal.primeCompl_le_nonZeroDivisors)
  have h := rankAtStalk_baseChange (R := O) (M := M) (S := O ⧸ p) ⟨⊥, inferInstance⟩
  rw [rankAtStalk_eq_finrank_of_free, loc] at h
  rw [← e.finrank_eq, ← h]
  rfl

section Residue

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (q : Ideal R) (U : Submodule R V)

namespace Residue

variable {q U} {S : Submodule (R ⧸ q) (Residue q U)} {W : Submodule R V}

theorem preimage_image (h : W ≤ U) : preimage q U (image q U W) = W ⊔ q • U := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (fun x hx => mem_preimage.2 ⟨h hx, ⟨x, h hx⟩, hx, rfl⟩) smul_le_preimage)
  obtain ⟨hx, y, hy, e⟩ := mem_preimage.1 hx
  have := (Submodule.mem_smul_top_iff _ _ _).1 ((Submodule.Quotient.eq _).1 e.symm)
  exact Submodule.mem_sup.2 ⟨y, hy, _, this, by simp⟩

/-- The `U_S` are the modules between `𝔭U` and `U` (text after Definition 24.2). -/
theorem exists_preimage_eq_iff {X : Submodule R V} : (∃ S, preimage q U S = X) ↔ q • U ≤ X ∧ X ≤ U :=
  ⟨fun ⟨_, e⟩ => e ▸ ⟨smul_le_preimage, preimage_le⟩, fun ⟨h, h'⟩ => ⟨_, (preimage_image h').trans (sup_eq_left.2 h)⟩⟩

theorem finite (hU : U.FG) : Module.Finite (R ⧸ q) (Residue q U) :=
  have := Module.Finite.iff_fg.2 hU
  .of_restrictScalars_finite R _ _

/-- If `W ∩ 𝔭U = 𝔭W`, then `W/𝔭W` is isomorphic to its image in `U/𝔭U`. -/
theorem nonempty_equiv_image (h : W ≤ U) (hW : q • U ⊓ W = q • W) :
    Nonempty (Residue q W ≃ₗ[R ⧸ q] image q U W) := by
  let f : Residue q W →ₗ[R] Residue q U := Submodule.mapQ _ _ (Submodule.inclusion h) fun x hx =>
    (Submodule.mem_smul_top_iff _ _ _).2 (Submodule.smul_mono le_rfl h ((Submodule.mem_smul_top_iff _ _ _).1 hx))
  let g := f.extendScalarsOfSurjective (S := R ⧸ q) Ideal.Quotient.mk_surjective
  have inj : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y hy => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact mk_eq_zero.2 (hW ▸ ⟨mk_eq_zero.1 hy, y.2⟩)
  refine ⟨(LinearEquiv.ofInjective g inj).trans (.ofEq _ _ (Submodule.ext fun y => ⟨?_, ?_⟩))⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨⟨z, h z.2⟩, z.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩

end Residue

end Residue

namespace Residue

variable {p} {V : Type*} [AddCommGroup V] [Module O V] [IsTorsionFree O V] {U W : Submodule O V}

theorem finrank_eq (hU : U.FG) : finrank (O ⧸ p) (Residue p U) = finrank O U :=
  have := Module.Finite.iff_fg.2 hU
  finrank_quotient_smul p U

theorem finrank_image (hU : U.FG) (h : W ≤ U) (hW : p • U ⊓ W = p • W) :
    finrank (O ⧸ p) (image p U W) = finrank O W := by
  obtain ⟨e⟩ := nonempty_equiv_image h hW
  rw [← e.finrank_eq, finrank_eq (hU.of_le h)]

end Residue

end Rank

/-! ## The modules between `𝔭U` and `U` for a prime with two residues

(Construction 24.6 (a)): vectors `x_j` whose images form a basis of `U/𝔭U`, and the subspace that a matrix over `𝔽₂`
describes in this basis. -/

open Echelon

section

variable {O V : Type*} [CommRing O] [AddCommGroup V] [Module O V] {ι : Type*} {δ : ℕ}

/-- The vectors `x_j` lie in `U`, and their images form a basis of `U/𝔭U`. -/
structure IsResidueBasis (p : Ideal O) (U : Submodule O V) (x : ι → V) : Prop where
  mem : ∀ j, x j ∈ U
  linearIndependent : LinearIndependent (O ⧸ p) fun j => (Submodule.Quotient.mk ⟨x j, mem j⟩ : Residue p U)
  span_eq : Submodule.span (O ⧸ p) (Set.range fun j => (Submodule.Quotient.mk ⟨x j, mem j⟩ : Residue p U)) = ⊤

/-- The subspace of `U/𝔭U` that the rows of `A` span, in the basis of the images of the `x_j`. -/
@[expose] def rowSubspace (p : Ideal O) (U : Submodule O V) (x : Fin δ → V) (A : Mat δ) :
    Submodule (O ⧸ p) (Residue p U) :=
  Residue.image p U (Submodule.span O (Set.range (rowVec x A)))

variable {p : Ideal O} {U : Submodule O V} {x : Fin δ → V}

private theorem rowVec_mem (hx : ∀ j, x j ∈ U) (A : Mat δ) (i : Fin δ) : rowVec x A i ∈ U :=
  sum_mem fun j _ => nsmul_mem (hx j) _

/-- `U_S` is generated by `𝔭U` and the vectors that represent a basis of `S`. -/
theorem preimage_rowSubspace (hx : ∀ j, x j ∈ U) (A : Mat δ) :
    Residue.preimage p U (rowSubspace p U x A) = Submodule.span O (Set.range (rowVec x A)) ⊔ p • U :=
  Residue.preimage_image (Submodule.span_le.2 (Set.range_subset_iff.2 (rowVec_mem hx A)))

private theorem rowSubspace_eq_span (hx : ∀ j, x j ∈ U) (A : Mat δ) :
    rowSubspace p U x A = Submodule.span (O ⧸ p)
      (Set.range fun i => ∑ j, (A i j).val • (Submodule.Quotient.mk ⟨x j, hx j⟩ : Residue p U)) := by
  have e (i) : (Submodule.Quotient.mk ⟨_, rowVec_mem hx A i⟩ : Residue p U) =
      ∑ j, (A i j).val • Submodule.Quotient.mk ⟨x j, hx j⟩ := by
    simp only [← Submodule.mkQ_apply, ← map_nsmul, ← map_sum]
    exact congrArg _ (Subtype.ext (by simp [rowVec]))
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    ⟨⟨_, rowVec_mem hx A i⟩, Submodule.subset_span ⟨i, rfl⟩, e i⟩))
  rintro _ ⟨y, hy, rfl⟩
  refine (Residue.mem_preimage.1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_) hy)).2
  exact Residue.mem_preimage.2 ⟨rowVec_mem hx A i, Submodule.subset_span ⟨i, (e i).symm⟩⟩

private theorem isReducedRowEchelon_map {R R' : Type*} [Ring R] [Ring R'] (e : R ≃+* R')
    {A : Matrix (Fin δ) (Fin δ) R} (h : A.IsReducedRowEchelon) : (A.map e).IsReducedRowEchelon :=
  have lead {i c} (h : (A.map e).IsLeadingEntry i c) : A.IsLeadingEntry i c := by
    simpa [Matrix.IsLeadingEntry] using h
  ⟨fun _ _ l _ hj => by simpa using h.isRowEchelon l (by simpa using hj),
    fun _ _ hc => by simpa using h.eq_one (lead hc), fun _ _ _ l hc => by simpa using h.eq_zero l (lead hc)⟩

/-- Every subspace of `U/𝔭U` belongs to exactly one matrix in reduced row echelon form. -/
theorem IsResidueBasis.existsUnique_rowSubspace (hx : IsResidueBasis p U x) (hq : Nat.card (O ⧸ p) = 2)
    (S : Submodule (O ⧸ p) (Residue p U)) : ∃! A : Mat δ, A.IsReducedRowEchelon ∧ rowSubspace p U x A = S := by
  have : Finite (O ⧸ p) := Nat.finite_of_card_ne_zero (by simp [hq])
  let := Fintype.ofFinite (O ⧸ p)
  let e := ZMod.ringEquivOfPrime (O ⧸ p) Nat.prime_two (Nat.card_eq_fintype_card.symm.trans hq)
  let := (e.symm.toMulEquiv.isField (Field.toIsField (ZMod 2))).toField
  let b := Basis.mk hx.linearIndependent hx.span_eq.ge
  have row (A : Mat δ) : rowSubspace p U x A = S ↔
      Submodule.span (O ⧸ p) (Set.range (A.map e)) = S.map b.equivFun.toLinearMap := by
    have he (a : ZMod 2) : e a = a.val := by rw [← map_natCast e, ZMod.natCast_zmod_val]
    rw [rowSubspace_eq_span hx.mem, ← (Submodule.map_injective_of_injective b.equivFun.injective).eq_iff,
      Submodule.map_span, ← Set.range_comp]
    refine Eq.congr_left (congrArg (Submodule.span _ <| Set.range ·) (funext fun i => ?_))
    refine (b.equivFun.eq_symm_apply.1 ?_).trans rfl
    simp [b, he, Nat.cast_smul_eq_nsmul, -ZMod.natCast_val]
  obtain ⟨B, hB, uniq⟩ := Submodule.existsUnique_isReducedRowEchelon (S.map b.equivFun.toLinearMap)
  obtain ⟨A, rfl⟩ := e.mapMatrix.surjective B
  refine ⟨A, ⟨e.mapMatrix.symm_apply_apply A ▸ isReducedRowEchelon_map e.symm hB.1, (row A).2 hB.2⟩, fun C hC =>
    e.mapMatrix.injective (uniq _ ⟨isReducedRowEchelon_map e hC.1, (row C).1 hC.2⟩)⟩

/-- The list `Echelon.proper δ` enumerates the subspaces `0 ≠ S ⊊ U/𝔭U`. -/
theorem IsResidueBasis.exists_mem_proper_iff (hx : IsResidueBasis p U x) (hq : Nat.card (O ⧸ p) = 2)
    {S : Submodule (O ⧸ p) (Residue p U)} : (∃ A ∈ proper δ, rowSubspace p U x A = S) ↔ S ≠ ⊥ ∧ S ≠ ⊤ := by
  have h0 : rowSubspace p U x 0 = ⊥ := by simp [rowSubspace_eq_span hx.mem]
  have h1 : rowSubspace p U x 1 = ⊤ := by
    simpa [rowSubspace_eq_span hx.mem, Matrix.one_apply, apply_ite ZMod.val, ZMod.val_one] using hx.span_eq
  obtain ⟨A, ⟨hA, rfl⟩, uniq⟩ := hx.existsUnique_rowSubspace hq S
  refine ⟨fun ⟨B, hB, e⟩ => ?_, fun h => ⟨A, mem_proper.2 ⟨hA, ?_, ?_⟩, rfl⟩⟩
  · obtain ⟨hB, n0, n1⟩ := mem_proper.1 hB
    obtain rfl := uniq B ⟨hB, e⟩
    exact ⟨fun h => n0 (uniq 0 ⟨isReducedRowEchelon_zero, h0.trans h.symm⟩).symm,
      fun h => n1 (uniq 1 ⟨isReducedRowEchelon_one, h1.trans h.symm⟩).symm⟩
  · rintro rfl
    exact h.1 h0
  · rintro rfl
    exact h.2 h1

end

variable {O E : Type*} [CommRing O] [IsDedekindDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  {p : Ideal O} [p.IsMaximal]

/-- Among generators over `ℤ` of a fractional ideal `𝔞 ≠ 0`, one does not lie in `𝔭𝔞`. -/
theorem exists_notMem_smul {a : Submodule O E} (ha : a.FG) (h0 : a ≠ ⊥) {κ : Type*} {b : κ → E}
    (hb : (a : Set E) ⊆ Submodule.span ℤ (Set.range b)) : ∃ j, b j ∉ p • a := by
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul p a ha fun y hy =>
    (Submodule.span_le (p := (p • a).restrictScalars ℤ)).2 (Set.range_subset_iff.2 h) (hb hy)
  refine h0 (a.eq_bot_iff.2 fun y hy => (smul_eq_zero.1 (hr' y hy)).resolve_left ?_)
  rintro rfl
  exact p.one_notMem (by simpa using hr)

/-- If `x_i ∈ 𝔞_i` does not lie in `𝔭𝔞_i`, the images of the `x_i e_i` form a basis of `U/𝔭U` for `U = ⨁ 𝔞_i e_i`. -/
theorem isResidueBasis_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → Submodule O E} (ha : ∀ i, (a i).FG)
    {x : ι → E} (hx : ∀ i, x i ∈ a i) (hx' : ∀ i, x i ∉ p • a i) :
    IsResidueBasis p (Submodule.pi Set.univ a) fun i => (Pi.single i (x i) : ι → E) := by
  let := Ideal.Quotient.field p
  have single {N : ι → Submodule O E} {i y} (hy : y ∈ N i) : Pi.single i y ∈ Submodule.pi Set.univ N :=
    fun j _ => by rcases eq_or_ne j i with rfl | h <;> simp [*]
  have smul {y : ι → E} : y ∈ p • Submodule.pi Set.univ a ↔ ∀ i, y i ∈ p • a i := by
    refine ⟨fun hy i => Submodule.smul_induction_on hy (fun r hr u hu => Submodule.smul_mem_smul hr (hu i trivial))
      fun _ _ => add_mem, fun hy => Finset.univ_sum_single y ▸ sum_mem fun i _ => ?_⟩
    exact Submodule.smul_induction_on (p := fun z => Pi.single i z ∈ p • Submodule.pi Set.univ a) (hy i)
      (fun r hr u hu => Pi.single_smul' i r u ▸ Submodule.smul_mem_smul hr (single hu))
      fun _ _ h h' => by rw [Pi.single_add]; exact add_mem h h'
  have sum (r : ι → O) : ∑ i, Ideal.Quotient.mk p (r i) •
      (Submodule.Quotient.mk ⟨_, single (hx i)⟩ : Residue p (Submodule.pi Set.univ a)) =
      Submodule.Quotient.mk ⟨fun i => r i • x i, fun i _ => (a i).smul_mem _ (hx i)⟩ := by
    change ∑ i, Submodule.mkQ _ (r i • _) = Submodule.mkQ _ _
    rw [← map_sum]
    exact congrArg _ (Subtype.ext (funext fun j => by simp [Pi.single_apply]))
  refine ⟨fun i => single (hx i), Fintype.linearIndependent_iff.2 fun g hg i => ?_, top_unique fun y _ => ?_⟩
  · choose r hr using fun i => Ideal.Quotient.mk_surjective (g i)
    obtain rfl := funext hr
    have := (Residue.mk_eq_zero (x := ⟨_, (a i).smul_mem (r i) (hx i)⟩)).2
      (smul.1 (Residue.mk_eq_zero.1 ((sum r).symm.trans hg)) i)
    exact (smul_eq_zero (r := Ideal.Quotient.mk p (r i))
      (m := (Submodule.Quotient.mk ⟨_, hx i⟩ : Residue p (a i)))).1 this |>.resolve_right
      (mt Residue.mk_eq_zero.1 (hx' i))
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have (i : ι) : ∃ r : O, r • x i - y.1 i ∈ p • a i := by
      have hi : (Submodule.Quotient.mk ⟨_, hx i⟩ : Residue p (a i)) ≠ 0 := mt Residue.mk_eq_zero.1 (hx' i)
      have le : finrank (O ⧸ p) (Residue p (a i)) ≤ 1 := (Residue.finrank_eq (ha i)).trans_le
        (finrank_le_of_rank_le ((a i).rank_le.trans (by simp [← IsFractionRing.rank_right_eq O E E])))
      have := Residue.finite (q := p) (ha i)
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
        (le.antisymm (finrank_pos_iff_exists_ne_zero.2 ⟨_, hi⟩)) hi (Submodule.Quotient.mk ⟨_, y.2 i trivial⟩)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨r, (Submodule.mem_smul_top_iff _ _ _).1 ((Submodule.Quotient.eq _).1 hc)⟩
    choose r hr using this
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (sum r).trans ((Submodule.Quotient.eq _).2 ?_)⟩
    exact (Submodule.mem_smul_top_iff _ _ _).2 (smul.2 hr)

end QL
