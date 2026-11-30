/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.AppendixC.Bits
import QL.P01.Data.Input.Basic
import QL.Lattice.Hermitian.Module.PseudoBasis
import QL.LinAlg.Matrix.Inverse
public import QL.Lattice.Hermitian.Constructions
public import QL.LinAlg.Canonical.Solve
public import QL.LinAlg.Field.Proj
import QL.NumberField.Ideal.Basic

/-! # The computation of pseudo-bases (Lemma C.3 (a))

The basis `(y_i)` of the proof consists of the unit vectors of `E^ι`, in the order of the list of the indices. -/

public section

namespace QL

open NumberField Module Matrix

variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] [Enumeration ι] (S : Submodule E (ι → E))
  (W : Submodule (𝓞 E) (ι → E)) [QCoord E]

/-- The matrix whose columns are the `f_i`, for `W' = 0`. -/
@[expose] noncomputable def pbMat : Matrix ι ι E := (of (pbVec ⊥ W))ᵀ

/-- `W''`, the sum of the `𝔟_i f_i`. -/
@[expose]
noncomputable def pbCompl : Submodule (𝓞 E) (ι → E) := ⨆ i : PbIdx S W, idealLine (pbIdeal S W i) (pbVec S W i)

/-- The Gram matrix, for `G`, of the components of the `f_i` orthogonal to `S = W'_E`. -/
@[expose] noncomputable def pbQuotGram (G : Matrix ι ι E) : Matrix (PbIdx S W) (PbIdx S W) E :=
  gramOn G.bilin fun i => orthPart S G (pbVec S W i)

variable [IsTotallyReal E] {S W} {i : ι}

section Functional
omit [QCoord E]

section
omit [NumberField E] [IsTotallyReal E] [Fintype ι]

private theorem pbSpace_mono {m n : ℕ} (h : m ≤ n) : pbSpace S m ≤ pbSpace S n :=
  sup_le_sup_left (Submodule.span_mono (Set.image_mono fun _ hj => hj.trans_le h)) _

private theorem single_mem_pbSpace {n : ℕ} (h : Enumeration.pos i < n) : Pi.single i 1 ∈ pbSpace S n :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨i, h, rfl⟩)

omit [DecidableEq ι] in
private theorem pos_injective : Function.Injective (Enumeration.pos : ι → ℕ) :=
  Fin.val_injective.comp (Enumeration.equiv ι).symm.injective

private theorem pbSpace_succ :
    pbSpace S (Enumeration.pos i + 1) = pbSpace S (Enumeration.pos i) ⊔ .span E {Pi.single i 1} := by
  refine le_antisymm (sup_le (le_sup_of_le_left le_sup_left) (Submodule.span_le.2 ?_))
    (sup_le (pbSpace_mono (Nat.le_succ _)) ((Submodule.span_singleton_le_iff_mem ..).2 (single_mem_pbSpace (by simp))))
  rintro _ ⟨j, hj, rfl⟩
  obtain h | h := (Nat.le_of_lt_succ hj).lt_or_eq
  · exact Submodule.mem_sup_left (single_mem_pbSpace h)
  · exact pos_injective h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

end

private theorem pbFun_eq_zero {x : ι → E} (hx : x ∈ pbSpace S (Enumeration.pos i)) : pbFun S i ⬝ᵥ x = 0 := by
  rw [pbFun, smul_dotProduct, show _ ⬝ᵥ x = 0 from congrFun ((ker_one_sub_projOf _).ge hx) i, smul_zero]

/-- Proof of C.3 (a): `π_i(y_i) = 1` if `G_i = G_(i-1) ⊕ E y_i`. -/
private theorem pbFun_single (h : Pi.single i 1 ∉ pbSpace S (Enumeration.pos i)) : pbFun S i ⬝ᵥ Pi.single i 1 = 1 := by
  rw [dotProduct_single_one, pbFun, Pi.smul_apply, smul_eq_mul]
  refine inv_mul_cancel₀ fun h0 => h ((ker_one_sub_projOf _).le ?_)
  set Q := 1 - projOf (pbSpace S (Enumeration.pos i)) with hQ
  have idem : Q * Q = Q := by rw [hQ, ← projOf_ker_projOf, projOf_mul_self]
  have symm : Qᵀ = Q := by rw [hQ, ← projOf_ker_projOf, transpose_projOf]
  have norm : Q.col i ⬝ᵥ Q.col i = Q i i := by
    conv_rhs => rw [← idem]
    nth_rewrite 1 [← symm]
    rfl
  simp [IsFormallyReal.dotProduct_self_eq_zero.1 (norm.trans h0)]

/-- Proof of C.3 (a): on `G_i` the kernel of `π_i` is `G_(i-1)`. -/
private theorem mem_of_pbFun {x : ι → E} (hx : x ∈ pbSpace S (Enumeration.pos i + 1)) (h : pbFun S i ⬝ᵥ x = 0) :
    x ∈ pbSpace S (Enumeration.pos i) := by
  obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.1 (pbSpace_succ.le hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  by_cases hi : Pi.single i 1 ∈ pbSpace S (Enumeration.pos i)
  · exact add_mem hs (Submodule.smul_mem _ _ hi)
  · rw [dotProduct_add, pbFun_eq_zero hs, zero_add, dotProduct_smul, pbFun_single hi, smul_eq_mul, mul_one] at h
    simpa [h] using hs

/-- Proof of Lemma C.3 (a): if `W_i ≠ W_(i-1)`, then `G_i = G_(i-1) ⊕ E y_i`, and `π_i` has the kernel `G_(i-1)` on
`G_i` and `π_i(y_i) = 1`. -/
theorem pbFun_spec (h : pbStage S W (Enumeration.pos i + 1) ≠ pbStage S W (Enumeration.pos i)) :
    pbSpace S (Enumeration.pos i + 1) = pbSpace S (Enumeration.pos i) ⊔ .span E {Pi.single i 1} ∧
      Disjoint (pbSpace S (Enumeration.pos i)) (.span E {Pi.single i 1}) ∧
      (∀ x ∈ pbSpace S (Enumeration.pos i + 1), pbFun S i ⬝ᵥ x = 0 ↔ x ∈ pbSpace S (Enumeration.pos i)) ∧
      pbFun S i ⬝ᵥ Pi.single i 1 = 1 := by
  have new : Pi.single i 1 ∉ pbSpace S (Enumeration.pos i) := fun mem => h (by
    rw [pbStage, pbSpace_succ, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem ..).2 mem), pbStage])
  have ne : (Pi.single i 1 : ι → E) ≠ 0 := fun e => new (e ▸ zero_mem _)
  exact ⟨pbSpace_succ, (Submodule.disjoint_span_singleton' ne).2 new, fun x hx => ⟨mem_of_pbFun hx, pbFun_eq_zero⟩,
    pbFun_single new⟩

omit [Enumeration ι] in
/-- `x - orthPart S G x` lies in `S`, and `orthPart S G x` is orthogonal to `S`. -/
theorem orthPart_spec {h : Metric E ι} {G : Matrix ι ι E} (hG : h.Over G) (x : ι → E) :
    x - orthPart S G x ∈ S ∧ ∀ s ∈ S, s ⬝ᵥ G *ᵥ orthPart S G x = 0 := by
  have hP := isProj_projOf S
  rw [orthPart]
  set P := projOf S
  set N := P * G * P + (1 - P) with hN
  have idem : P * P = P := projOf_mul_self _
  have dot (s) (hs : s ∈ S) (y) : s ⬝ᵥ P *ᵥ y = s ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.symm.eq, ← mulVecLin_apply, hP.map_id s hs]
  have det : N.det ≠ 0 := fun e => by
    obtain ⟨y, hy, e⟩ := exists_mulVec_eq_zero_iff.2 e
    have e₁ : (1 - P) * N = 1 - P := by
      simp only [hN, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, idem]; simp
    have fix : P *ᵥ y = y := by
      rw [eq_comm, ← sub_eq_zero, ← one_mulVec y, mulVec_mulVec, Matrix.mul_one, ← sub_mulVec, ← e₁, ← mulVec_mulVec,
        e, mulVec_zero]
    have zero : y ⬝ᵥ G *ᵥ y = 0 := by
      rw [add_mulVec, sub_mulVec, fix, one_mulVec, sub_self, add_zero, ← mulVec_mulVec, ← mulVec_mulVec, fix] at e
      rw [← dot y (fix ▸ hP.map_mem y), e, dotProduct_zero]
    simpa [hG.squaredNormAt_eq, zero] using h.squaredNormAt_pos (Classical.arbitrary _) hy
  have cancel : P * G * (P * N⁻¹ * P * G) = P * G := by
    have : P * G * P = P * N := by simp [hN, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, idem]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, mul_nonsing_inv_cancel_right _ _ det.isUnit,
      idem]
  refine ⟨?_, fun s hs => ?_⟩
  · rw [sub_sub_cancel, Matrix.mul_assoc, Matrix.mul_assoc, ← mulVec_mulVec]
    exact hP.map_mem _
  · rw [← dot s hs, mulVec_mulVec, mulVec_sub, mulVec_mulVec, cancel, sub_self, dotProduct_zero]

omit [Enumeration ι] in
/-- The quotient metric in coordinates `B` with kernel `S` is the metric on the components orthogonal to `S`. -/
private theorem dot_push_eq {h : Metric E ι} {G : Matrix ι ι E} (hG : h.Over G) {κ : Type} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ ι E} (hB : Function.Surjective B.mulVec) (hk : LinearMap.ker B.mulVecLin = S) (x y : ι → E) :
    B *ᵥ x ⬝ᵥ (B * G⁻¹ * Bᵀ)⁻¹ *ᵥ B *ᵥ y = orthPart S G x ⬝ᵥ G *ᵥ orthPart S G y := by
  have hK : IsUnit (B * G⁻¹ * Bᵀ).det := (hG.dualMetric.pullBack Bᵀ (injective_transpose_mulVec hB)).totPos.isUnit_det
  have image (x) : B *ᵥ x = B *ᵥ orthPart S G x :=
    sub_eq_zero.1 ((mulVec_sub ..).symm.trans (hk.ge (orthPart_spec hG x).1))
  set u := (B * G⁻¹ * Bᵀ)⁻¹ *ᵥ B *ᵥ y with hu
  set z := orthPart S G y - G⁻¹ *ᵥ Bᵀ *ᵥ u with hz
  have back : G *ᵥ G⁻¹ *ᵥ Bᵀ *ᵥ u = Bᵀ *ᵥ u := by
    rw [mulVec_inv_cancel _ hG.totPos.isUnit_det]
  have ker : B *ᵥ z = 0 := by
    rw [hz, mulVec_sub, ← image, mulVec_mulVec, mulVec_mulVec, hu, mulVec_inv_cancel _ hK,
      sub_self]
  have norm : z ⬝ᵥ G *ᵥ z = 0 := by
    nth_rewrite 2 [hz]
    rw [mulVec_sub, dotProduct_sub, (orthPart_spec hG y).2 z (hk.le ker), back, dotProduct_mulVec, vecMul_transpose,
      ker, zero_dotProduct, sub_self]
  have zero : z = 0 := by_contra fun hz => by
    simpa [hG.squaredNormAt_eq, norm] using h.squaredNormAt_pos (Classical.arbitrary _) hz
  rw [sub_eq_zero.1 zero, back, dotProduct_mulVec _ Bᵀ, vecMul_transpose, ← image]

variable (hW : W.FG)
include hW

omit [IsTotallyReal E] [Fintype ι] in
private theorem fg_pbStage (n : ℕ) : (pbStage S W n).FG := (⟨W, hW, .std⟩ : HermitianLattice E _).fg_of_le inf_le_left

end Functional

variable (hW : W.FG)
include hW

omit [IsTotallyReal E] in
/-- Proof of C.3 (a): the fractional ideal `π_i(W_i)` is spanned by the `π_i(w_l)`. -/
private theorem mem_pbIdeal {c : E} :
    c ∈ pbIdeal S W i ↔ ∃ x ∈ pbStage S W (Enumeration.pos i + 1), pbFun S i ⬝ᵥ x = c := by
  have image : Submodule.span (𝓞 E) (Set.range (pbValues S W i)) =
      (pbStage S W (Enumeration.pos i + 1)).map ((dotProductBilin E E (pbFun S i)).restrictScalars (𝓞 E)) := by
    conv_rhs => rw [← span_zb (fg_pbStage hW (Enumeration.pos i + 1)), Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span _ ∘ Set.range) (funext fun l => dotProduct_comm ..)
  exact SetLike.ext_iff.1 ((coe_idealOf (Submodule.fg_span (Set.finite_range _))).trans image) c

theorem pbIdeal_eq_zero_iff (i : ι) :
    pbIdeal S W i = 0 ↔ pbStage S W (Enumeration.pos i + 1) = pbStage S W (Enumeration.pos i) := by
  simp only [FractionalIdeal.eq_zero_iff, mem_pbIdeal hW, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h => le_antisymm (fun x hx => ⟨hx.1, mem_of_pbFun hx.2 (h x hx)⟩) fun x hx =>
    ⟨hx.1, pbSpace_mono (Nat.le_succ _) hx.2⟩, fun h x hx => pbFun_eq_zero (h.le hx).2⟩

section
omit [IsTotallyReal E]

omit hW in
private theorem pbCoef_mem (l) : pbCoef S W i l ∈ (pbIdeal S W i)⁻¹ :=
  have fg := fg_restrictScalars (fg_directSumOfIdeals fun _ : Fin (zrk (pbStage S W (Enumeration.pos i + 1))) =>
    (pbIdeal S W i)⁻¹)
  have mem : pbCoef S W i ∈ directSumOfIdeals fun _ => (pbIdeal S W i)⁻¹ := zSolve_mem fg _ _
  mem_directSumOfIdeals.1 mem l

omit hW in
theorem pbCoef_eq_zero (h : pbIdeal S W i = 0) : pbCoef S W i = 0 :=
  funext fun l => by simpa [h] using pbCoef_mem (S := S) (W := W) (i := i) l

omit hW in
theorem pbVec_eq_zero (h : pbIdeal S W i = 0) : pbVec S W i = 0 := by rw [pbVec, pbCoef_eq_zero h, zero_vecMul]

/-- The `π_i(w_l)` span `𝔟_i` even over `ℤ`. -/
theorem mem_pbIdeal_iff_sum {b : E} :
    b ∈ pbIdeal S W i ↔ ∃ z : _ → ℤ, ∑ l, z l • (pbFun S i ⬝ᵥ pbBasis S W i l) = b := by
  rw [mem_pbIdeal hW]
  simp only [← Submodule.restrictScalars_mem ℤ (pbStage ..), ← span_int_zb (fg_pbStage hW _),
    Submodule.mem_span_range_iff_exists_fun, exists_exists_eq_and, dotProduct_sum, dotProduct_smul]

/-- Proof of C.3 (a): as `𝔟_i 𝔟_i⁻¹ = 𝓞`, the system has a solution, and `π_i(f_i) = ∑ c_l π_i(w_l) = 1`. -/
theorem pbFun_pbVec (h : pbIdeal S W i ≠ 0) : pbFun S i ⬝ᵥ pbVec S W i = 1 := by
  have one : (1 : E) ∈ (pbIdeal S W i)⁻¹ * pbIdeal S W i := inv_mul_cancel₀ h ▸ FractionalIdeal.one_mem_one _
  rw [pbVec, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  refine map_zSolve (f := (dotProductBilin E E (pbValues S W i)).restrictScalars ℤ)
    (fg_restrictScalars (fg_directSumOfIdeals _))
    (FractionalIdeal.mul_induction_on one (fun a ha b hb => ?_) fun _ _ => add_mem)
  obtain ⟨z, rfl⟩ := (mem_pbIdeal_iff_sum hW).1 hb
  refine ⟨fun l => z l • a, mem_directSumOfIdeals.2 fun l => zsmul_mem (K := FractionalIdeal.coeToSubmodule _) ha _, ?_⟩
  change ∑ l, (pbBasis S W i l ⬝ᵥ pbFun S i) * z l • a = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dotProduct_comm, mul_smul_comm, mul_smul_comm, mul_comm]

/-- Proof of C.3 (a): `𝔟_i f_i ⊆ W_i`. -/
theorem idealLine_pbVec_le (i : ι) : idealLine (pbIdeal S W i) (pbVec S W i) ≤ pbStage S W (Enumeration.pos i + 1) := by
  rintro _ ⟨a, ha, rfl⟩
  rw [LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, pbVec, vecMul_eq_sum, Finset.smul_sum]
  refine sum_mem fun l _ => ?_
  have int : a * pbCoef S W i l ∈ (1 : FractionalIdealOf E) :=
    (mul_inv_le_one : pbIdeal S W i * _ ≤ 1) (FractionalIdeal.mul_mem_mul ha (pbCoef_mem l))
  rw [smul_smul]
  exact (idealSmul_one _).le (smul_mem_idealSmul int (zb_mem (fg_pbStage hW _) l))

end

/-- Proof of C.3 (a): `W_i = W_(i-1) ⊕ 𝔟_i f_i`, as `x - π_i(x) f_i ∈ W_(i-1)` for `x ∈ W_i`. -/
theorem pbStage_succ (h : pbIdeal S W i ≠ 0) :
    pbStage S W (Enumeration.pos i + 1) = pbStage S W (Enumeration.pos i) ⊔ idealLine (pbIdeal S W i) (pbVec S W i) ∧
      Disjoint (pbStage S W (Enumeration.pos i)) (idealLine (pbIdeal S W i) (pbVec S W i)) := by
  have value (a : E) : pbFun S i ⬝ᵥ a • pbVec S W i = a := by simp [pbFun_pbVec hW h]
  obtain ⟨-, -, kernel, -⟩ := pbFun_spec ((pbIdeal_eq_zero_iff hW i).not.1 h)
  refine ⟨le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ⟨hx.1, pbSpace_mono (Nat.le_succ _) hx.2⟩)
    (idealLine_pbVec_le hW i)), Submodule.disjoint_def.2 ?_⟩
  · have multiple := smul_mem_idealLine ((mem_pbIdeal hW).2 ⟨x, hx, rfl⟩) (pbVec S W i)
    have ⟨inModule, inSpace⟩ := sub_mem hx (idealLine_pbVec_le hW i multiple)
    rw [← sub_add_cancel x ((pbFun S i ⬝ᵥ x) • pbVec S W i)]
    exact Submodule.add_mem_sup ⟨inModule, (kernel _ inSpace).1 (by rw [dotProduct_sub, value, sub_self])⟩ multiple
  · rintro _ hx ⟨a, -, rfl⟩
    obtain rfl : a = 0 := (value a).symm.trans (pbFun_eq_zero hx.2)
    exact map_zero _

/-- The `f_i` are independent modulo `S`: apply `π_i` for the last `i` with `c_i ≠ 0`. -/
private theorem eq_zero_of_sum_mem {c : PbIdx S W → E} (h : ∑ i, c i • pbVec S W i ∈ S) : c = 0 := by
  by_contra h0
  obtain ⟨i, hi, last⟩ := Set.exists_max_image {i | c i ≠ 0} (fun i => Enumeration.pos i.1) (Set.toFinite _)
    (Function.ne_iff.1 h0)
  have other (j) (hj : j ≠ i) : pbFun S i ⬝ᵥ c j • pbVec S W j = 0 := by
    by_cases hc : c j = 0
    · simp [hc]
    obtain ⟨a, ha, ha0⟩ := exists_mem_ne_zero j.2
    have lt : Enumeration.pos j.1 < Enumeration.pos i.1 :=
      (last j hc).lt_of_ne fun e => hj (Subtype.ext (pos_injective e))
    exact pbFun_eq_zero (Submodule.smul_mem _ _ (pbSpace_mono lt ((Submodule.smul_mem_iff _ ha0).1
      (idealLine_pbVec_le hW j (smul_mem_idealLine ha _)).2)))
  have := pbFun_eq_zero (i := i.1) (Submodule.mem_sup_left h)
  rw [dotProduct_sum, Finset.sum_eq_single i (fun j _ => other j) (by simp), dotProduct_smul,
    pbFun_pbVec hW i.2] at this
  exact hi (by simpa using this)

/-- Lemma C.3 (a): a pseudo-basis of `W''`. -/
theorem isPseudoBasis_pbCompl :
    IsPseudoBasis (pbCompl S W) (fun i : PbIdx S W => pbIdeal S W i) fun i => pbVec S W i :=
  ⟨fun i => i.2, Fintype.linearIndependent_iff.2 fun _ h => congrFun (eq_zero_of_sum_mem hW (h ▸ zero_mem S)), rfl⟩

theorem span_pbCompl_inf : Submodule.span E (pbCompl S W : Set (ι → E)) ⊓ S = ⊥ := by
  rw [(isPseudoBasis_pbCompl hW).span_eq, eq_bot_iff]
  rintro x ⟨hx, h⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx
  simp [eq_zero_of_sum_mem hW h]

theorem inf_sup_pbCompl : W ⊓ S.restrictScalars (𝓞 E) ⊔ pbCompl S W = W := by
  have stage (n) (hn : n ≤ Enumeration.card ι) : pbStage S W n ≤ W ⊓ S.restrictScalars (𝓞 E) ⊔ pbCompl S W := by
    induction n with
    | zero => simp [pbStage, pbSpace]
    | succ n ih =>
      obtain ⟨i, rfl⟩ : ∃ i : ι, Enumeration.pos i = n := ⟨Enumeration.equiv ι ⟨n, hn⟩, by simp [Enumeration.pos]⟩
      by_cases h : pbIdeal S W i = 0
      · exact ((pbIdeal_eq_zero_iff hW i).1 h).trans_le (ih (Nat.le_of_succ_le hn))
      · exact (pbStage_succ hW h).1.trans_le (sup_le (ih (Nat.le_of_succ_le hn)) (le_sup_of_le_right
          (le_iSup (fun i : PbIdx S W => idealLine (pbIdeal S W i) (pbVec S W i)) ⟨i, h⟩)))
  refine le_antisymm (sup_le inf_le_left (iSup_le fun i => (idealLine_pbVec_le hW i.1).trans inf_le_left)) fun x hx =>
    stage _ le_rfl ⟨hx, show x ∈ pbSpace S _ from ?_⟩
  rw [pi_eq_sum_univ' x]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (single_mem_pbSpace (Fin.is_lt _))

/-- Lemma C.3 (a): for `W' = 0` it is a pseudo-basis of `W`. -/
theorem isPseudoBasis_pb : IsPseudoBasis W (fun i : PbIdx ⊥ W => pbIdeal ⊥ W i) fun i => pbVec ⊥ W i := by
  have e : pbCompl ⊥ W = W := by simpa using inf_sup_pbCompl (S := ⊥) hW
  simpa only [e] using isPseudoBasis_pbCompl (S := ⊥) hW

omit hW

namespace HermitianLattice

section Quotient
variable {M : HermitianLattice E ι} {G : Matrix ι ι E} (hG : M.metric.Over G) {W' W : M.Saturated} (h : W' ≤ W)

include h in
/-- Lemma C.3 (a): `W''` is saturated, and `W = W' ⊕ W''`. -/
theorem pbCompl_spec : M.IsSaturated (pbCompl W'.span W.1) ∧
    W'.1 ⊓ pbCompl W'.span W.1 = ⊥ ∧ W'.1 ⊔ pbCompl W'.span W.1 = W.1 := by
  have hs := inf_sup_pbCompl (S := W'.span) (M.fg_of_le W.2.le)
  have hi (x) (hx : x ∈ W'.span) (h) : x = 0 := (span_pbCompl_inf (S := W'.span) (M.fg_of_le W.2.le)).le ⟨h, hx⟩
  rw [show W.1 ⊓ W'.span.restrictScalars _ = W'.1 from le_antisymm (fun x hx => W'.2.mem x (W.2.le hx.1) hx.2)
    fun x hx => ⟨h hx, Submodule.subset_span hx⟩] at hs
  have hle := le_sup_right.trans hs.le
  refine ⟨⟨hle.trans W.2.le, fun x hx h' => ?_⟩,
    eq_bot_iff.2 fun x hx => hi x (Submodule.subset_span hx.1) (Submodule.subset_span hx.2), hs⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hs.ge (W.2.mem x hx (Submodule.span_mono hle h')))
  rwa [hi y (Submodule.subset_span hy) ((Submodule.add_mem_iff_left _ (Submodule.subset_span hz)).1 h'), zero_add]

variable {κ : Type} [Fintype κ] [DecidableEq κ] {B : Matrix κ ι E} (hB : Function.Surjective B.mulVec)
  (hk : LinearMap.ker B.mulVecLin = W'.span)

include hG h hk in
private theorem push_pull_pbVec :
    ∃ hA : Function.Injective (B * (of fun i : PbIdx W'.span W.1 => pbVec W'.span W.1 i)ᵀ).mulVec,
      ((W.asLattice.pushForward B hB).pull _ hA).carrierModule =
        directSumOfIdeals (fun i : PbIdx W'.span W.1 => pbIdeal W'.span W.1 i) ∧
        ((W.asLattice.pushForward B hB).pull _ hA).metric.Over (pbQuotGram W'.span W.1 G) := by
  have indep : LinearIndependent E fun i : PbIdx W'.span W.1 => B *ᵥ pbVec W'.span W.1 i :=
    Fintype.linearIndependent_iff.2 fun c e =>
      congrFun (eq_zero_of_sum_mem (M.fg_of_le W.2.le) (hk.le (by simpa using e)))
  have hA : Function.Injective (B * (of fun i : PbIdx W'.span W.1 => pbVec W'.span W.1 i)ᵀ).mulVec :=
    mulVec_injective_iff.2 indep
  refine ⟨hA, ?_, ?_⟩
  · refine .trans (congrArg (preimageUnder _) ?_)
      ((isPseudoBasis_pbCompl W.asLattice.finitelyGenerated).imageUnder indep).preimageUnder_eq
    change Submodule.map _ W.1 = Submodule.map _ (pbCompl _ W.1)
    conv_lhs => rw [← (pbCompl_spec h).2.2, Submodule.map_sup]
    exact sup_eq_right.2 (.trans (b := ⊥) (fun _ ⟨_, hx, e⟩ => e ▸ hk.ge (Submodule.subset_span hx)) bot_le)
  · refine (Matrix.ext fun i j => ?_ : _ = pbQuotGram W'.span W.1 G) ▸ (hG.pushForward B hB).pullBack _ hA
    rw [Matrix.mul_assoc]
    exact dot_push_eq hG hB hk ..

/-- The encoding (Definition C.2) of `W / W'`: the ideals `𝔟_i` and the Gram matrix of the components of the `f_i`
orthogonal to `W'_E`. -/
@[expose] noncomputable def quotData : LatData E (PbIdx W'.span W.1) :=
  ⟨fun i => pbIdeal W'.span W.1 i, fun i => i.2, pbQuotGram W'.span W.1 G,
    by exact (push_pull_pbVec hG h (quotientMatrix_surjective _) (ker_quotientMatrix _)).elim fun _ e => e.2.totPos⟩

include hk in
/-- Lemma C.3 (a), last assertion: `quotData` is `W / W'`, for any coordinates `B` of the quotient, in the basis of the
images of the `f_i`. -/
theorem lat_quotData :
    ∃ hA : Function.Injective (B * (of fun i : PbIdx W'.span W.1 => pbVec W'.span W.1 i)ᵀ).mulVec,
      (quotData hG h).lat = (W.asLattice.pushForward B hB).pull _ hA :=
  (push_pull_pbVec hG h hB hk).imp fun _ e => HermitianLattice.ext e.1.symm (Metric.ext (funext e.2).symm)

end Quotient

variable (M : HermitianLattice E ι) [M.Full]

theorem pbIdeal_ne_zero (i : ι) : pbIdeal ⊥ M.carrierModule i ≠ 0 := by
  have b := isPseudoBasis_pb M.finitelyGenerated
  have card : Fintype.card (PbIdx ⊥ M.carrierModule) = Fintype.card ι := by
    rw [← finrank_span_eq_card b.indep, ← b.span_eq, show Submodule.span E _ = ⊤ from Full.span_eq (M := M),
      finrank_top, finrank_fintype_fun_eq_card]
  obtain ⟨j, rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨Subtype.val_injective, card⟩).2 i
  exact j.2

theorem isPseudoBasis_pbMat : IsPseudoBasis M.carrierModule (pbIdeal ⊥ M.carrierModule) (pbMat M.carrierModule).col :=
  (isPseudoBasis_pb M.finitelyGenerated).comp_equiv (Equiv.subtypeUnivEquiv M.pbIdeal_ne_zero).symm

theorem isUnit_pbMat : IsUnit (pbMat M.carrierModule) := linearIndependent_cols_iff_isUnit.1 M.isPseudoBasis_pbMat.indep

theorem pbMat_injective : Function.Injective (pbMat M.carrierModule).mulVec :=
  mulVec_injective_iff_isUnit.2 M.isUnit_pbMat

/-- The encoding (Definition C.2) of a lattice of full rank whose metric is given by `G`, in the coordinates
`pbMat M.carrierModule`. -/
@[expose] noncomputable def data {G : Matrix ι ι E} (hG : M.metric.Over G) : LatData E ι :=
  ⟨pbIdeal ⊥ M.carrierModule, M.pbIdeal_ne_zero, (pbMat M.carrierModule)ᵀ * G * pbMat M.carrierModule,
    (hG.pullBack _ M.pbMat_injective).totPos⟩

theorem lat_data {G : Matrix ι ι E} (hG : M.metric.Over G) :
    (M.data hG).lat = M.pull (pbMat M.carrierModule) M.pbMat_injective :=
  HermitianLattice.ext M.isPseudoBasis_pbMat.preimageUnder_eq.symm
    (Metric.ext (funext (hG.pullBack _ M.pbMat_injective)).symm)

end HermitianLattice

end QL
