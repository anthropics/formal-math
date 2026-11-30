/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.GMSS99.Svp
public import QL.Algo.Lattice.Rat.Poly
import QLStatement.Base.Number.Places
import QL.Lattice.Euclid.Flag.Basic

/-! # [Mic08]: what the reductions share

Lemma 1 (a basis adapted to a subspace) and the bases `B^(j)` and vectors `2^j b_i` of Theorems 3 and 6. Euclidean
norm, rank `n` in dimension `d`. -/

public section

namespace QL.Common.Mic08

open Matrix GMSS99 Alg

variable {d n : ℕ} {B : RatMatrix d n} {W : Submodule ℚ (RatVector d)} {i : Fin n} {j : ℕ} {v : RatVector d}

theorem Uses.mem (h : Uses B i v) : v ∈ qlat B := by
  obtain ⟨z, -, rfl⟩ := h
  exact mulVec_mem_qlat B z

theorem Uses.neg (h : Uses B i v) : Uses B i (-v) := by
  obtain ⟨z, ne, rfl⟩ := h
  exact ⟨-z, neg_ne_zero.2 ne, by simp [mulVec_neg]⟩

theorem uses_col (B : RatMatrix d n) (i : Fin n) : Uses B i (B.col i) :=
  ⟨Pi.single i 1, by simp, by simp [mulVec_ratV_single]⟩

/-- A vector lies in the span of some members of a basis if and only if its other coordinates vanish. -/
theorem mulVec_mem_span_image (hB : HasIndependentColumns B) {s : Set (Fin n)} {x : RatVector n} :
    B *ᵥ x ∈ Submodule.span ℚ (B.col '' s) ↔ ∀ i ∉ s, x i = 0 := by
  have comb (y : Fin n →₀ ℚ) : Finsupp.linearCombination ℚ B.col y = B *ᵥ y := by
    ext
    simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, mulVec, dotProduct, mul_comm]
  simp only [Finsupp.mem_span_image_iff_linearCombination, Finsupp.mem_supported', comb,
    (isBasis_iff_injective.1 hB).eq_iff]
  exact ⟨fun ⟨_, vanish, eq⟩ => eq ▸ vanish, fun vanish => ⟨Finsupp.equivFunOnFinite.symm x, vanish, rfl⟩⟩

/-! ## Lemma 1, for every method for the Smith normal form -/

theorem mem_outside : i ∈ outside B (projAlong W) ↔ B.col i ∉ W := by simp [outside, projAlong_eq_zero]

section
variable [∀ r ν, (smithTask r ν).Method]

/-- The output of the algorithm of Lemma 1: the basis `B U`, where `U` brings `H B` into Smith normal form and `W` is
the kernel of `H`. -/
@[expose] noncomputable def adapt (B : RatMatrix d n) (W : Submodule ℚ (RatVector d)) : RatMatrix d n :=
  B * (RatLat.kerFirst (projAlong W * B)).map (↑)

theorem sure_adaptFrom {S : Interface} {ans : AllowedAnswers S} :
    (adaptFrom B (projAlong W * B)).Sure ans (· = adapt B W) := by
  rintro _ ⟨_, first, second⟩
  rw [out_step.1 second, out_step.1 first, adapt]

theorem sure_adaptKer {S : Interface} {ans : AllowedAnswers S} : (adaptKer B (projAlong W)).Sure ans (· = adapt B W) :=
  .step_bind sure_adaptFrom

instance {S : Interface} {M : RatMatrix d n} : Alg.NoCalls (adaptFrom B M : Alg S _) := by walk !

instance {S : Interface} {H : RatMatrix d d} : Alg.NoCalls (adaptKer B H : Alg S _) := by walk !

theorem isBasis_adaptFrom {S : Interface} {ans : AllowedAnswers S} {M : RatMatrix d n} (hB : HasIndependentColumns B) :
    (adaptFrom B M).Sure ans HasIndependentColumns :=
  .step_bind (.step (hB.mul_int (RatLat.isUnit_det_kerFirst _).ne_zero))

/-- [Mic08, Lemma 1]; the time is `brisk_adaptKer`. -/
theorem adapt_spec (hB : HasIndependentColumns B) : HasIndependentColumns (adapt B W) ∧ qlat (adapt B W) = qlat B ∧
    ∃ h, qlat (headOf (adapt B W) (Module.finrank ℚ (qsub B ⊓ W :)) h) = qlat B ⊓ W.restrictScalars ℤ := by
  have unit := RatLat.isUnit_det_kerFirst (projAlong W * B)
  have basis : HasIndependentColumns (adapt B W) := hB.mul_int unit.ne_zero
  obtain ⟨k, le, meet⟩ := RatLat.exists_span_kerFirst (projAlong W * B) (v := B.col)
    (φ := (projAlong W).mulVecLin.restrictScalars ℤ) fun z => by
      rw [latticePoint_col, ← mulVec_mulVec]
      rfl
  have head : qlat (headOf (adapt B W) k le) = qlat B ⊓ W.restrictScalars ℤ := by
    rw [LinearMap.ker_restrictScalars, ker_projAlong] at meet
    rw [qlat, spannedLattice, range_col_headOf]
    exact .trans (congrArg (fun f => Submodule.span ℤ (f '' _)) (funext fun j => (latticePoint_col B _).symm)) meet
  obtain rfl : Module.finrank ℚ (qsub B ⊓ W :) = k := by
    rw [← finrank_qlat_inf, ← head, (basis.headOf le).finrank_qlat]
  exact ⟨basis, latP_eq_iff_qlat.1 (latP_mul B unit), le, head⟩

theorem isBasis_adapt (hB : HasIndependentColumns B) : HasIndependentColumns (adapt B W) := (adapt_spec hB).1

theorem qlat_adapt (hB : HasIndependentColumns B) : qlat (adapt B W) = qlat B := (adapt_spec hB).2.1

theorem lat_adapt (hB : HasIndependentColumns B) : latticeOf (adapt B W) = latticeOf B :=
  latP_eq_iff_qlat.2 (qlat_adapt hB)

/-- A lattice vector lies outside `W` if and only if it uses one of the last members of the adapted basis. -/
theorem notMem_iff_uses (hB : HasIndependentColumns B) (hv : v ∈ qlat B) :
    v ∉ W ↔ ∃ i ∈ outside (adapt B W) (projAlong W), Uses (adapt B W) i v := by
  obtain ⟨basis, same, rank_le, head⟩ := adapt_spec (W := W) hB
  have head_span : headSub (adapt B W) (Module.finrank ℚ (qsub B ⊓ W :)) = qsub B ⊓ W := by
    rw [← qsub_headOf rank_le, ← span_qlat, head, linearSpan_inf_restrictScalars, span_qlat]
  have mem_iff {u} (hu : u ∈ qlat (adapt B W)) :
      u ∈ W ↔ u ∈ headSub (adapt B W) (Module.finrank ℚ (qsub B ⊓ W :)) := by
    simp [head_span, mem_qsub_of_mem_qlat (same.le hu)]
  have late {i} : i ∈ outside (adapt B W) (projAlong W) ↔ ¬i.1 < Module.finrank ℚ (qsub B ⊓ W :) := by
    rw [mem_outside, mem_iff (col_mem_qlat _ i)]
    exact ⟨mt col_mem_headSub, basis.notMem_span_image (s := {l | l.1 < _})⟩
  obtain ⟨z, rfl⟩ := mem_qlat.1 (same.ge hv)
  rw [mem_iff (mulVec_mem_qlat _ z), headSub, mulVec_mem_span_image basis]
  simp [late, Uses, basis.mulVec_ratV_injective.eq_iff]

end

/-! ## Powers of two -/

theorem inside_pow (hB : HasIndependentColumns B) (i : Fin n) (j : ℕ) : Inside B (powBasis B i j, powCol B i j) := by
  simpa [powBasis, powCol] using inside_scaleCol (k := 2 ^ (j + 1)) hB i (by positivity) (2 ^ j)

theorem isBasis_powBasis (hB : HasIndependentColumns B) : HasIndependentColumns (powBasis B i j) :=
  (inside_pow hB i j).1

private theorem mem_qlat_powBasis : v ∈ qlat (powBasis B i j) ↔ ∃ z, 2 ^ (j + 1) ∣ z i ∧ B *ᵥ ratV z = v := by
  simpa [powBasis] using mem_qlat_scaleCol (B := B) (k := 2 ^ (j + 1))

private theorem add_powCol (z : Fin n → ℤ) : B *ᵥ ratV z + powCol B i j = B *ᵥ ratV (z + Pi.single i (2 ^ j)) := by
  simpa [powCol] using mulVec_add_col B z i (2 ^ j)

private theorem sub_powCol (z : Fin n → ℤ) : B *ᵥ ratV z - powCol B i j = B *ᵥ ratV (z + Pi.single i (-2 ^ j)) := by
  simpa [powCol, sub_eq_add_neg] using mulVec_add_col B z i (-2 ^ j)

/-- The vector uses `b_i` a number of times in `2^j (2ℤ + 1)`, which is not zero. -/
theorem uses_add_powCol (h : v ∈ qlat (powBasis B i j)) : Uses B i (v + powCol B i j) := by
  obtain ⟨z, ⟨a, ha⟩, rfl⟩ := mem_qlat_powBasis.1 h
  refine ⟨_, ?_, add_powCol z⟩
  have coord : (z + Pi.single i (2 ^ j) : Fin n → ℤ) i = 2 ^ j * (2 * a + 1) := by
    rw [Pi.add_apply, Pi.single_eq_same, ha]
    ring
  rw [coord]
  exact mul_ne_zero (by positivity) (by omega)

@[inherit_doc uses_add_powCol]
theorem uses_sub_powCol (h : v ∈ qlat (powBasis B i j)) : Uses B i (v - powCol B i j) := by
  simpa [sub_eq_add_neg, add_comm] using (uses_add_powCol (neg_mem h)).neg

/-- The list of the columns other than `i`. -/
theorem setOf_mem_others (B : RatMatrix d n) (i : Fin n) :
    {w | w ∈ ((List.finRange n).filter (· ≠ i)).map B.col} = B.col '' {j | j ≠ i} := by
  ext
  simp

theorem mulVec_mem_others (hB : HasIndependentColumns B) {x : RatVector n} :
    B *ᵥ x ∈ listSpan ℚ (((List.finRange n).filter (· ≠ i)).map B.col) ↔ x i = 0 := by
  rw [listSpan, setOf_mem_others, mulVec_mem_span_image hB]
  simp

private theorem gapSq_pos (hB : HasIndependentColumns B) : 0 < gapSq B i := by
  refine (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne'
    (IsFormallyReal.dotProduct_self_eq_zero.not.2 (projAlong_eq_zero.not.2 ?_))
  rw [← mulVec_single_one, mulVec_mem_others hB]
  simp

/-- `α |x_i| ≤ ‖B x‖` -/
private theorem sq_mul_gapSq_le (hB : HasIndependentColumns B) (x : RatVector n) :
    x i ^ 2 * gapSq B i ≤ B *ᵥ x ⬝ᵥ B *ᵥ x := by
  set W := listSpan ℚ (((List.finRange n).filter (· ≠ i)).map B.col)
  have image : projAlong W *ᵥ B *ᵥ x = x i • (projAlong W *ᵥ B.col i) := by
    rw [← mulVec_smul, projAlong_eq_projAlong, ← mulVec_single_one, ← mulVec_smul, ← mulVec_sub, mulVec_mem_others hB]
    simp
  calc x i ^ 2 * gapSq B i = projAlong W *ᵥ B *ᵥ x ⬝ᵥ projAlong W *ᵥ B *ᵥ x := by
        rw [image, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
        rfl
    _ ≤ B *ᵥ x ⬝ᵥ B *ᵥ x := norm_pt_le_iff_dot.1 (pt_projAlong W _ ▸ Submodule.norm_starProjection_apply_le ..)

private theorem exists_two_pow_mul_odd {a : ℤ} (ha : a ≠ 0) : ∃ (j : ℕ) (b : ℤ), a = 2 ^ j * (2 * b + 1) := by
  obtain ⟨j, m, ⟨b, rfl⟩, abs_eq⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 ha)
  obtain pos | neg := Int.natAbs_eq a
  · exact ⟨j, b, by rw [pos, abs_eq]; push_cast; ring⟩
  · exact ⟨j, -b - 1, by rw [neg, abs_eq]; push_cast; ring⟩

/-- For the highest power `2^j` that divides the `i`-th coordinate of `v`, the vectors `v ± 2^j b_i` lie in
`L(B^(j))`, and `4^j ≤ r / α²` if `‖v‖² ≤ r`. -/
theorem Uses.exists_mem_exps (hB : HasIndependentColumns B) (h : Uses B i v) {r : ℚ} (short : v ⬝ᵥ v ≤ r) :
    ∃ j ∈ exps (r / gapSq B i),
      v + powCol B i j ∈ qlat (powBasis B i j) ∧ v - powCol B i j ∈ qlat (powBasis B i j) := by
  obtain ⟨a, ne, rfl⟩ := h
  obtain ⟨j, b, coord⟩ := exists_two_pow_mul_odd ne
  have odd_sq : (1 : ℚ) ≤ (2 * b + 1) ^ 2 := by
    have : (2 * b + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs this)
  have pow_le : ((4 ^ j : ℕ) : ℚ) ≤ r / gapSq B i :=
    calc ((4 ^ j : ℕ) : ℚ) = (2 ^ j) ^ 2 * 1 := by rw [← pow_mul, mul_comm j, pow_mul]; norm_num
      _ ≤ (2 ^ j) ^ 2 * (2 * b + 1) ^ 2 := by gcongr
      _ = ratV a i ^ 2 := by simp [coord, mul_pow]
      _ ≤ B *ᵥ ratV a ⬝ᵥ B *ᵥ ratV a / gapSq B i := (le_div_iff₀ (gapSq_pos hB)).2 (sq_mul_gapSq_le hB _)
      _ ≤ r / gapSq B i := div_le_div_of_nonneg_right short (gapSq_pos hB).le
  refine ⟨j, List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) (Nat.le_floor pow_le))), ?_, ?_⟩
  · refine mem_qlat_powBasis.2 ⟨_, ⟨b + 1, ?_⟩, (add_powCol a).symm⟩
    rw [Pi.add_apply, Pi.single_eq_same, coord]
    ring
  · refine mem_qlat_powBasis.2 ⟨_, ⟨b, ?_⟩, (sub_powCol a).symm⟩
    rw [Pi.add_apply, Pi.single_eq_same, coord]
    ring

theorem lt_length_of_mem_exps {r : ℚ} (h : j ∈ exps r) : j < (exps r).length := by
  simpa [exps] using h

/-! ## Time -/

variable {Γ : Ctx} {d n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)} {r : Γ.ι → ℚ}

theorem brisk_adaptFrom {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {M : ∀ i, RatMatrix (d i) (n i)} (hn : PolyFin Γ n) (hB : Poly Γ B) (hM : Poly Γ M) :
    Brisk Γ ans fun i => adaptFrom (B i) (M i) := by
  refine .bind (.step _ ?_) (.step _ ?_) <;> poly

/-- [Mic08, Lemma 1], the time. -/
theorem brisk_adaptKer {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {H : ∀ i, RatMatrix (d i) (d i)} (hn : PolyFin Γ n) (hB : Poly Γ B) (hH : Poly Γ H) :
    Brisk Γ ans fun i => adaptKer (B i) (H i) :=
  .bind (.step _ (by poly)) (brisk_adaptFrom hn.weaken hB.weaken .var)

derive_poly outside

theorem polyU_exps (hr : Poly Γ r) : PolyU Γ fun i => (exps (r i)).length := by
  simp only [exps, List.length_range]
  poly

@[poly] theorem poly_exps (hr : Poly Γ r) : Poly Γ fun i => exps (r i) :=
  (Poly.list_range (polyU_exps hr)).congr fun _ => by simp [exps]

@[poly] theorem low_gapSq {j : ∀ i, Fin (n i)} (hB : Low Γ B) (hd : PBd Γ fun i => Fintype.card (Fin (d i))) :
    LowElt Γ fun i => gapSq (B i) (j i) := by
  have others : Low Γ fun i => (B i)ᵀ.submatrix (Subtype.val : {k // k ≠ j i} → _) id := hB.transpose.submatrix
  have span i : listSpan ℚ (((List.finRange (n i)).filter (· ≠ j i)).map (B i).col) =
      .span ℚ (Set.range ((B i)ᵀ.submatrix (Subtype.val : {k // k ≠ j i} → _) id).row) := by
    rw [listSpan, setOf_mem_others, Set.image_eq_range]
    rfl
  have image := LowVec.mulVec (Low.one.matrix_sub (others.projOf_span hd)) (.col (k := j) hB) hd
  simpa only [gapSq, projAlong, span] using LowElt.dotProduct image image hd

@[poly] theorem poly_gapSq {j : ∀ i, Fin (n i)} (hn : PolyFin Γ n) (hB : Poly Γ B) (hj : Poly Γ j) :
    Poly Γ fun i => gapSq (B i) (j i) := by
  have dim := hB.enum_of_matrix
  have image : Poly Γ fun i =>
    projAlong (listSpan ℚ (((List.finRange (n i)).filter (· ≠ j i)).map (B i).col)) *ᵥ (B i).col (j i) := by poly
  exact (low_gapSq (.of_poly hB) dim.card_bd).resize (.const 1) (.dotProduct (.const 1) image image)

derive_poly powBasis powCol given enum (Fin n), unary j

end QL.Common.Mic08
