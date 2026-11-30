/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.Algo.Lattice.Qary
public import QLStatement.P02.PartOne
public import QL.P02.Tower.Small
import QL.Cited.GMSS99.Svp
import QL.Prob.Test.Solvers
import QL.Prob.Tail.Chebyshev
import QL.Lattice.Geometry.Transference

/-! # Paper 2, Corollaries 9.1 and 11.2: the lattices `Λ^⊥(𝐀)`; oracles for SIS from other oracles -/

public section

namespace QL.P02

attribute [sign] End.ClassNumbers

/-! ## The lattices `Λ^⊥(𝐀)` -/

section
open Euclid Real Matrix Common End

variable {n m q : ℕ} {γ δ : ℚ}

/-- The vector `z^(i)`: the entry `1` in position `i` and the entries of `3 x` elsewhere. -/
private def shortVec (i : Fin m) (x : {j // j ≠ i} → Bool) : Fin m → ℤ := fun j =>
  if e : j = i then 1 else 3 * (x ⟨j, e⟩).toNat

private theorem shortVec_self (i : Fin m) (x) : shortVec i x i = 1 := by simp [shortVec]

/-- `𝐀 z^(i) = 0` -/
private abbrev Kills (i : Fin m) (x : {j // j ≠ i} → Bool) (A : SisInst n m q) : Prop :=
  (A *ᵥ fun j => (shortVec i x j : ZMod q)) = 0

private theorem norm_shortVec_le (i : Fin m) (x) : ‖integerPoint (shortVec i x)‖ ≤ √(1 + 9 * (m - 1)) := by
  have entry (j) (hj : j ∈ Finset.univ.erase i) : ‖integerPoint (shortVec i x) j‖ ^ 2 ≤ 9 := by
    simp only [castPoint_apply, eq_intCast, shortVec, dite_eq_right (Finset.ne_of_mem_erase hj)]
    cases x _ <;> norm_num
  rw [EuclideanSpace.norm_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine sqrt_le_sqrt (add_le_add (by simp [shortVec]) ((Finset.sum_le_card_nsmul _ _ 9 entry).trans_eq ?_))
  simp [Nat.cast_sub i.pos, mul_comm]

/-- The matrix of the `z^(i)` is congruent to the identity modulo `3`, hence nonsingular. -/
private theorem linearIndependent_shortVec (x : ∀ i : Fin m, {j // j ≠ i} → Bool) :
    LinearIndependent ℝ fun i => integerPoint (shortVec i (x i)) := by
  let Z : Matrix (Fin m) (Fin m) ℤ := of fun i => shortVec i (x i)
  have mod_three : (Int.castRingHom (ZMod 3)).mapMatrix Z = 1 := by
    ext i j
    by_cases e : j = i
    · simp [Z, shortVec, e, Matrix.one_apply]
    · simp [Z, shortVec, e, one_apply_ne' e, show (3 : ZMod 3) = 0 from rfl]
  have det_ne : Z.det ≠ 0 := fun e => by
    have det_mod := (Int.castRingHom (ZMod 3)).map_det Z
    rw [e, mod_three, det_one, map_zero] at det_mod
    exact zero_ne_one det_mod
  refine .of_comp (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap
    (linearIndependent_rows_of_det_ne_zero (A := (Int.castRingHom ℝ).mapMatrix Z) ?_)
  rw [← RingHom.map_det]
  simpa using det_ne

/-- As `‖z‖²` is an integer, `‖z‖ ≤ β`. -/
theorem sol_of_norm_lt {A : SisInst n m q} {z : Fin m → ℤ}
    (mem : toSpace (fun j => (z j : ℚ)) ∈ kernelLattice A) (ne : z ≠ 0)
    (lt : ‖toSpace fun j => (z j : ℚ)‖ < 3 * γ * √m) :
    (SIS n m q √⌊9 * γ ^ 2 * m⌋₊).IsSolution A z := by
  obtain ⟨y, hy, e⟩ := mem_qperp.1 mem
  obtain rfl : z = y := funext fun j => by simpa [toSpace] using e j
  refine ⟨sqrt_le_sqrt ?_, ne, hy⟩
  have sq_lt : ‖toSpace fun j => (z j : ℚ)‖ ^ 2 < 9 * γ ^ 2 * m :=
    calc _ < (3 * γ * √m) ^ 2 := pow_lt_pow_left₀ lt (norm_nonneg _) two_ne_zero
      _ = _ := by rw [mul_pow, mul_pow, sq_sqrt m.cast_nonneg]; norm_num
  rw [EuclideanSpace.real_norm_sq_eq] at sq_lt
  have rat_le : ((∑ j, z j ^ 2).toNat : ℚ) ≤ 9 * γ ^ 2 * m := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by positivity), ← Rat.cast_le (K := ℝ)]
    simpa [toSpace] using sq_lt.le
  exact_mod_cast Int.toNat_le.1 (Nat.le_floor rat_le)

variable [NeZero q]

omit [NeZero q] in
/-- PAPER. P02, first sentence of Section 9: the index of `Λ^⊥(𝐀)` in `ℤ^m` divides `q^n`. -/
theorem exists_index_qperp [NeZero q] (A : SisInst n m q) : ∃ i : ℕ, i ∣ q ^ n ∧
    (kernelLattice A).toAddSubgroup.relIndex (integerLattice (Fin m)).toAddSubgroup = i ∧
      covolume (kernelLattice A) = i :=
  ⟨_, by simpa using (Submodule.span ℤ (Set.range A.col)).toAddSubgroup.card_addSubgroup_dvd_card,
    (relIndex_relationLattice _).trans (index_relations _), covol_relationLattice _⟩

/-- `𝐚_i + 3 𝐀' x` is uniform. -/
private theorem pr_shortVec (i : Fin m) (x) :
    (uniformLaw (SisInst n m q)).prob {A | Kills i x A} = ((q : ℝ) ^ n)⁻¹ := by
  simpa using PMF.pr_eq_of_map_uniform
    (uniformLaw_matrix_map_mulVec (ι := Fin n) (v := fun j => (shortVec i x j : ZMod q)) (j := i)
    (by simp [shortVec_self])) 0

variable (h : ClassNumbers n m q γ δ)
include h

/-- Proof of Corollary 9.1 (b): `nd(Λ^⊥(𝐀)) ≤ q^(n/m)`. -/
theorem nd_qperp_le (A : SisInst n m q) : normalizedDet (kernelLattice A) ≤ (q : ℝ) ^ (n / m : ℝ) := by
  have ne : m ≠ 0 := Nat.one_le_iff_ne_zero.1 h.one_le_m
  obtain ⟨i, dvd, -, index⟩ := exists_index_qperp A
  refine le_of_pow_le_pow_left₀ ne (by positivity) ?_
  calc normalizedDet (kernelLattice A) ^ m = i := by
        rw [← index, ← (isLat_relationLattice A.col).nd_pow, rk_qperp]
    _ ≤ q ^ n := mod_cast Nat.le_of_dvd (pow_pos (NeZero.pos q) n) dvd
    _ = _ := by rw [← rpow_mul_natCast q.cast_nonneg, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 ne), rpow_natCast]

omit [NeZero q] in
/-- Proof of Corollary 9.1 (a), (b): `q^(n/m) < 2`. -/
theorem rpow_div_lt_two : (q : ℝ) ^ (n / m : ℝ) < 2 := by
  have ne : m ≠ 0 := Nat.one_le_iff_ne_zero.1 h.one_le_m
  refine lt_of_pow_lt_pow_left₀ m zero_le_two ?_
  rw [← rpow_mul_natCast q.cast_nonneg, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 ne), rpow_natCast]
  logs [h.le]

/-- P02 Corollary 9.1 (a), first claim. -/
theorem lam_one_qperp_lt (A : SisInst n m q) : successiveMinimum (kernelLattice A) 1 < 2 * √m := by
  have minkowski := (minkowski_transference (Euclid.isLat_relationLattice A.col) (by rw [rk_qperp]; exact h.one_le_m)).1
  rw [rk_qperp] at minkowski
  calc _ ≤ √m * normalizedDet (kernelLattice A) := minkowski
    _ ≤ √m * (q : ℝ) ^ (n / m : ℝ) := by grw [nd_qperp_le h A]
    _ < √m * 2 := mul_lt_mul_of_pos_left (rpow_div_lt_two h) (sqrt_pos.2 (mod_cast h.one_le_m))
    _ = _ := mul_comm ..

/-- For `x ≠ x'` both are counted with probability `q^(-2n)`: `x - x'` has an entry `±1`, and `3` is a unit. -/
private theorem pr_shortVec_and (i : Fin m) (x x') (ne : x ≠ x') :
    (uniformLaw (SisInst n m q)).prob {A | Kills i x A ∧ Kills i x' A} = (((q : ℝ) ^ n)⁻¹) ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  have unit : IsUnit ((shortVec i x j : ZMod q) - shortVec i x' j) := by
    have three := (ZMod.isUnit_iff_coprime 3 q).2 h.coprime.symm
    simp only [shortVec, dite_eq_right j.2]
    cases hx : x j <;> cases hx' : x' j <;> simp only [hx, hx', ne_eq, not_true] at hj
    exacts [by simpa using three, by simpa using three]
  simpa [sq] using PMF.pr_eq_of_map_uniform (uniformLaw_matrix_map_mulVec_pair (ι := Fin n) (i := i)
    (u := fun j => (shortVec i x j : ZMod q)) (by simp [shortVec_self]) (by simp [shortVec_self]) unit) 0

/-- `E Y = 2^(m-1) / q^n ≥ 4 m`; by `E Y² ≤ E Y + (E Y)²` and Chebyshev's inequality (`mul_pr_forall_not_le`),
`Pr[Y = 0] ≤ 1 / E Y ≤ 1 / 4m`. -/
private theorem pr_forall_shortVec_le (i : Fin m) :
    (uniformLaw (SisInst n m q)).prob {A | ∀ x, ¬Kills i x A} ≤ 1 / (4 * m) := by
  have mean_ge : 4 * m ≤ Fintype.card ({j // j ≠ i} → Bool) * ((q : ℝ) ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa using (Nat.cast_le (α := ℝ)).2 h.le
  have chebyshev := PMF.mul_pr_forall_not_le (S := .univ) _ (fun x _ => pr_shortVec i x)
    (fun x _ y _ => pr_shortVec_and h i x y) (lt_of_lt_of_le (by positivity) mean_ge)
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right mean_ge (PMF.pr_nonneg ..)).trans (by simpa using chebyshev)

/-- P02 Corollary 9.1 (a), second claim. -/
theorem le_pr_lam_qperp :
    3 / 4 ≤ (uniformLaw (SisInst n m q)).prob {A | successiveMinimum (kernelLattice A) m < 3 * √m} := by
  have hm := h.one_le_m
  have short (A : SisInst n m q) (x : ∀ i : Fin m, {j // j ≠ i} → Bool)
      (hx : ∀ i, Kills i (x i) A) : successiveMinimum (kernelLattice A) m < 3 * √m := by
    have mem (i) : integerPoint (shortVec i (x i)) ∈ kernelLattice A := integerPoint_mem_qperp.2 (hx i)
    refine (lam_le_of_linearIndependent hm (by simp) mem (linearIndependent_shortVec x) fun i =>
      norm_shortVec_le i _).trans_lt ?_
    rw [sqrt_lt' (by positivity), mul_pow, sq_sqrt m.cast_nonneg]
    linarith
  have fail : (uniformLaw (SisInst n m q)).prob {A | successiveMinimum (kernelLattice A) m < 3 * √m}ᶜ ≤ 1 / 4 :=
    calc _ ≤ (uniformLaw _).prob {A | ∃ i ∈ Finset.univ, ∀ x, ¬Kills i x A} := by
          refine PMF.pr_mono _ fun A long => by_contra fun all => long ?_
          simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_and, not_exists, not_forall, not_not] at all
          exact short A _ fun i => (all i).choose_spec
      _ ≤ (Finset.univ : Finset (Fin m)).card * (1 / (4 * m)) :=
        PMF.pr_exists_le _ _ fun i _ => pr_forall_shortVec_le h i
      _ = _ := by simp; field_simp
  rw [PMF.pr_compl] at fail
  exact le_trans (by norm_num) (sub_le_comm.1 fail)

/-- P02 Corollary 9.1 (b). -/
theorem sol_of_shortInKernel {A : SisInst n m q} {z} (hz : (ShortInKernel n m q γ).IsSolution A z) :
    (SIS n m q √⌊9 * γ ^ 2 * m⌋₊).IsSolution A z := by
  obtain ⟨mem, ne, short⟩ := hz
  rw [← toSpace_intCast] at mem short
  have hγ : (0 : ℝ) < γ := mod_cast one_pos.trans_le h.one_le
  have root_pos : 0 < √m := sqrt_pos.2 (mod_cast h.one_le_m)
  have norm_lt : ‖toSpace fun j => (z j : ℚ)‖ < 2 * γ * √m := by
    rcases short with short | short
    · calc _ ≤ γ * successiveMinimum (kernelLattice A) 1 := short
        _ < γ * (2 * √m) := by gcongr; exact lam_one_qperp_lt h A
        _ = _ := by ring
    · calc _ ≤ γ * √m * normalizedDet (kernelLattice A) := short
        _ < γ * √m * 2 := by gcongr; exact (nd_qperp_le h A).trans_lt (rpow_div_lt_two h)
        _ = _ := by ring
  exact sol_of_norm_lt mem ne (norm_lt.trans_le (by gcongr; norm_num))

end

open Real Submodule Matrix Common Alg End
open Euclid (successiveMinimum)

/-! ## A basis of `Λ^⊥(𝐀)` -/

section
variable {n m q : ℕ} [NeZero q] {A : Matrix (Fin n) (Fin m) (ZMod q)} {v : QVec (m + n)}

private theorem mem_spanQ_kernelGens : v ∈ listSpan ℚ (kernelGens A) ↔
    ∀ i, q * v (.natAdd m i) = -∑ j, ((A i j).cast : ℤ) * v (.castAdd n j) := by
  have ne : (q : ℚ) ≠ 0 := mod_cast NeZero.ne q
  rw [show listSpan ℚ (kernelGens A) = span ℚ (Set.range _) from congrArg (span ℚ) (Set.ext fun _ => List.mem_ofFn' ..),
    mem_span_range_iff_exists_fun]
  refine ⟨?_, fun h => ⟨fun j => v (.castAdd n j), funext (Fin.addCases (fun j => ?_) fun i => ?_)⟩⟩
  · rintro ⟨c, rfl⟩ i
    simp only [Finset.sum_apply, Pi.smul_apply, Fin.append_right, Fin.append_left, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  · simp [Pi.single_apply]
  · refine mul_left_cancel₀ ne ((h i).trans ?_).symm
    simp only [Finset.sum_apply, Pi.smul_apply, Fin.append_right, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp

private theorem mem_spanZ_one {k : ℕ} {v : QVec k} :
    v ∈ listSpan ℤ (cols (1 : QMat k)) ↔ ∃ z : Fin k → ℤ, ratV z = v := by
  rw [cols, listSpan_ofFn, mem_span_range_iff_exists_fun]
  exact exists_congr fun z => by simp [funext_iff, Finset.sum_apply, one_apply]

omit [NeZero q] in
/-- PAPER. P02 Section 9: if the integer matrix `A₀` represents `𝐀`, then the projection onto the first `m` coordinates
maps the integer vectors in the kernel of `(A₀ | q Id)` bijectively onto `Λ^⊥(𝐀)`. -/
theorem bijOn_kernel [NeZero q] {A₀ : Matrix (Fin n) (Fin m) ℤ} (rep : A₀.map (↑) = A) :
    Set.BijOn (fun v : Fin (m + n) → ℤ => toSpace (ratV fun j => v (.castAdd n j)))
      {v | (A₀ *ᵥ fun j => v (.castAdd n j)) + q • (fun i => v (.natAdd m i)) = 0} (kernelLattice A) := by
  have cast (z : Fin m → ℤ) (i) : (A *ᵥ fun j => (z j : ZMod q)) i = 0 ↔ (q : ℤ) ∣ (A₀ *ᵥ z) i := by
    simp [← rep, ← ZMod.intCast_zmod_eq_zero_iff_dvd, mulVec, dotProduct]
  refine ⟨fun v hv => ?_, fun v hv v' hv' same => ?_, fun x hx => ?_⟩
  · refine mem_qperp.2 ⟨fun j => v (.castAdd n j), funext fun i => (cast _ i).2 ⟨-v (.natAdd m i), ?_⟩, by simp⟩
    simpa [add_eq_zero_iff_eq_neg] using congrFun hv i
  · have head : (fun j => v (.castAdd n j)) = fun j => v' (.castAdd n j) :=
      funext fun j => by simpa using congrArg (· j) same
    have tail : q • (fun i => v (.natAdd m i)) = q • fun i => v' (.natAdd m i) := by
      rw [eq_neg_of_add_eq_zero_right hv, eq_neg_of_add_eq_zero_right hv', head]
    exact funext (Fin.addCases (congrFun head) (congrFun (nsmul_right_injective (NeZero.ne q) tail)))
  · obtain ⟨z, solves, coords⟩ := mem_qperp.1 hx
    choose w hw using fun i => (cast z i).1 (congrFun solves i)
    exact ⟨Fin.append z (-w), funext fun i => by simp [hw], PiLp.ext fun j => by simp [coords]⟩

private theorem exists_mem_kernel {x : QVec m} :
    (∃ v, (v ∈ listSpan ℤ (cols (1 : QMat (m + n))) ∧ v ∈ listSpan ℚ (kernelGens A)) ∧
      (fun j => v (.castAdd n j)) = x) ↔ toSpace x ∈ kernelLattice A := by
  have bij := bijOn_kernel (A := A) (A₀ := A.map ZMod.cast) (by ext; simp)
  have kernel {z : Fin (m + n) → ℤ} : ratV z ∈ listSpan ℚ (kernelGens A) ↔
      (A.map ZMod.cast *ᵥ fun j => z (.castAdd n j)) + q • (fun i => z (.natAdd m i)) = 0 := by
    rw [mem_spanQ_kernelGens, funext_iff]
    refine forall_congr' fun i => ?_
    rw [eq_neg_iff_add_eq_zero, add_comm, ← Int.cast_inj (α := ℚ)]
    simp [ratV, mulVec, dotProduct]
  constructor
  · rintro ⟨_, ⟨integral, mem⟩, rfl⟩
    obtain ⟨z, rfl⟩ := mem_spanZ_one.1 integral
    exact bij.mapsTo (kernel.1 mem)
  · intro hx
    obtain ⟨z, hz, same⟩ := bij.surjOn hx
    exact ⟨ratV z, ⟨mem_spanZ_one.2 ⟨_, rfl⟩, kernel.2 hz⟩, toSpace_injective same⟩

omit [NeZero q] in
/-- PAPER. P02 Section 9: so a basis of `Λ^⊥(𝐀)` can be computed by Fact 2.1 (c) (`perpOf`; the time is part of
Corollary 9.1). -/
theorem perpOf_spec [NeZero q] [∀ h k, (smithTask h k).Method] (A : Matrix (Fin n) (Fin m) (ZMod q)) :
    Common.HasIndependentColumns (perpOf A) ∧ Common.latticeOf (perpOf A) = kernelLattice A := by
  let proj : QVec (m + n) →ₗ[ℚ] QVec m := LinearMap.funLeft ℚ ℚ (Fin.castAdd n)
  have unit : Indep (cols (1 : QMat (m + n))) := indep_cols_iff.2 (by simp)
  obtain ⟨indep, -, meet⟩ := adapted_spec unit (kernelGens A)
  set r := latticeRank (latL (cols (1 : QMat (m + n))) ⊓ (spanL (kernelGens A)).restrictScalars ℤ) with hr
  set C := (adapted (cols (1 : QMat (m + n))) (kernelGens A)).take r with hC
  have mem {v} : v ∈ listSpan ℤ C ↔ v ∈ listSpan ℤ (cols (1 : QMat (m + n))) ∧ v ∈ listSpan ℚ (kernelGens A) := by
    rw [mem_spanZ, meet, mem_spanZ, mem_spanQ]
    rfl
  have indepC : Indep C := (indep.take r).1
  have injective : ∀ v ∈ listSpan ℚ (kernelGens A), proj v = 0 → v = 0 := fun v hv zero => by
    have head (j) : v (.castAdd n j) = 0 := congrFun zero j
    exact funext (Fin.addCases head fun i => by simpa [head, NeZero.ne q] using mem_spanQ_kernelGens.1 hv i)
  have projected : Indep (C.map proj) := by
    rw [← List.ofFn_get C, List.map_ofFn, indep_ofFn]
    refine (indep_ofFn.1 ((List.ofFn_get C).symm ▸ indepC)).map
      (disjoint_def.2 fun v hv => injective v (span_le.2 ?_ hv))
    rintro _ ⟨i, rfl⟩
    exact (mem.1 (subset_span (List.get_mem ..))).2
  have image : listSpan ℤ (C.map proj) = (listSpan ℤ C).map (proj.restrictScalars ℤ) := by
    rw [map_span]
    exact congrArg (span ℤ) (Set.ext fun _ => List.mem_map)
  have lattice : latL (C.map proj) = kernelLattice A := by
    refine le_antisymm (latL_le.2 fun x hx => ?_) fun y hy => ?_
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact exists_mem_kernel.1 ⟨v, mem.1 (subset_span hv), rfl⟩
    · obtain ⟨z, -, coords⟩ := mem_qperp.1 hy
      obtain rfl : y = toSpace (ratV z) := PiLp.ext fun j => by simpa using coords j
      obtain ⟨v, hv, e⟩ := exists_mem_kernel.2 hy
      exact mem_spanZ.1 (image ▸ ⟨v, mem.2 hv, e⟩)
  have length : (C.map proj).length = m := projected.rk_latL.symm.trans (lattice ▸ rk_qperp A)
  have rank : r = m := by rwa [hr, ← meet, indepC.rk_latL, ← C.length_map proj]
  have columns : cols (perpOf A) = C.map proj := by
    rw [hC, rank] at length ⊢
    exact Rand.cols_ofCols length
  exact ⟨indep_cols.1 (columns ▸ projected), (lat_eq_latL _).trans (columns ▸ lattice)⟩

end

theorem poly_perpOf {Γ : Ctx} {n m q : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) (ZMod (q i))}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hA : Poly Γ A) : Poly Γ fun i => perpOf (A i) := by
  have gens : Poly Γ fun i => kernelGens (A i) := by poly [kernelGens]
  have basis := poly_adapted (hm.un_add hn) (poly_cols (hm.un_add hn) (Rand.poly_one (hm.un_add hn))) gens
  poly [perpOf, toFn, poly_zero hm]

/-! ## A short vector from a solver -/

section
variable {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)] [∀ m, Dec (V m)]

/-- With a solver for `A m γ`, the algorithm `r m B` finds a nonzero vector of norm at most `γ λ_j`, `j = j m`, by at
most `m` queries, of which one has to be answered by a solution; and `λ_j(Λ^⊥(𝐀)) < c √m` with probability at least
`3/4`, where `c` is `2` or `3`. -/
structure Shortens (A : ∀ m, ℝ → Search (I m) fun _ => V m) (j : ℕ → ℕ) (c : ℝ)
    (r : ∀ m, RatMatrix m m → Alg (askSig (I m) fun _ => V m) (Option (QVec m))) : Prop where
  det : ∀ m γ B, 1 ≤ γ → 1 ≤ m → Common.HasIndependentColumns B → Det (r m B) (A m γ) 1 fun o =>
    ∃ v ∈ o, toSpace v ∈ Common.latticeOf B ∧ v ≠ 0 ∧
      ‖toSpace v‖ ≤ γ * successiveMinimum (Common.latticeOf B) (j m)
  calls : ∀ m B, 1 ≤ m → Queries (r m B) ⊤ m
  fits : ∀ m γ g, γ ≤ 2 ^ g → (A m γ).Fits (solBd g)
  le_three : c ≤ 3
  pr : ∀ n m q γ δ [NeZero q], ClassNumbers n m q γ δ →
    3 / 4 ≤ (uniformLaw (SisInst n m q)).prob {A | successiveMinimum (kernelLattice A) (j m) < c * √m}
  brisk : ∀ (Γ : Ctx) (m : Γ.ι → ℕ) (B : ∀ i, RatMatrix (m i) (m i))
    (ans : ∀ i, AllowedAnswers (askSig (I (m i)) fun _ => V (m i))), Short Γ (fun _ _ => True) ans → PolyU Γ m →
      Poly Γ B → (∀ i, Common.HasIndependentColumns (B i)) → Brisk Γ ans fun i => r (m i) (B i)
  dec : ∀ (Γ : Ctx) (m : Γ.ι → ℕ), PolyU Γ m → PolyDec Γ fun i => V (m i)

variable {r : ∀ m, RatMatrix m m → Alg (askSig (I m) fun _ => V m) (Option (QVec m))} {n m q : ℕ}
  {A : ∀ m, ℝ → Search (I m) fun _ => V m} {j : ℕ → ℕ} {c : ℝ} (h : Shortens A j c r)
include h

theorem Shortens.brisk_perpText {Γ : Ctx} {n m q : Γ.ι → ℕ} [∀ i, NeZero (q i)] {γ : Γ.ι → ℚ}
    {x : ∀ i, SisInst (n i) (m i) (q i)} (hm : PolyU Γ m) (hq : Poly Γ q) (hγ : Poly Γ γ) (hx : Poly Γ x) :
    Brisk Γ (fun i => askAns (solverBd (γ i))) fun i => perpText r (x i) := by
  refine .inr (.step_let (poly_perpOf hx.enum_of_matrix.un hm hq hx)
    (.bind (h.brisk _ _ _ _ (.of_bd ?_) hm.weaken .var fun p => p.2.2 ▸ (perpOf_spec _).1)
      (.step _ (.option_map .var (Poly.var.fun_map (φ := fun _ (a : ℚ) => a.num) Poly.var.rat_num)))))
  exact (polyU_solBd hγ.weaken.weaken.rat_natCeil.un_size .var).bd

theorem Shortens.readable {Γ : Ctx} {m : Γ.ι → ℕ} {γ : Γ.ι → ℚ} (hm : PolyU Γ m) (hγ : Poly Γ γ) :
    Readable Γ (I := fun i => I (m i)) (fun i _ => V (m i)) (fun i => solverBd (γ i)) fun _ _ => True :=
  ⟨by poly [solverBd], h.dec _ _ hm.weaken⟩

theorem Shortens.queries (hm : 1 ≤ m) (x : SisInst n m q) (ans : AllowedAnswers (Ask (I m) fun _ => V m)) :
    (perpText r x).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ m :=
  (h.calls m _ hm).inr_le ans

variable [NeZero q] {γ δ : ℚ} {𝒪 : RandomFunction (I m) fun _ => V m}

theorem Shortens.prob_perpText (hn : ClassNumbers n m q γ δ) (h𝒪 : 𝒪.Solves (A m γ) (2 / 3)) {x : SisInst n m q}
    (hx : successiveMinimum (kernelLattice x) (j m) < c * √m) :
    ((perpText r x).prob (askLaws (solverBd γ) 𝒪.spec) fun o =>
      ¬∃ z ∈ o, (SIS n m q √⌊9 * γ ^ 2 * m⌋₊).IsSolution x z) ≤ .ofReal (1 - 2 / 3) := by
  have hγ : (1 : ℝ) ≤ γ := mod_cast hn.one_le
  have det := h.det m γ _ hγ hn.one_le_m (perpOf_spec x).1
  have fits : (A m γ).Fits (solBd ⌈γ⌉₊.size) := h.fits m γ _ (mod_cast Nat.le_two_pow_size_ceil γ)
  have solves (o : Option (QVec m)) (ho : ∃ v ∈ o, toSpace v ∈ Common.latticeOf (perpOf x) ∧ v ≠ 0 ∧
      ‖toSpace v‖ ≤ γ * successiveMinimum (Common.latticeOf (perpOf x)) (j m)) :
      ∃ z ∈ o.map fun v j => (v j).num, (SIS n m q √⌊9 * γ ^ 2 * m⌋₊).IsSolution x z := by
    obtain ⟨v, rfl, mem, ne, le⟩ := ho
    rw [(perpOf_spec x).2] at mem le
    obtain ⟨z, -, coords⟩ := mem_qperp.1 mem
    obtain rfl : v = fun j => (z j : ℚ) := funext fun j => by exact_mod_cast (show (v j : ℝ) = z j from coords j)
    refine ⟨_, rfl, ?_⟩
    simp only [Rat.num_intCast]
    have norm_lt : ‖toSpace fun j => (z j : ℚ)‖ < c * γ * √m :=
      calc _ ≤ γ * successiveMinimum (kernelLattice x) (j m) := le
        _ < γ * (c * √m) := by gcongr
        _ = _ := by ring
    exact sol_of_norm_lt mem (fun e => ne (by simp [e, Pi.zero_def])) (norm_lt.trans_le (by grw [h.le_three]))
  refine (det.map solves _ _ query (.ofReal (1 - 2 / 3)) fun y inst => ?_).trans_eq (by simp)
  exact (prob_mono_laws (askLaws_mono h𝒪.spec_subset)).trans (prob_query_le inst fun z => fits y z inst)

/-- P02 Corollary 9.1 (c), the success probability `3/4 · 2/3`. -/
theorem Shortens.success (hn : ClassNumbers n m q γ δ) (h𝒪 : 𝒪.Solves (A m γ) (2 / 3)) {𝒪' : SisOrc n m q}
    (d : ∀ x, (perpText r x).Dist (askLaws (solverBd γ) 𝒪.spec) (𝒪' x)) :
    1 / 2 ≤ 𝒪'.success (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _) := by
  calc (1 / 2 : ℝ) = 2 / 3 * (3 / 4) := by norm_num
    _ ≤ 2 / 3 * (uniformLaw (SisInst n m q)).prob {x | successiveMinimum (kernelLattice x) (j m) < c * √m} := by
      grw [h.pr n m q γ δ hn]
    _ ≤ _ := by
      rw [RandomFunction.success_eq_ex]
      exact PMF.mul_pr_le_ex (fun _ _ => PMF.pr_nonneg ..)
        fun x _ hx => (d x).below.le_pr (by norm_num) (h.prob_perpText hn h𝒪 hx)

end

/-- For `SVP`, `SMP`, `SAP` and `CVP` the event is sure, as `λ₁(Λ^⊥(𝐀)) < 2 √m`. -/
private theorem le_pr_lam_one (n m q γ δ) [NeZero q] (h : ClassNumbers n m q γ δ) :
    3 / 4 ≤ (uniformLaw (SisInst n m q)).prob {A | successiveMinimum (kernelLattice A) 1 < 2 * √m} := by
  simp only [lam_one_qperp_lt h, Set.ofPred_true, PMF.pr_univ]
  norm_num

private theorem calls_ask {I : Type} {O : I → Type} {m : ℕ} (x : I) (h : 1 ≤ m) :
    Queries (ask (S := askSig I O) x) ⊤ m := (Spends.call trivial).mono h fun _ _ => trivial

/-- For `Λ^⊥(𝐀)`, a solution of `SVP_γ` is a nonzero vector of norm less than `2 γ √m`. -/
theorem shortens_svp : Shortens (fun m => SVP m) (fun _ => 1) 2 fun _ => askOne where
  det _ _ _ _ _ hB := Det.ask hB
  calls _ := calls_ask
  fits _ _ _ := fits_SVP
  le_three := by norm_num
  pr := le_pr_lam_one
  brisk _ _ _ _ h _ hB _ := h.ask hB fun _ => trivial
  dec _ _ h := polyDec_vec (.fin h)

/-- So is a solution of `SAP_γ` for the subspace `{0}`. -/
theorem shortens_sap : Shortens (fun m => SAP m) (fun _ => 1) 2 fun _ B => askOne (B, []) where
  det m γ B _ hm hB := by
    obtain ⟨y, mem, ne, shortest⟩ := hB.exists_shortest hm
    have outside : toSpace y ∉ (⊥ : Submodule ℝ _) := toSpace_eq_zero.not.2 ne
    refine (Det.ask (B := SAP m γ) (q := (B, [])) ⟨hB, fun le => outside (by simpa using le mem)⟩).imp ?_
    rintro _ ⟨v, hv, ⟨v_mem, v_outside⟩, short⟩
    refine ⟨v, hv, v_mem, fun e => v_outside ?_, shortest ▸ short _ ⟨mem, by simpa using outside⟩⟩
    simp [e, show toSpace (0 : QVec m) = 0 from map_zero toSpace]
  calls _ _ := calls_ask _
  fits _ _ _ := fits_SAP
  le_three := by norm_num
  pr := le_pr_lam_one
  brisk _ _ _ _ h _ hB _ := h.ask (hB.mk .nil) fun _ => trivial
  dec _ _ h := polyDec_vec (.fin h)

/-- `SVP_γ` reduces to `CVP_γ` by `m` queries in rank `m`, of which one decides [GMSS99, Theorem 6]. -/
theorem shortens_cvp : Shortens (fun m => CVP m) (fun _ => 1) 2 fun _ => GMSS99.svp where
  det _ _ _ hγ hm hB := GMSS99.det_svp hγ hm hB
  calls _ B _ := (GMSS99.queries_svp B).weaken fun _ _ => trivial
  fits _ _ _ := fits_CVP
  le_three := by norm_num
  pr := le_pr_lam_one
  brisk _ _ _ _ h hm hB b := GMSS99.brisk_svp (h.mono fun _ _ _ => trivial) hm hB b
  dec _ _ h := polyDec_vec (.fin h)

private theorem det_askFirst {m : ℕ} {B : RatMatrix m m} {A : Search (RatMatrix m m) fun _ => Fin m → QVec m} {c : ℝ}
    (hm : 1 ≤ m) (i : A.IsInstance B)
    (h : ∀ v, A.IsSolution B v → Common.AreIndependentLatticeVectors B v ∧ ‖toSpace (v ⟨0, hm⟩)‖ ≤ c) :
    Det (askFirst B) A 1 fun o => ∃ v ∈ o, toSpace v ∈ Common.latticeOf B ∧ v ≠ 0 ∧
      ‖toSpace v‖ ≤ c := by
  refine (Det.ask i).last ?_
  rintro _ ⟨v, rfl, sol⟩
  obtain ⟨⟨mem, indep⟩, short⟩ := h v sol
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨v 0, by simp, mem _, indep.ne_zero _, short⟩

private theorem brisk_askFirst (Γ : Ctx) (m : Γ.ι → ℕ) (B : ∀ i, RatMatrix (m i) (m i))
    (ans : ∀ i, AllowedAnswers (askSig (RatMatrix (m i) (m i)) fun _ => Fin (m i) → QVec (m i)))
    (h : Short Γ (fun _ _ => True) ans) (hB : Poly Γ B) : Brisk Γ ans fun i => askFirst (B i) :=
  (h.ask hB fun _ => trivial).bind
    (.step _ (.option_bind .var (.list_head? (Poly.var.values.congr fun _ => List.ofFn_eq_map.symm))))

/-- Every vector of a solution of `SIVP_γ` has norm at most `γ λ_m`; the first one is taken. -/
theorem shortens_sivp : Shortens (fun m => SIVP m) id 3 fun _ => askFirst where
  det _ _ _ _ hm hB := det_askFirst hm hB fun _ s => ⟨s.1, s.2 _⟩
  calls _ B h := (calls_ask B h).finish fun _ _ => .step trivial
  fits _ _ _ := fits_SIVP
  le_three := le_rfl
  pr _ _ _ _ _ _ := le_pr_lam_qperp
  brisk Γ m B ans h _ hB _ := brisk_askFirst Γ m B ans h hB
  dec _ _ h := polyDec_vecs (.fin h) (.fin h)

/-- For `Λ^⊥(𝐀)`, a solution of `SMP_γ` contains a nonzero vector of norm less than `2 γ √m`. -/
theorem shortens_smp : Shortens (fun m => SMP m) (fun _ => 1) 2 fun _ => askFirst where
  det _ _ _ _ hm hB := det_askFirst hm hB fun _ s => ⟨s.1, s.2 _⟩
  calls _ B h := (calls_ask B h).finish fun _ _ => .step trivial
  fits _ _ _ := fits_SMP
  le_three := by norm_num
  pr := le_pr_lam_one
  brisk Γ m B ans h _ hB _ := brisk_askFirst Γ m B ans h hB
  dec _ _ h := polyDec_vecs (.fin h) (.fin h)

/-! ## Collisions -/

section
variable {n m q : ℕ}

/-- PAPER. P02 [GGH96] and Corollary 11.2, proof: `x - x'` is a solution with entries in `{-1, 0, 1}`, for `β = √m`. -/
theorem sol_collDiff {A : SisInst n m q} {x} (h : (Collision n m q).IsSolution A x) :
    (SISIn n m q (smallSet m m 1)).IsSolution A (collDiff x) := by
  have le (j) : |collDiff x j| ≤ 1 := by
    unfold collDiff
    cases x.1 j <;> cases x.2 j <;> simp
  refine ⟨⟨sqrt_le_sqrt ?_, by simpa using le⟩, fun e => h.1 (funext fun j => ?_), ?_⟩
  · exact_mod_cast (Finset.sum_le_card_nsmul _ _ 1 fun j _ => (sq_le_one_iff_abs_le_one _).2 (le j)).trans_eq (by simp)
  · have diff : collDiff x j = 0 := congrFun e j
    unfold collDiff at diff
    cases hx : x.1 j <;> cases hx' : x.2 j <;> simp_all
  · rw [← sub_eq_zero.2 h.2, ← mulVec_sub]
    simp [collDiff, Pi.sub_def]

theorem fits_collision : (Collision n m q).Fits fun _ => collBd m := fun _ x _ _ => by
  have bits (v : Fin m → Bool) : leafCount v ≤ 3 * (m * m) + 1 + m * 2 :=
    leafCount_vector_le fun _ => leafCount_bool_le _
  exact (Nat.add_le_add (bits x.1) (bits x.2)).trans_eq (two_mul _).symm

theorem dist_collText (𝒪 : RandomFunction (SisInst n m q) fun _ => (Fin m → Bool) × (Fin m → Bool)) (A) :
    (collText A).Dist (askLaws (fun _ => collBd m) 𝒪.spec) ((𝒪.clip (fun _ => collBd m) A).map (Option.map collDiff)) :=
  (dist_query A).bind fun _ _ => .step _

theorem success_collText [NeZero q] (𝒪 : RandomFunction (SisInst n m q) fun _ => (Fin m → Bool) × (Fin m → Bool)) :
    𝒪.success (Collision n m q) (uniformLaw _) ≤
      RandomFunction.success (fun A => (𝒪.clip (fun _ => collBd m) A).map (Option.map collDiff))
      (SISIn n m q (smallSet m m 1)) (uniformLaw _) := by
  rw [← fits_collision.success_clip 𝒪 fun _ _ => trivial]
  simpa only [PMF.map_id, id] using RandomFunction.success_map_le (𝒪.clip fun _ => collBd m) (A := Collision n m q)
    (uniformLaw _) id
    (fun _ => collDiff) fun _ _ => sol_collDiff

end

theorem readable_coll {Γ : Ctx} {n m q : Γ.ι → ℕ} (hm : PolyU Γ m) :
    Readable Γ (I := fun i => SisInst (n i) (m i) (q i))
    (fun i _ => (Fin (m i) → Bool) × (Fin (m i) → Bool)) (fun i _ => collBd (m i)) fun _ _ => True :=
  ⟨by poly [collBd], .prod (.pi (.fin hm.weaken) .bool) (.pi (.fin hm.weaken) .bool)⟩

theorem brisk_collText {Γ : Ctx} {n m q : Γ.ι → ℕ} {A : ∀ i, SisInst (n i) (m i) (q i)} (hm : PolyU Γ m)
    (hA : Poly Γ A) : Brisk Γ (fun i => askAns fun _ => collBd (m i)) fun i => collText (A i) := by
  poly [collText, collDiff, collBd]

/-! ## The factors -/

/-- A value that suffices for the constant of Corollary 9.1. -/
@[expose] def cClass : ℕ := 6 * cA

variable {n m q : ℕ} {γ δ : ℚ} (h : ClassNumbers n m q γ δ)
include h

/-- `β ≤ 3 γ √m` -/
theorem sqrt_bsq_le : √⌊9 * γ ^ 2 * m⌋₊ ≤ 3 * γ * √m := by logs

theorem one_le_bsq : 1 ≤ ⌊9 * γ ^ 2 * m⌋₊ := Nat.le_floor (by logs)

private theorem factor_le {x y : ℝ} (le : x ≤ 4 * y) :
    cA * √⌊9 * γ ^ 2 * m⌋₊ * √(n * x) ≤ cClass * γ * √(m * n * y) := by
  grw [sqrt_bsq_le h, le, mul_left_comm (n : ℝ), sqrt_mul (by norm_num), show √4 = 2 by norm_num [sqrt_eq_iff_eq_sq],
    mul_assoc (m : ℝ), sqrt_mul m.cast_nonneg, cClass]
  exact le_of_eq (by push_cast; ring)

theorem sisNumbers_of_class (le : cClass * γ * √(m * n * logb 2 n) ≤ q) : SisNumbers n m q ⌊9 * γ ^ 2 * m⌋₊ δ :=
  ⟨h.two_le_n, h.one_le_m, one_le_bsq h, h.pos, h.le_one, (factor_le h (by linarith [logb_natCast_nonneg n])).trans le⟩

/-- The factors of Theorem A for `β ≤ 3 γ √m` are at most the factor of Corollary 9.1. -/
theorem factors_le :
    cA * √⌊9 * γ ^ 2 * m⌋₊ * √(n * logb 2 (n * m / δ)) ≤ cClass * γ * √(m * n * logb 2 (n * m * γ / δ)) ∧
    cA * √⌊9 * γ ^ 2 * m⌋₊ * √(n * logb 2 (n * m * √⌊9 * γ ^ 2 * m⌋₊ / δ)) ≤
      cClass * γ * √(m * n * logb 2 (n * m * γ / δ)) := by
  constructor <;> refine factor_le h ?_ <;>
    logs [sqrt_bsq_le h, one_le_bsq h, h.le_one, 2 * m ≤ n * m * γ / (δ : ℝ)]

theorem sqrt_bsq_le_sq : ⌊9 * γ ^ 2 * m⌋₊.sqrt ≤ 3 * ((m + ⌈γ⌉₊) * (m + ⌈γ⌉₊)) := by
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  grw [nat_sqrt_le_real_sqrt, sqrt_bsq_le h, sqrt_natCast_le, Rat.cast_le_natCeil γ, mul_assoc]
  gcongr <;> simp

end QL.P02
