/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Mic08
public import QL.Algo.Problems.Det
public import QL.Algo.Lattice.Basis.Poly
import QL.Data.Sizes.Rules
import QL.Lattice.Euclid.Short.Minima

/-! # [GMSS99, Theorem 6]: SVP reduces to CVP; rank `n` in dimension `d`

The queries are the pairs `(B^(j), b_j)`, where `B^(j)` is the basis `B` with the `j`-th vector doubled. -/

public section

open scoped ENNReal

namespace QL.Common.GMSS99

open Matrix Euclid

variable {d n : ℕ} {γ : ℝ} {B : RatMatrix d n}

/-! ## A basis with one vector multiplied -/

section
variable {i : Fin n} {c : ℚ} {v : RatVector d}

theorem scaleCol_mulVec (B : RatMatrix d n) (i : Fin n) (c : ℚ) (x : RatVector n) :
    scaleCol B i c *ᵥ x = B *ᵥ Function.update x i (c * x i) := by
  ext r
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain rfl | ne := eq_or_ne j i
  · simp [scaleCol, mul_assoc, mul_left_comm]
  · simp [scaleCol, ne]

theorem isBasis_scaleCol (hB : HasIndependentColumns B) (hc : c ≠ 0) : HasIndependentColumns (scaleCol B i c) := by
  refine isBasis_iff_injective.2 fun x y same => funext fun j => ?_
  rw [scaleCol_mulVec, scaleCol_mulVec] at same
  have coord_eq := congrFun (isBasis_iff_injective.1 hB same) j
  obtain rfl | ne := eq_or_ne j i
  · simpa [hc] using coord_eq
  · simpa [ne] using coord_eq

theorem scaleCol_mulVec_ratV (B : RatMatrix d n) (i : Fin n) (k : ℤ) (z : Fin n → ℤ) :
    scaleCol B i k *ᵥ ratV z = B *ᵥ ratV (Function.update z i (k * z i)) := by
  rw [scaleCol_mulVec]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

/-- The vectors of `L(B)` whose `i`-th coordinate is a multiple of `k`. -/
theorem mem_qlat_scaleCol {k : ℤ} : v ∈ qlat (scaleCol B i k) ↔ ∃ z, k ∣ z i ∧ B *ᵥ ratV z = v := by
  rw [mem_qlat]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, by simp, (scaleCol_mulVec_ratV ..).symm⟩
  · rintro ⟨z, ⟨a, ha⟩, rfl⟩
    exact ⟨Function.update z i a, by simp [scaleCol_mulVec_ratV, ← ha]⟩

theorem latP_scaleCol_le (B : RatMatrix d n) (i : Fin n) (k : ℤ) :
    latticeOf (scaleCol B i k) ≤ latticeOf B := by
  refine latP_le_iff_qlat.2 fun v hv => ?_
  obtain ⟨z, -, rfl⟩ := mem_qlat_scaleCol.1 hv
  exact mulVec_mem_qlat B z

theorem mulVec_ratV_single (B : RatMatrix d n) (i : Fin n) (a : ℤ) : B *ᵥ ratV (Pi.single i a) = (a : ℚ) • B.col i := by
  ext r
  simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

theorem mulVec_add_col (B : RatMatrix d n) (z : Fin n → ℤ) (i : Fin n) (a : ℤ) :
    B *ᵥ ratV z + (a : ℚ) • B.col i = B *ᵥ ratV (z + Pi.single i a) := by
  rw [map_add, mulVec_add, mulVec_ratV_single]

/-- [GMSS99, Proposition 4]: if the `i`-th coordinate of `v` is odd, then `v + b_i` lies in `L(B^(i))`. -/
theorem add_col_mem_of_odd {z : Fin n → ℤ} (odd : ¬2 ∣ z i) : B *ᵥ ratV z + B.col i ∈ qlat (scaleCol B i 2) := by
  refine (mem_qlat_scaleCol (k := 2)).2 ⟨z + Pi.single i 1, ?_, by simpa using (mulVec_add_col B z i 1).symm⟩
  rw [Pi.add_apply, Pi.single_eq_same]
  omega

/-- [GMSS99, Proposition 5]: for `v` in `L(B^(i))`, the vector `v - b_i` is a nonzero vector of `L(B)`. -/
theorem sub_ne_zero_of_mem (hB : HasIndependentColumns B) (h : v ∈ qlat (scaleCol B i 2)) :
    v - B.col i ∈ qlat B ∧ v - B.col i ≠ 0 := by
  obtain ⟨z, even, rfl⟩ := (mem_qlat_scaleCol (k := 2)).1 h
  have sub_eq : B *ᵥ ratV z - B.col i = B *ᵥ ratV (z + Pi.single i (-1)) := by
    simpa [sub_eq_add_neg] using mulVec_add_col B z i (-1)
  rw [sub_eq, Ne, hB.mulVec_ratV_eq_zero]
  refine ⟨mulVec_mem_qlat _ _, fun zero => ?_⟩
  have coord : z i + -1 = 0 := by simpa using congrFun zero i
  omega


/-- The optimum of each CVP instance is at least `λ₁`. -/
theorem lam_le_distTo (hB : HasIndependentColumns B) (i : Fin n) :
    successiveMinimum (latticeOf B) 1 ≤
      Metric.infDist (toSpace (B.col i)) (latticeOf (scaleCol B i 2)) := by
  refine le_distanceTo_iff.2 fun y hy => ?_
  obtain ⟨v, rfl⟩ := exists_pt_of_mem hy
  obtain ⟨mem, ne⟩ := sub_ne_zero_of_mem hB (mem_latP_iff_qlat.1 hy)
  rw [← map_sub toSpace]
  exact lam_one_le (mem_latP_iff_qlat.2 mem) (toSpace_eq_zero.not.2 ne)

/-- [GMSS99, Propositions 3 and 4]: the optimum of one CVP instance is at most `λ₁`. -/
theorem exists_distTo_le_lam (p : ℝ≥0∞) [Fact (1 ≤ p)] (hB : HasIndependentColumns B) (hn : 1 ≤ n) :
    ∃ i, Metric.infDist (toLpSpace p (B.col i)) (latticeWithNorm p (scaleCol B i 2)) ≤
      successiveMinimum (latticeWithNorm p B) 1 := by
  have injective := castPoint_injective (ι := Fin d) (p := p) (f := Rat.castHom ℝ) Rat.cast_injective
  have col : toLpSpace p (B.col ⟨0, hn⟩) ∈ latticeWithNorm p B := Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨_, mem, ne, shortest⟩ := exists_shortest (isLat_latticeWithNorm p B)
    ((Submodule.ne_bot_iff _).2 ⟨_, col, (map_ne_zero_iff _ injective).2 (LinearIndependent.ne_zero _ hB)⟩)
  obtain ⟨_, point, rfl⟩ := exists_of_mem_latticeWithNorm mem
  obtain ⟨z, rfl⟩ := mem_qlat.1 point
  obtain ⟨i, odd⟩ := exists_not_dvd_of_shortest le_rfl one_lt_two ((map_ne_zero_iff _ injective).1 ne) shortest
  have even := (mem_latticeWithNorm (p := p)).2 (add_col_mem_of_odd (B := B) odd)
  refine ⟨i, (distanceTo_le even (toLpSpace p (B.col i))).trans_eq ?_⟩
  rw [map_add, add_sub_cancel_right, shortest]

end

/-! ## The reduction -/

theorem inside_scaleCol (hB : HasIndependentColumns B) (i : Fin n) {k : ℤ} (hk : k ≠ 0) (a : ℤ) :
    Inside B (scaleCol B i k, (a : ℚ) • B.col i) := by
  refine ⟨isBasis_scaleCol hB (mod_cast hk), latP_scaleCol_le B i k, ?_⟩
  rw [← mulVec_ratV_single]
  exact mulVec_mem_latP B _

private theorem inside_doubled (hB : HasIndependentColumns B) (j : Fin n) : Inside B (scaleCol B j 2, B.col j) := by
  simpa using inside_scaleCol hB j two_ne_zero 1

private theorem keep_eq_some {C : RatMatrix d n} {v w u : RatVector d} : keep C v w = some u ↔ v ∈ qlat C ∧ w = u := by
  simp [keep]

/-- Some query `(B^(j), b_j)`, fixed by `B`, decides: if it is among the `solved` ones, which the oracle answers
correctly, the output solves SVP. -/
private theorem exists_det_svp (hγ : 1 ≤ γ) (hn : 1 ≤ n) (hB : HasIndependentColumns B) :
    ∃ j, ∀ solved : RatMatrix d n × RatVector d → Prop, solved (scaleCol B j 2, B.col j) →
      Det (svp B) ⟨solved, (CVPIn n γ d).IsSolution⟩ 1 fun o => ∃ v ∈ o, (SVPIn n γ d).IsSolution B v := by
  obtain ⟨j,
    hj : Metric.infDist (toSpace (B.col j)) (latticeOf (scaleCol B j 2)) ≤ successiveMinimum (latticeOf B) 1⟩ :=
    exists_distTo_le_lam 2 hB hn
  have asked : (scaleCol B j 2, B.col j) ∈ (List.finRange n).map fun j => (scaleCol B j 2, B.col j) :=
    List.mem_map_of_mem (List.mem_finRange j)
  refine ⟨j, fun solved matters => .step ((Det.cands_one asked matters).bind (m' := 0)
    fun s _ ⟨kept, v, ⟨mem, near⟩, kept_v⟩ => .of_sure (.step_bind (.step ?_)))⟩
  obtain ⟨w, hw, listed, le⟩ := exists_shortest_list (kept_v _ (keep_eq_some.2 ⟨mem_latP_iff_qlat.1 mem, rfl⟩))
  obtain ⟨_, query, v', keep_eq⟩ := kept w listed
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 query
  obtain ⟨mem', rfl⟩ := keep_eq_some.1 keep_eq
  obtain ⟨inside, ne⟩ := sub_ne_zero_of_mem hB mem'
  refine ⟨_, hw, mem_latP_iff_qlat.2 inside, ne, ?_⟩
  calc ‖toSpace (v' - B.col i)‖ ≤ ‖toSpace v - toSpace (B.col j)‖ := map_sub toSpace v _ ▸ le
    _ ≤ γ * Metric.infDist (toSpace (B.col j)) (latticeOf (scaleCol B j 2)) := near
    _ ≤ γ * successiveMinimum (latticeOf B) 1 := by gcongr

/-- [GMSS99, Theorem 6], search version, Euclidean norm. Only one of the `n` answers has to be a solution. -/
theorem det_svp (hγ : 1 ≤ γ) (hn : 1 ≤ n) (hB : HasIndependentColumns B) :
    Det (svp B) (CVPIn n γ d) 1 fun o => ∃ v ∈ o, (SVPIn n γ d).IsSolution B v :=
  have ⟨j, det⟩ := exists_det_svp hγ hn hB
  det (CVPIn n γ d).IsInstance (inside_doubled hB j).1

/-- P02, proof of Corollary 9.1, worst-case item: the instance determines the query that matters. -/
theorem det_svp_one (hγ : 1 ≤ γ) (hn : 1 ≤ n) (hB : HasIndependentColumns B) : ∃ j,
    Det (svp B) ⟨(· = (scaleCol B j 2, B.col j)), (CVPIn n γ d).IsSolution⟩ 1 fun o =>
      ∃ v ∈ o, (SVPIn n γ d).IsSolution B v :=
  (exists_det_svp hγ hn hB).imp fun j det => det (· = (scaleCol B j 2, B.col j)) rfl

/-- The reduction is non-adaptive: whatever the oracle answers, the queries are the pairs `(B^(j), b_j)`. -/
theorem queries_svp (B : RatMatrix d n) : Queries (svp B) (fun q => ∃ j, q = (scaleCol B j 2, B.col j)) n :=
  .step_bind (((costs_cands (List.forall_mem_map.2 fun j _ => ⟨j, rfl⟩)).le (by simp)).finish
    fun _ _ => .step_bind (.step trivial))

/-- The queries are bases of sublattices of the same rank, with targets in the lattice. -/
theorem asks_inside (hB : HasIndependentColumns B) : (svp B).Asks ⊤ (Inside B) :=
  (queries_svp B).asks.mono fun _ ⟨j, e⟩ => e ▸ inside_doubled hB j

theorem asks_isBasis (hB : HasIndependentColumns B) : (svp B).Asks ⊤ (HasIndependentColumns ·.1) :=
  (asks_inside hB).mono fun _ => And.left

/-! ## Time -/

variable {Γ : Ctx} {d n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)}

derive_poly scaleCol keep given enum (Fin n)

theorem brisk_svp {ans : ∀ i, AllowedAnswers (Cvp (d i) (n i))} (h : Short Γ (fun _ q => HasIndependentColumns q.1) ans)
    (hn : PolyU Γ n) (hB : Poly Γ B) (b : ∀ i, HasIndependentColumns (B i)) : Brisk Γ ans fun i => svp (B i) := by
  poly [Short.cands, svp]
  rintro ⟨i, _, out⟩
  obtain rfl := Alg.out_step.1 out
  exact List.forall_mem_map.2 fun j _ => (inside_doubled (b i) j).1

end QL.Common.GMSS99
