/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Enc.Derive
import QL.Algo.Lattice.Basis.Babai
public import QL.Cited.Mic08.Adapt
import QL.Cited.LM09.Embed
import QL.Data.ZModule.Vectors
import QL.Algo.Lattice.Data.Size
import QL.Algo.Lattice.Basis.Lists
import QL.Lattice.Euclid.Flag.Complete
import QL.Lattice.Euclid.Sub.Projection
import QL.Lattice.Reduce.Reduced

/-! # [DH11, Algorithm 1]: CVP with oracles for `SVP_γ` and `BDD_(1/(2γ))`; Lemmas 1, 2, 4 and Theorem 3 -/

public section

namespace QL.Common.DH11

open Matrix Mic08 Submodule Module
open Euclid hiding quotientLattice projAlong projAlong_along
open LM09 (primitive)
open P02 (latL)
open RatLat (rspan)

variable {d n k : ℕ} {γ ρ : ℝ} {B : RatMatrix d n} {C : RatMatrix d k} {u v t y z : RatVector d}

/-! ## Section 3: elementary vectors, adapted bases, projected lattices -/

/-- `v` is primitive («elementary» in [DH11]): it generates the lattice points on its line. -/
abbrev IsPrimVec (v : RatVector d) (C : RatMatrix d k) : Prop := IsPrim (latticeOf C) (toSpace v)

private theorem rspan_spanQ (X : List (RatVector d)) : rspan toSpace (listSpan ℚ X) = linearSpan (latL X) :=
  (P02.spanL_eq_rspan X).symm.trans (P02.sp_latL X).symm

private theorem finrank_line (hu : toSpace u ∈ latticeOf C) (ne : u ≠ 0) : finrank ℚ (qsub C ⊓ span ℚ {u} :) = 1 := by
  have line_le : span ℚ {u} ≤ qsub C :=
    (span_singleton_le_iff_mem ..).2 (mem_qsub_of_mem_qlat (mem_latP_iff_qlat.1 hu))
  rw [inf_eq_right.2 line_le, finrank_span_singleton ne]

/-- The elementary vector in the direction of `u` is primitive and not longer than `u`. -/
theorem primitive_spec (hC : HasIndependentColumns C) (hu : toSpace u ∈ latticeOf C) (ne : u ≠ 0) :
    IsPrimVec (primitive C u) C ∧ ‖toSpace (primitive C u)‖ ≤ ‖toSpace u‖ := by
  set z := icoords C u
  have coords : C *ᵥ ratV z = u := hC.mulVec_icoords hu
  have z_ne : z ≠ 0 := fun e => ne (by simp [← coords, e])
  have g_ne : (content z : ℤ) ≠ 0 := mod_cast content_ne_zero z_ne
  have multiple : u = (content z : ℤ) • (C *ᵥ ratV (primPart z)) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, ← mulVec_smul, ← ratV_zsmul, natCast_zsmul, content_smul_primPart, coords]
  have quotient : primitive C u = C *ᵥ ratV (primPart z) := by
    rw [primitive, inv_smul_eq_iff₀ (mod_cast g_ne), ← Int.cast_natCast, Int.cast_smul_eq_zsmul, ← multiple]
  have nonzero : toSpace (C *ᵥ ratV (primPart z)) ≠ 0 := toSpace_eq_zero.not.2 (right_ne_zero_of_smul (multiple ▸ ne))
  obtain ⟨_, prim, a, -, e⟩ := (isLat_latP C).exists_isPrim (mulVec_mem_latP C _) nonzero
  obtain ⟨y, rfl⟩ := mem_latP_iff.1 prim.mem
  have unit : a.natAbs ∣ 1 :=
    content_primPart z_ne ▸ dvd_content.2 fun j => by simp [LM09.eq_zsmul_of_pt_eq hC e]
  rw [IsPrimVec, quotient]
  refine ⟨?_, (norm_le_norm_zsmul g_ne _).trans_eq (by rw [← map_zsmul toSpace, ← multiple])⟩
  obtain rfl | rfl := Int.natAbs_eq_iff.1 (Nat.dvd_one.1 unit)
  · simpa [e] using prim
  · simpa [e] using prim.neg

theorem along_mem {X : Submodule ℤ (RatVector d)} (hv : v ∈ X) (hy : y ∈ X) : along v t y ∈ X := by
  rw [along, Int.cast_smul_eq_zsmul]
  exact add_mem hy (X.smul_mem _ hv)

theorem projAlong_along : projAlong (span ℚ {v}) *ᵥ along v t y = projAlong (span ℚ {v}) *ᵥ y :=
  projAlong_eq_projAlong.2 (by simpa [along] using smul_mem _ _ (mem_span_singleton_self v))

/-- Pythagoras for the parts of `y + a v - t` orthogonal and parallel to `v`. -/
private theorem norm_add_smul_sub_sq (ne : v ≠ 0) (a : ℚ) : ‖toSpace (y + a • v) - toSpace t‖ ^ 2 =
    ‖toSpace (projAlong (span ℚ {v}) *ᵥ (y - t))‖ ^ 2 + |((t - y) ⬝ᵥ v / v ⬝ᵥ v - a : ℚ)| ^ 2 *
      ‖toSpace v‖ ^ 2 := by
  have dot_ne : v ⬝ᵥ v ≠ 0 := mt IsFormallyReal.dotProduct_self_eq_zero.1 ne
  have orthogonal : (ℝ ∙ toSpace v)ᗮ.starProjection (toSpace (y + a • v - t)) =
      toSpace (projAlong (span ℚ {v}) *ᵥ (y - t)) := by
    rw [← linearSpan_span_singleton, ← rspan_line, ← pt_projAlong, toSpace_inj, projAlong_eq_projAlong]
    simpa [add_sub_right_comm] using smul_mem _ a (mem_span_singleton_self v)
  have parallel : (ℝ ∙ toSpace v).starProjection (toSpace (y + a • v - t)) =
      toSpace ((a - (t - y) ⬝ᵥ v / v ⬝ᵥ v) • v) := by
    rw [starProjection_singleton, inner_toSpace, norm_pt_two_sq, toSpace_smul, RCLike.ofReal_real_eq_id, id,
      ← Rat.cast_div]
    congr 2
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm _ v]
    field
  rw [← map_sub toSpace, norm_sq_eq_add_norm_sq_starProjection _ (ℝ ∙ toSpace v), orthogonal, parallel, add_comm,
    toSpace_smul,
    norm_smul, mul_pow, abs_sub_comm, Rat.cast_abs, Real.norm_eq_abs]

theorem norm_along_le (a : ℤ) : ‖toSpace (along v t y) - toSpace t‖ ≤ ‖toSpace (y + a • v) - toSpace t‖ := by
  obtain rfl | ne := eq_or_ne v 0
  · simp [along]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [along, ← Int.cast_smul_eq_zsmul ℚ, norm_add_smul_sub_sq ne, norm_add_smul_sub_sq ne]
  gcongr _ + ?_ ^ 2 * _
  exact_mod_cast round_le _ a

theorem norm_along_sq_le (ne : v ≠ 0) : ‖toSpace (along v t y) - toSpace t‖ ^ 2 ≤
    ‖toSpace (projAlong (span ℚ {v}) *ᵥ y) - toSpace (projAlong (span ℚ {v}) *ᵥ t)‖ ^ 2 +
      ‖toSpace v‖ ^ 2 / 4 := by
  rw [along, norm_add_smul_sub_sq ne, mulVec_sub, map_sub toSpace]
  gcongr
  calc _ ≤ ((1 / 2 : ℚ) : ℝ) ^ 2 * ‖toSpace v‖ ^ 2 := by
        gcongr ?_ ^ 2 * _
        exact_mod_cast abs_sub_round _
    _ = ‖toSpace v‖ ^ 2 / 4 := by push_cast; ring

section
variable [∀ r ν, (smithTask r ν).Method]

/-- The algorithm of Lemma 1: [Mic08, Lemma 1] for the line through `v`, without the first column. -/
@[expose] noncomputable def findbasis (v : RatVector d) (C : RatMatrix d (k + 1)) : RatMatrix d k :=
  (adapt C (span ℚ {v})).submatrix id Fin.succ

/-- Line 7: the vectors `b₂, …, b_n`. -/
@[expose] noncomputable def rest (v : RatVector d) (C : RatMatrix d (k + 1)) : RatMatrix d k :=
  findbasis v C * (lllRat (colGram (projAlong (span ℚ {v}) * findbasis v C)))ᵀ.map (↑)

/-- Lines 8 and 9: the basis `B'_(⊥v)`. -/
@[expose] noncomputable def perp (v : RatVector d) (C : RatMatrix d (k + 1)) : RatMatrix d k :=
  projAlong (span ℚ {v}) * rest v C

theorem perp_eq (v : RatVector d) (C : RatMatrix d (k + 1)) :
    perp v C = lllOf (projAlong (span ℚ {v}) * findbasis v C) :=
  (Matrix.mul_assoc ..).symm

variable {C : RatMatrix d (k + 1)} (hC : HasIndependentColumns C) (hv : IsPrimVec v C)
include hC hv

/-- [DH11, Lemma 1]; the time is that of [Mic08, Lemma 1], `brisk_adaptKer`. -/
theorem findbasis_spec : ℤ ∙ toSpace v ⊔ latticeOf (findbasis v C) = latticeOf C := by
  obtain ⟨-, same, le, head⟩ := adapt_spec (W := span ℚ {v}) hC
  have line : latticeOf (headOf (adapt C (span ℚ {v})) _ le) = ℤ ∙ toSpace v := by
    rw [lat_eq_inf head, rspan_line]
    exact hv.2.satOf_eq
  rw [← line, ← show latticeOf _ = latticeOf C from latP_eq_iff_qlat.2 same]
  refine le_antisymm
    (sup_le (latP_le_iff_qlat.2 (qlat_headOf_le _)) (latP_le_iff.2 fun _ => col_mem_latP (adapt C _) _))
    (latP_le_iff.2 ?_)
  rintro ⟨_ | j, hj⟩
  · exact mem_sup_left (col_mem_latP (headOf _ _ le) ⟨0, (finrank_line hv.mem (toSpace_eq_zero.not.1 hv.1)).ge⟩)
  · exact mem_sup_right (col_mem_latP (findbasis v C) ⟨j, by omega⟩)

private theorem lat_proj_findbasis :
    latticeOf (projAlong (span ℚ {v}) * findbasis v C) = Euclid.quotientLattice (ℤ ∙ toSpace v) (latticeOf C) := by
  rw [lat_projAlong_mul (rspan_line v), ← findbasis_spec hC hv, along_sup_left]

theorem isBasis_proj_findbasis : HasIndependentColumns (projAlong (span ℚ {v}) * findbasis v C) := by
  rw [isBasis_iff_rank, ← rk_latP, lat_proj_findbasis hC hv, hv.2.rk_along (isLat_latP C),
    hC.rk_latP, latticeRank_span_singleton hv.1, Nat.add_sub_cancel]

theorem isBasis_perp : HasIndependentColumns (perp v C) := perp_eq v C ▸ (isBasis_proj_findbasis hC hv).isBasis_lllOf

theorem lat_perp : latticeOf (perp v C) = Euclid.quotientLattice (ℤ ∙ toSpace v) (latticeOf C) := by
  rw [perp_eq, (isBasis_proj_findbasis hC hv).latP_lllOf, ← lat_proj_findbasis hC hv]

theorem lat_rest_le : latticeOf (rest v C) ≤ latticeOf C :=
  (latP_mul_le ..).trans (le_sup_right.trans_eq (findbasis_spec hC hv))

/-- The columns of `B'_(⊥v)` are short, since this basis is LLL-reduced. -/
theorem norm_col_perp_le (j : Fin k) :
    ‖toSpace ((perp v C).col j)‖ ≤ 2 ^ k * successiveMinimum (latticeOf (perp v C)) (j + 1) := by
  have basis := isBasis_proj_findbasis hC hv
  have factor : (2 : ℝ) ^ ((k - 1 : ℝ) / 2) ≤ 2 ^ k := Real.rpow_le_pow one_le_two (by num)
  rw [perp_eq, basis.latP_lllOf]
  exact (basis.norm_lllOf_le j).trans (mul_le_mul_of_nonneg_right factor (lam_nonneg ..))

end

/-- [DH11, Lemma 2]: `λ_i(B_(⊥v)) ≤ λ_(i+1)(B)`. -/
theorem lam_proj_le (hC : HasIndependentColumns C) (v : RatVector d) {i} (hi : i + 1 ≤ k) :
    successiveMinimum (Euclid.quotientLattice (ℤ ∙ toSpace v) (latticeOf C)) i ≤
      successiveMinimum (latticeOf C) (i + 1 :) :=
  lam_along_le (isLat_latP C) (linearSpan_span_singleton (K := ℝ) (toSpace v) ▸ (finrank_span_le_card _).trans (by
    simp))
    (hi.trans hC.rk_latP.ge)

theorem lam_perp_le [∀ r ν, (smithTask r ν).Method]
    {C : RatMatrix d (k + 1)} (hC : HasIndependentColumns C) (hv : IsPrimVec v C) {i} (hi : i ≤ k) :
    successiveMinimum (latticeOf (perp v C)) i ≤ successiveMinimum (latticeOf C) (i + 1 :) :=
  lat_perp hC hv ▸ lam_proj_le hC v (Nat.succ_le_succ hi)

/-! ## The text -/

/-- The oracles solve `SVP_γ` and `BDD_(1/(2γ))`; without the promise the second one returns a lattice vector or
nothing. -/
@[expose] def solving (d : ℕ) (γ : ℝ) : AllowedAnswers (BothSig d)
  | (B, none), o => (SVPIn _ γ d).ans B.2 o
  | (B, some t), o => (∀ z ∈ o, z ∈ qlat B.2) ∧ (BDDIn _ (1 / (2 * γ)) d).ans (B.2, t) o

/-- The instance of line 11. -/
@[expose] noncomputable def below [∀ r ν, (smithTask r ν).Method]
    (v : RatVector d) (x : RatMatrix d (n + 1) × RatVector d) : RatMatrix d n × RatVector d :=
  (perp v x.1, projAlong (span ℚ {v}) *ᵥ x.2)

/-- The candidate `z₂` of lines 12 and 13. -/
private noncomputable def lifted [∀ r ν, (smithTask r ν).Method]
    (v : RatVector d) (x : RatMatrix d (n + 1) × RatVector d) (z : RatVector d) : RatVector d :=
  along v x.2 (rest v x.1 *ᵥ ratV (icoords (perp v x.1) z))

/-- The vector `v` of line 6. -/
structure Chosen (γ : ℝ) (C : RatMatrix d k) (v : RatVector d) : Prop where
  primitive : IsPrimVec v C
  norm_le : ‖toSpace v‖ ≤ γ * successiveMinimum (latticeOf C) 1

theorem chosen_elementary {B : Bases d} (hB : HasIndependentColumns B.2) {o} (h : solving d γ (B, none) o) :
    ∃ u ∈ o, Chosen γ B.2 (primitive B.2 u) := by
  obtain ⟨u, hu, mem, ne, short⟩ := h hB
  exact ⟨u, hu, (primitive_spec hB mem ne).1, (primitive_spec hB mem ne).2.trans short⟩

/-- A bound for the rounds of the LLL algorithm in line 7. -/
@[expose] noncomputable def rounds [∀ r ν, (smithTask r ν).Method] (v : RatVector d) (C : RatMatrix d (n + 1)) : ℕ :=
  lllRounds (colGram (projAlong (span ℚ {v}) * findbasis v C))

/-! ## Theorem 3: the output is within `γ² √n` -/

/-- `z` solves the instance `x` within `γ² √k`: Equation (1), squared. -/
private structure Near (γ : ℝ) (x : RatMatrix d k × RatVector d) (z : RatVector d) : Prop where
  mem : z ∈ qlat x.1
  le : ‖toSpace z - toSpace x.2‖ ^ 2 ≤ k * γ ^ 4 * Metric.infDist (toSpace x.2) (latticeOf x.1) ^ 2

private theorem near_iff {x : RatMatrix d k × RatVector d} : Near γ x z ↔ (CVPIn k (γ ^ 2 * √k) d).IsSolution x z := by
  have square : (γ ^ 2 * √k * Metric.infDist (toSpace x.2) (latticeOf x.1)) ^ 2 =
      k * γ ^ 4 * Metric.infDist (toSpace x.2) (latticeOf x.1) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt k.cast_nonneg]
    ring
  constructor
  · exact fun h => ⟨mem_latP_iff_qlat.2 h.mem,
      le_of_sq_le_sq (h.le.trans_eq square.symm) (mul_nonneg (by positivity) (distanceTo_nonneg ..))⟩
  · exact fun ⟨mem, le⟩ => ⟨mem_latP_iff_qlat.1 mem, (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq square⟩

section
variable {x : RatMatrix d (n + 1) × RatVector d} (hγ : 1 ≤ γ)
include hγ

private theorem Near.of_closest
    (mem : z ∈ qlat x.1) (le : ‖toSpace z - toSpace x.2‖ ≤ Metric.infDist (toSpace x.2) (latticeOf x.1)) :
    Near γ x z := by
  have factor : 1 ≤ (n + 1 : ℕ) * γ ^ 4 := one_le_mul_of_one_le_of_one_le (mod_cast n.succ_pos) (one_le_pow₀ hγ)
  exact ⟨mem, (pow_le_pow_left₀ (norm_nonneg _) le 2).trans (le_mul_of_one_le_left (sq_nonneg _) factor)⟩

/-- The base case of the induction. -/
private theorem near_along {x : RatMatrix d (0 + 1) × RatVector d} : Near γ x (along (x.1.col 0) x.2 0) := by
  refine .of_closest hγ (along_mem (col_mem_qlat _ 0) (zero_mem _)) (le_distanceTo_iff.2 fun y hy => ?_)
  obtain ⟨a, rfl⟩ := mem_latP_iff.1 hy
  refine (norm_along_le (a 0)).trans_eq ?_
  rw [← latticePoint_col, latticePoint, Fintype.linearCombination_apply, Fin.sum_univ_one, zero_add]

variable [∀ r ν, (smithTask r ν).Method] (hx : HasIndependentColumns x.1) (hv : Chosen γ x.1 v)
include hx hv

omit hγ in
private theorem lifted_mem : lifted v x z ∈ qlat x.1 :=
  along_mem (mem_latP_iff_qlat.1 hv.primitive.mem)
    (mem_latP_iff_qlat.1 (lat_rest_le hx hv.primitive (mulVec_mem_latP _ _)))

/-- The second case of the induction step: the target is far from the lattice. -/
private theorem near_lifted
    (far : 1 / (2 * γ) * successiveMinimum (latticeOf x.1) 1 ≤ Metric.infDist (toSpace x.2) (latticeOf x.1))
    (hz : Near γ (below v x) z) : Near γ x (lifted v x z) := by
  refine ⟨lifted_mem hx hv, ?_⟩
  set D := Metric.infDist (toSpace x.2) (latticeOf x.1)
  have lam_le : successiveMinimum (latticeOf x.1) 1 ≤ 2 * γ * D := by
    rwa [one_div, inv_mul_le_iff₀ (by positivity)] at far
  have v_le : ‖toSpace v‖ ≤ γ * (2 * γ * D) := hv.norm_le.trans (by gcongr)
  have proj_le : Metric.infDist (toSpace (projAlong (span ℚ {v}) *ᵥ x.2)) (latticeOf (perp v x.1)) ≤ D :=
    lat_perp hx hv.primitive ▸ pt_projAlong_eq (rspan_line v) _ ▸ distanceTo_along_le ..
  have proj_eq : projAlong (span ℚ {v}) *ᵥ (rest v x.1 *ᵥ ratV (icoords (perp v x.1) z)) = z := by
    rw [mulVec_mulVec, ← perp, (isBasis_perp hx hv.primitive).mulVec_icoords (mem_latP_iff_qlat.2 hz.mem)]
  calc ‖toSpace (lifted v x z) - toSpace x.2‖ ^ 2
      ≤ ‖toSpace z - toSpace (projAlong (span ℚ {v}) *ᵥ x.2)‖ ^ 2 + ‖toSpace v‖ ^ 2 / 4 :=
        (norm_along_sq_le (toSpace_eq_zero.not.1 hv.primitive.1)).trans_eq (by rw [proj_eq])
    _ ≤ n * γ ^ 4 * D ^ 2 + (γ * (2 * γ * D)) ^ 2 / 4 := by
      gcongr
      exact hz.le.trans (by gcongr; exact proj_le)
    _ = (n + 1 : ℕ) * γ ^ 4 * D ^ 2 := by
      push_cast
      ring

/-- In either case one of `z₁`, `z₂` satisfies Equation (1), and so does the closer one. -/
private theorem near_closest {z₁} (h₁ : solving d γ (⟨_, x.1⟩, some x.2) z₁) (hz : Near γ (below v x) z) :
    ∃ w ∈ closest x.2 (lifted v x z :: z₁.toList), Near γ x w := by
  have mem : ∀ w ∈ lifted v x z :: z₁.toList, w ∈ qlat x.1 :=
    List.forall_mem_cons.2 ⟨lifted_mem hx hv, fun w hw => h₁.1 w (Option.mem_toList.1 hw)⟩
  suffices ∃ y ∈ lifted v x z :: z₁.toList, Near γ x y by
    obtain ⟨y, hy, near⟩ := this
    obtain ⟨w, hw, candidate, closer⟩ := exists_closest_list x.2 hy
    exact ⟨w, hw, mem w candidate, (pow_le_pow_left₀ (norm_nonneg _) closer 2).trans near.le⟩
  obtain close | far :=
    lt_or_ge (Metric.infDist (toSpace x.2) (latticeOf x.1)) (1 / (2 * γ) * successiveMinimum (latticeOf x.1) 1)
  · obtain ⟨w, rfl, w_mem, closest⟩ := h₁.2 ⟨hx, close⟩
    exact ⟨w, by simp, .of_closest hγ (mem_latP_iff_qlat.1 w_mem) (closest.trans_eq (one_mul _))⟩
  · exact ⟨_, List.mem_cons_self, near_lifted hγ hx hv far hz⟩

omit hv in
/-- One level: two calls on the given basis, the LLL algorithm, and one call on the instance below a vector of
line 6. -/
theorem costs_level {p τ T R : ℕ} (hR : 1 ≤ n → ∀ v, Chosen γ x.1 v → rounds v x.1 * τ ≤ R) :
    (level x).Costs ((solving d γ).add (CVPIn n (γ ^ 2 * √n) d).ans)
      (Sum.elim (fun q => 1 ≤ n ∧ q.1 = ⟨_, x.1⟩ ∧ ∀ t ∈ q.2, t = x.2)
        fun q => 1 ≤ n ∧ ∃ v, Chosen γ x.1 v ∧ q = below v x)
      (Sum.elim (fun _ => p) fun _ => T) τ (if n = 0 then 0 else p + (p + (0 + (R + (T + 0)))))
      fun o => ∃ z ∈ o, (CVPIn (n + 1) (γ ^ 2 * √(n + 1 : ℕ)) d).IsSolution x z := by
  simp only [← near_iff]
  unfold level
  split
  · subst n
    exact .step ⟨_, rfl, near_along hγ⟩
  have pos : 1 ≤ n := Nat.one_le_iff_ne_zero.2 ‹_›
  refine .bind (.call ⟨pos, rfl, fun _ e => (Option.some.inj e).symm⟩) fun z₁ h₁ =>
    .bind (.call ⟨pos, rfl, nofun⟩) fun o h₂ => ?_
  obtain ⟨u, rfl, short⟩ := chosen_elementary (B := ⟨_, x.1⟩) hx h₂
  have reduction := (meets_lllText (ans := (solving d γ).add (CVPIn n (γ ^ 2 * √n) d).ans) (ok := ⊥)
    (isBasis_proj_findbasis hx short.primitive).posDef).rounds.scale (p' := Sum.elim (fun _ => p) fun _ => T)
    (x := τ) nofun (one_mul τ).ge
  unfold descend
  refine .step_bind (.step_bind (.bind_eq ⟨sure_adaptKer.abides, (map_zero _).ge⟩
    (.step_bind (.bind_eq ((reduction.weaken nofun).le (hR pos _ short))
      (.step_bind (.step_bind (.step_bind (.bind (.call ⟨pos, _, short, rfl⟩) fun o h₃ => ?_))))))))
  obtain ⟨z, rfl, sol⟩ := h₃ (isBasis_perp hx short.primitive)
  exact .step_bind (.step_bind (.step (near_closest hγ hx short h₁ (near_iff.2 sol))))

end

/-- [DH11, Theorem 3]. The queries are instances of the recursion, with or without the target; `J` holds of these
instances. There are `n - 1` levels with calls. -/
theorem costs_cvp [∀ r ν, (smithTask r ν).Method]
    (hγ : 1 ≤ γ) {p τ R : ℕ} {J : ∀ k, RatMatrix d k × RatVector d → Prop}
    (basis : ∀ k q, J k q → HasIndependentColumns q.1)
    (next : ∀ k q v, J (k + 1) q → 1 ≤ k → Chosen γ q.1 v → J k (below v q) ∧ rounds v q.1 * τ ≤ R) :
    ∀ {n} (x : RatMatrix d n × RatVector d), J n x → (cvp x).Costs (solving d γ)
      (fun q => ∃ k y, J (k + 1) y ∧ 1 ≤ k ∧ q.1 = ⟨_, y.1⟩ ∧ ∀ t ∈ q.2, t = y.2) (fun _ => p) τ
      ((n - 1) * (2 * p + τ + R)) fun o => 1 ≤ n → ∃ z ∈ o, (CVPIn n (γ ^ 2 * √n) d).IsSolution x z
  | 0, _, _ => .pure nofun
  | n + 1, x, hx => by
    refine .mono (.answer (t := level x) (g := cvp) (T := fun _ => (n - 1) * (2 * p + τ + R))
      ((costs_level hγ (basis _ _ hx) fun pos v chosen => (next _ _ _ hx pos chosen).2).weaken
        (Sum.rec (fun _ h => ⟨n, x, hx, h⟩) fun _ => id)) ?_) ?_ fun _ h _ => h
    · rintro _ ⟨pos, v, chosen, rfl⟩
      exact (costs_cvp hγ basis next _ (next _ _ _ hx pos chosen).1).imp fun _ h _ => h pos
    · obtain _ | n := n
      · simp
      · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
        exact le_of_eq (by ring)

/-- [DH11, Theorem 3], with the number of calls; the queries are bases of rank between `2` and `n`. -/
theorem calls_cvp [∀ r ν, (smithTask r ν).Method] (hγ : 1 ≤ γ) {x : RatMatrix d n × RatVector d}
    (hx : HasIndependentColumns x.1) :
    (cvp x).Costs (solving d γ) (fun q => HasIndependentColumns q.1.2 ∧ 2 ≤ q.1.1 ∧ q.1.1 ≤ n) 1 0 (2 * (n - 1))
      fun o => 1 ≤ n → ∃ z ∈ o, (CVPIn n (γ ^ 2 * √n) d).IsSolution x z := by
  refine ((costs_cvp (p := 1) (R := 0) (J := fun k y => HasIndependentColumns y.1 ∧ k ≤ n) hγ (fun _ _ => And.left)
    (fun _ _ _ h _ chosen => ⟨⟨isBasis_perp h.1 chosen.primitive, Nat.le_of_succ_le h.2⟩, by simp⟩) x
    ⟨hx, le_rfl⟩).le (mul_comm ..).le).weaken ?_
  rintro ⟨_, _⟩ ⟨k, y, ⟨basis, le⟩, pos, rfl, -⟩
  exact ⟨basis, Nat.succ_le_succ pos, le⟩

/-! ## Lemma 4: the vectors of line 6 are Gram-Schmidt vectors of short lattice vectors -/

variable {x : RatMatrix d n × RatVector d} {X V : List (RatVector d)}

/-- `‖v₁‖² + ⋯ + ‖v_i‖²` -/
@[expose] noncomputable def normSqSum (V : List (RatVector d)) : ℝ := (V.map fun v => ‖toSpace v‖ ^ 2).sum

theorem normSqSum_cons : normSqSum (v :: V) = ‖toSpace v‖ ^ 2 + normSqSum V := rfl

theorem normSqSum_nonneg (V : List (RatVector d)) : 0 ≤ normSqSum V := List.sum_nonneg (by simp +contextual)

theorem normSqSum_le (h : ∀ v ∈ V, ‖toSpace v‖ ≤ ρ) : normSqSum V ≤ V.length * ρ ^ 2 := by
  have each : ∀ a ∈ V.map fun v => ‖toSpace v‖ ^ 2, a ≤ ρ ^ 2 :=
    List.forall_mem_map.2 fun v hv => pow_le_pow_left₀ (norm_nonneg _) (h v hv) 2
  simpa [normSqSum] using List.sum_le_length_nsmul _ _ each

/-- `x_i, …, x₁` lie in `L(B)`, have the Gram-Schmidt vectors `v_i, …, v₁`, and `‖x_j‖² ≤ ‖v₁‖² + ⋯ + ‖v_j‖²`. -/
inductive Lifts (B : RatMatrix d n) : List (RatVector d) → List (RatVector d) → Prop
  | nil : Lifts B [] []
  | cons {X V : List (RatVector d)} {y v : RatVector d} : Lifts B X V → y ∈ qlat B → projAlong (listSpan ℚ X) *ᵥ y = v →
      ‖toSpace y‖ ^ 2 ≤ normSqSum (v :: V) → Lifts B (y :: X) (v :: V)

theorem Lifts.length_eq (h : Lifts B X V) : X.length = V.length := by
  induction h <;> simp [*]

theorem Lifts.mem (h : Lifts B X V) : ∀ y ∈ X, y ∈ qlat B := by
  induction h <;> simp_all

theorem Lifts.norm_sq_le (h : Lifts B X V) : ∀ y ∈ X, ‖toSpace y‖ ^ 2 ≤ normSqSum V := by
  induction h with
  | nil => simp
  | cons _ _ _ le ih =>
    exact List.forall_mem_cons.2 ⟨le, fun y hy => (ih y hy).trans (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The instance `(C, t)` is the projection of `x` along the lifts `X` of the vectors `V`. -/
structure Projects (x : RatMatrix d n × RatVector d) (X V : List (RatVector d)) (C : RatMatrix d k) (t : RatVector d) :
    Prop where
  lifts : Lifts x.1 X V
  saturated : IsSaturated (latL X) (latticeOf x.1)
  lat_eq : latticeOf C = latticeOf (projAlong (listSpan ℚ X) * x.1)
  target_eq : t = projAlong (listSpan ℚ X) *ᵥ x.2
  exists_lift : ∀ y ∈ qlat C, ∃ z ∈ qlat x.1, projAlong (listSpan ℚ X) *ᵥ z = y ∧
    ‖toSpace z‖ ^ 2 ≤ ‖toSpace y‖ ^ 2 + normSqSum V / 4

theorem Projects.nil : Projects x [] [] x.1 x.2 :=
  ⟨.nil, by simpa [latL, spannedLattice] using isSaturated_bot _, by simp [listSpan], by simp [listSpan],
    fun y hy => ⟨y, hy, by simp [listSpan, normSqSum]⟩⟩

/-- The lifting step in the proof of Lemma 4. -/
theorem Projects.cons [∀ r ν, (smithTask r ν).Method]
    {C : RatMatrix d (k + 1)} (h : Projects x X V C t) (hC : HasIndependentColumns C) (hv : IsPrimVec v C) :
    ∃ y, Projects x (y :: X) (v :: V) (perp v C) (projAlong (span ℚ {v}) *ᵥ t) := by
  obtain ⟨y, y_mem, lift, y_norm⟩ := h.exists_lift v (mem_latP_iff_qlat.1 hv.mem)
  have image : Euclid.projAlong (latL X) (toSpace y) = toSpace v := lift ▸ (pt_projAlong_eq (rspan_spanQ X) y).symm
  have longer : latL (y :: X) = latL X ⊔ ℤ ∙ toSpace y := by
    simp only [latL, spannedLattice, P02.range_fam, List.mem_cons, Set.ofPred_or, Set.ofPred_eq_eq_singleton,
      Set.image_union, Set.image_singleton, span_union, sup_comm]
  have quotient : latticeOf C = Euclid.quotientLattice (latL X) (latticeOf x.1) :=
    h.lat_eq.trans (lat_projAlong_mul (rspan_spanQ X) _)
  have two_steps w :
      projAlong (span ℚ {v}) *ᵥ projAlong (listSpan ℚ X) *ᵥ w = projAlong (listSpan ℚ (y :: X)) *ᵥ w := by
    rw [← toSpace_inj, pt_projAlong_eq (rspan_line v), pt_projAlong_eq (rspan_spanQ _),
      pt_projAlong_eq (rspan_spanQ _), longer, ← image, ← along_sup_line, Euclid.projAlong_along le_sup_left]
  refine ⟨y, h.lifts.cons y_mem lift ?_, ?_, ?_, ?_, fun w hw => ?_⟩
  · linarith [normSqSum_cons (v := v) (V := V), normSqSum_nonneg V]
  · exact longer ▸ h.saturated.sup_line (mem_latP_iff_qlat.2 y_mem) (image ▸ quotient ▸ hv.2)
  · rw [lat_perp hC hv, lat_projAlong_mul (rspan_spanQ _), quotient, longer, ← image, ← along_sup_line,
      along_along le_sup_left]
  · rw [h.target_eq, two_steps]
  · rw [← mem_latP_iff_qlat, lat_perp hC hv, ← lat_projAlong_mul (rspan_line v),
      mem_latP_iff_qlat, qlat_mul] at hw
    obtain ⟨w, w_mem, rfl⟩ := hw
    obtain ⟨z, z_mem, z_proj, z_norm⟩ := h.exists_lift _ (along_mem (t := 0) (mem_latP_iff_qlat.1 hv.mem) w_mem)
    have near : ‖toSpace (along v 0 w)‖ ^ 2 ≤ ‖toSpace (projAlong (span ℚ {v}) *ᵥ w)‖ ^ 2 +
        ‖toSpace v‖ ^ 2 / 4 := by
      simpa using norm_along_sq_le (t := 0) (y := w) (toSpace_eq_zero.not.1 hv.1)
    refine ⟨z, z_mem, ?_, z_norm.trans (by rw [normSqSum_cons]; linarith!)⟩
    rw [← two_steps, z_proj]
    exact projAlong_along

/-- The instance `(C, t)` at the level of the recursion below the vectors `V` of line 6. -/
structure Level (γ : ℝ) (x : RatMatrix d n × RatVector d) (V : List (RatVector d)) (C : RatMatrix d k)
    (t : RatVector d) : Prop where
  basis : HasIndependentColumns C
  rank : k + V.length = n
  lam_rank_le : successiveMinimum (latticeOf C) k ≤ successiveMinimum (latticeOf x.1) n
  short : ∀ v ∈ V, ‖toSpace v‖ ≤ γ * successiveMinimum (latticeOf x.1) n
  norm_col_le : ∀ j, ‖toSpace (C.col j)‖ ≤ 2 ^ n * 2 ^ (2 * leafCount x.1)
  projects : ∃ X, Projects x X V C t

theorem Level.top (hx : HasIndependentColumns x.1) : Level γ x [] x.1 x.2 :=
  ⟨hx, rfl, le_rfl, nofun, fun j => (norm_col_le_leafCount _ j).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)), [], .nil⟩

private theorem Level.lam_le (h : Level γ x V C t) {j} (hj : j ≤ k) :
    successiveMinimum (latticeOf C) j ≤ successiveMinimum (latticeOf x.1) n :=
  (lam_mono (isLat_latP C) hj h.basis.rk_latP.ge).trans h.lam_rank_le

/-- One level down: the lifting step of Lemma 4, and Lemma 2 for the LLL-reduced basis of Lemma 5. -/
theorem Level.next [∀ r ν, (smithTask r ν).Method]
    {C : RatMatrix d (k + 1)} (h : Level γ x V C t) (hγ : 0 ≤ γ) (hx : HasIndependentColumns x.1) (hv : Chosen γ C v) :
    Level γ x (v :: V) (perp v C) (projAlong (span ℚ {v}) *ᵥ t) := by
  have rank : k + 1 + V.length = n := h.rank
  have lam_le {j} (hj : j ≤ k) : successiveMinimum (latticeOf (perp v C)) j ≤ successiveMinimum (latticeOf x.1) n :=
    (lam_perp_le h.basis hv.primitive hj).trans (h.lam_le (Nat.succ_le_succ hj))
  obtain ⟨X, hX⟩ := h.projects
  obtain ⟨y, hy⟩ := hX.cons h.basis hv.primitive
  refine ⟨isBasis_perp h.basis hv.primitive, by rw [List.length_cons]; omega, lam_le le_rfl,
    List.forall_mem_cons.2 ⟨?_, h.short⟩, fun j => ?_, y :: X, hy⟩
  · exact hv.norm_le.trans (mul_le_mul_of_nonneg_left (h.lam_le k.succ_pos) hγ)
  · calc ‖toSpace ((perp v C).col j)‖ ≤ 2 ^ k * successiveMinimum (latticeOf (perp v C)) (j + 1) :=
      norm_col_perp_le h.basis hv.primitive j
      _ ≤ 2 ^ n * 2 ^ (2 * leafCount x.1) := by
        gcongr
        exacts [one_le_two, by omega, (lam_le j.2).trans (hx.lam_le_leafCount le_rfl)]

/-- [DH11, Lemma 4], at every level; `v_n` is what line 6 would return in rank 1. Sizes: `small_chosen`. -/
theorem Level.exists_lifts (h : Level γ x V C t) : ∃ X, Projects x X V C t ∧
    (∀ y ∈ X, ‖toSpace y‖ ^ 2 ≤ n * (γ * successiveMinimum (latticeOf x.1) n) ^ 2) ∧
      (k = 0 → X.length = n ∧ latL X = latticeOf x.1) := by
  obtain ⟨X, hX⟩ := h.projects
  refine ⟨X, hX, fun y hy => ?_, ?_⟩
  · calc ‖toSpace y‖ ^ 2 ≤ normSqSum V := hX.lifts.norm_sq_le y hy
      _ ≤ V.length * (γ * successiveMinimum (latticeOf x.1) n) ^ 2 := normSqSum_le h.short
      _ ≤ n * (γ * successiveMinimum (latticeOf x.1) n) ^ 2 := by
        gcongr
        exact h.rank ▸ Nat.le_add_left ..
  · rintro rfl
    refine ⟨hX.lifts.length_eq.trans (by simpa using h.rank), hX.saturated.along_eq_bot_iff.1 ?_⟩
    rw [← lat_projAlong_mul (rspan_spanQ X), ← hX.lat_eq, ← (isLat_latP C).rk_eq_zero_iff, h.basis.rk_latP]

end QL.Common.DH11
