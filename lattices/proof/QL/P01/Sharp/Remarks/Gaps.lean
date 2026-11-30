/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Codes.Gap
public import QL.Algo.Lattice.Rat.Space
import QL.P01.Twostep.BarnesWall
import QL.Lattice.Euclid.Section
import QL.Algo.Lattice.Rat.Sizes
import QL.P01.Pair.Basic
import QL.Lattice.Geometry.Codes
public import QL.P01.Codes.Hull
import QL.Analysis.Measure.BallVolume
import QL.Num.Logs.Basic
import QL.Lattice.Slope.Hull
import QL.Prob.Measure.Unfold
import QLStatement.Base.Lattice.Notions
import QL.Lattice.Euclid.Minkowski
import QL.Lattice.Geometry.Heuristic
public import QL.Lattice.Euclid.Volume.Map

/-! # The gaps of `ℤ^n`, of the Barnes-Wall lattices and of Construction A lattices (Section 31.4) -/

public section

namespace QL.Sharp

open Codes Matrix Real
open Euclid
open scoped Pointwise

/-! ## The Gaussian heuristic and the gap -/

section Heuristic

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {L : Submodule ℤ F} {c x : ℝ}

/-- The ball of radius `√n / 6` has volume at most `1`. -/
private theorem pow_mul_ballVol_le_one {n : ℕ} (hn : 1 ≤ n) : (√n / 6) ^ n * ballVol n ≤ 1 := by
  logs [ballVol_le hn]

variable (h : IsDiscreteLattice L)
include h

/-- The gap does not change under scaling. -/
theorem gap_smul (hc : 0 < c) : gap (c • L) = gap L := by
  rw [gap, gap, dual_smul hc.ne', gh_div_lam_smul h hc, gh_div_lam_smul h.isLat_dual (inv_pos.2 hc)]

variable [MeasurableSpace F] [BorelSpace F] (h0 : L ≠ ⊥)
include h0

omit [MeasurableSpace F] [BorelSpace F] in
private theorem le_gh_iff (hx : 0 ≤ x) : x ≤ gh L ↔ x ^ latticeRank L * ballVol (latticeRank L) ≤ covolume L := by
  rw [← gh_pow h h0, mul_le_mul_iff_of_pos_right (ballVol_pos _),
    pow_le_pow_iff_left₀ hx (gh_pos h).le (h.rk_eq_zero_iff.not.2 h0)]

omit [MeasurableSpace F] [BorelSpace F] in
/-- `√n / 6 ≤ gh(L) / (covol L)^(1/n) ≤ √n / 2` for a lattice of rank `n ≥ 1`. -/
theorem gh_bounds : √(latticeRank L) / 6 * normalizedDet L ≤ gh L ∧ gh L ≤ √(latticeRank L) / 2 * normalizedDet L := by
  have covol_pos := h.covol_pos
  constructor
  · rw [le_gh_iff h h0 (by positivity), mul_pow, h.nd_pow, mul_right_comm]
    exact mul_le_of_le_one_left covol_pos.le (pow_mul_ballVol_le_one (h.one_le_rk_iff.2 h0))
  · rw [← pow_le_pow_iff_left₀ (gh_pos h).le (by positivity) (h.rk_eq_zero_iff.not.2 h0),
      ← mul_le_mul_iff_of_pos_right (ballVol_pos (latticeRank L)), gh_pow h h0, mul_pow, h.nd_pow, mul_right_comm]
    exact le_mul_of_one_le_left covol_pos.le (one_le_pow_mul_ballVol _)

/-- Minkowski's first theorem: `λ₁(L) ≤ 2 gh(L)`. -/
theorem lam_one_le_two_mul_gh : successiveMinimum L 1 ≤ 2 * gh L := by
  have : DiscreteTopology L := h
  have radius_pos : 0 < successiveMinimum L 1 / 2 := half_pos (lam_one_pos h h0)
  rw [← div_le_iff₀' two_pos, le_gh_iff h h0 radius_pos.le, h.rk_eq_finrank_linearSpan, ← volume_real_ball 0 radius_pos]
  exact ENNReal.toReal_le_of_le_ofReal h.covol_pos.le volume_ball_lam_le_covol

/-- Section 31.4: the gap of a lattice is at least `1 / 2`. -/
theorem half_le_gap : 1 / 2 ≤ gap L := by
  refine le_max_of_le_left ?_
  rw [le_div_iff₀ (lam_one_pos h h0)]
  linarith [lam_one_le_two_mul_gh h h0]

omit [MeasurableSpace F] [BorelSpace F] in
/-- Bounds for `gh / λ₁` from bounds `a ≤ λ₁ ≤ b`. -/
private theorem gh_div_lam_bounds {a b : ℝ} (pos : 0 < a) (lower : a ≤ successiveMinimum L 1)
    (upper : successiveMinimum L 1 ≤ b) :
    √(latticeRank L) / 6 * normalizedDet L / b ≤ gh L / successiveMinimum L 1 ∧
      gh L / successiveMinimum L 1 ≤ √(latticeRank L) / 2 * normalizedDet L / a := by
  obtain ⟨le_gh, gh_le⟩ := gh_bounds h h0
  exact ⟨div_le_div₀ (gh_pos h).le le_gh (pos.trans_le lower) upper,
    div_le_div₀ ((gh_pos h).le.trans gh_le) gh_le pos lower⟩

end Heuristic

/-- Section 31.4: the gap of `ℤ^n` is of the order of `n^(1/2)`. -/
theorem gap_int {n : ℕ} (hn : 1 ≤ n) :
    √n / 6 ≤ gap (integerLattice (Fin n)) ∧ gap (integerLattice (Fin n)) ≤ √n / 2 := by
  have lattice : IsDiscreteLattice (integerLattice (Fin n)) := isLat_integerLattice
  have rk_eq : latticeRank (integerLattice (Fin n)) = n := rk_integerLattice.trans (Fintype.card_fin n)
  have ne_bot : integerLattice (Fin n) ≠ ⊥ := lattice.one_le_rk_iff.1 (hn.trans rk_eq.ge)
  have nd_eq : normalizedDet (integerLattice (Fin n)) = 1 := by rw [normalizedDet, covol_integerLattice, one_rpow]
  have lam_le : successiveMinimum (integerLattice (Fin n)) 1 ≤ 1 := by
    let unit : EuclideanSpace ℝ (Fin n) := .single ⟨0, hn⟩ 1
    have unit_mem : unit ∈ integerLattice (Fin n) := fun i => ⟨if i = ⟨0, hn⟩ then 1 else 0, by simp [unit]⟩
    simpa [unit] using lam_one_le unit_mem (by simp [unit])
  rw [gap, dual_integerLattice, max_self]
  simpa [rk_eq, nd_eq] using
    gh_div_lam_bounds lattice ne_bot one_pos
      (integral_integerLattice.one_le_lam lattice le_rfl (hn.trans rk_eq.ge)) lam_le

/-! ## The minimum of the Barnes-Wall lattices -/

open BW RatLat

/-- The element `√2` of `𝖱`. -/
local notation "√₂" => (Zsqrtd.sqrtd : ℤ√2)

variable {l : ℕ}

/-- Half of `⟨y, y⟩ + ⟨y', y'⟩`, where `y'` is the conjugate of `y`. -/
private def traceNorm (y : Idx l → ℤ√2) : ℤ := ∑ u, ((y u).re ^ 2 + 2 * (y u).im ^ 2)

private theorem traceNorm_sqrtd_smul (y : Idx l → ℤ√2) : traceNorm (√₂ • y) = 2 * traceNorm y := by
  simp only [traceNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by simp; ring

/-- The coordinates whose index begins with `a`. -/
private def half (a : Fin 2) : (Idx (l + 1) → ℤ√2) →ₗ[ℤ√2] Idx l → ℤ√2 :=
  .funLeft _ _ fun u => (Fin.cons a u : Idx (l + 1))

/-- `M_(l+1) ⊆ {(b + √2 z, b) : b, z ∈ M_l}`. -/
private theorem halves {y : Idx (l + 1) → ℤ√2} (hy : y ∈ balanced (l + 1)) :
    half 1 y ∈ balanced l ∧ ∃ z ∈ balanced l, half 0 y = half 1 y + √₂ • z := by
  suffices le : balanced (l + 1) ≤ (balanced l).comap (half 1) ⊓ (√₂ • balanced l).comap (half 0 - half 1) by
    obtain ⟨mem, z, hz, diff⟩ := le hy
    exact ⟨mem, z, hz, eq_add_of_sub_eq' diff.symm⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, b, head⟩ := Submodule.mem_span_pair.1 (hx 0)
  have half_tens (i : Fin 2) : half i (tensorOfFamily x) = x 0 i • tensorOfFamily (Fin.tail x) := by
    ext1 u
    simp [half, tensorOfFamily_apply, Fin.prod_univ_succ, Fin.tail]
  have tail_mem : tensorOfFamily (Fin.tail x) ∈ balanced l := Submodule.subset_span ⟨_, fun i => hx _, rfl⟩
  refine ⟨?_, a • tensorOfFamily (Fin.tail x), Submodule.smul_mem _ a tail_mem, ?_⟩
  · simpa only [SetLike.mem_coe, Submodule.mem_comap, half_tens] using Submodule.smul_mem _ _ tail_mem
  · simp [half_tens, ← head, add_smul, smul_smul]

private theorem le_traceNorm {y : Idx l → ℤ√2} (hy : y ∈ balanced l) (h0 : y ≠ 0) : 2 ^ l ≤ traceNorm y := by
  induction l with
  | zero =>
    have entry_ne : y default ≠ 0 := fun e => h0 (funext fun u => Subsingleton.elim default u ▸ e)
    have part_ne : (y default).re ≠ 0 ∨ (y default).im ≠ 0 := by simpa [Zsqrtd.ext_iff, imp_iff_not_or] using entry_ne
    rw [traceNorm, Fintype.sum_subsingleton _ default, pow_zero]
    refine Int.add_one_le_of_lt (a := 0) ?_
    rcases part_ne with _ | _ <;> positivity
  | succ l ih =>
    obtain ⟨second_mem, z, hz, first_eq⟩ := halves hy
    have split : traceNorm y = traceNorm (half 0 y) + traceNorm (half 1 y) := by
      rw [traceNorm, ← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
      rfl
    have traceNorm_zero : traceNorm (0 : Idx l → ℤ√2) = 0 := by simp [traceNorm]
    rw [split, pow_succ]
    by_cases second_zero : half 1 y = 0
    · have z_ne : z ≠ 0 := by
        rintro rfl
        have halves_zero : ∀ a, half a y = 0 := by simp [Fin.forall_fin_two, first_eq, second_zero]
        exact h0 (funext fun u => Fin.cons_self_tail u ▸ congrFun (halves_zero (u 0)) (Fin.tail u))
      rw [first_eq, second_zero, zero_add, traceNorm_sqrtd_smul, traceNorm_zero]
      linarith [ih hz z_ne]
    by_cases first_zero : half 0 y = 0
    · have second_eq : half 1 y = √₂ • -z := by rw [smul_neg, eq_neg_iff_add_eq_zero, ← first_eq, first_zero]
      have neg_ne : -z ≠ 0 := fun e => second_zero (by rw [second_eq, e, smul_zero])
      rw [first_zero, second_eq, traceNorm_sqrtd_smul, traceNorm_zero]
      linarith [ih (neg_mem hz) neg_ne]
    · have first_mem : half 0 y ∈ balanced l := first_eq ▸ add_mem second_mem (Submodule.smul_mem _ _ hz)
      linarith [ih first_mem first_zero, ih second_mem second_zero]

/-- The nonzero vectors of `L_l` have `⟨x, x⟩ ≥ 2^l`. -/
theorem le_dot_lat {x : Idx l → ℚ} (hx : x ∈ lat l) (h0 : x ≠ 0) : 2 ^ l ≤ x ⬝ᵥ x := by
  obtain ⟨y, hy, parts⟩ := hx
  have norm_eq : x ⬝ᵥ x = traceNorm y := by simp [traceNorm, dotProduct, parts, sq]
  rw [norm_eq]
  exact_mod_cast le_traceNorm hy fun e => h0 (funext fun u => by simp [parts, e])

/-- The nonzero vectors of `L'_l` have `⟨x, x⟩ ≥ 2^(l-1)`. -/
theorem le_dot_lat' {x : Idx l → ℚ} (hx : x ∈ lat' l) (h0 : x ≠ 0) : 2 ^ l ≤ 2 * x ⬝ᵥ x := by
  obtain ⟨y, hy, parts⟩ := hx
  have norm_eq : 2 * x ⬝ᵥ x = traceNorm y := by simp [traceNorm, dotProduct, parts, sq, Finset.mul_sum]
  rw [norm_eq]
  exact_mod_cast le_traceNorm hy fun e => h0 (funext fun u => by simp [parts, e])

/-! ## The gap of the Barnes-Wall lattices of rank `4^j` -/

section Embedded

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {j : ℕ} {e : (Idx (2 * j) → ℚ) →ₗ[ℤ] F}
  (h : Emb (form (2 * j)) e e)
include h

private theorem rk_map (X : Submodule ℤ (Idx (2 * j) → ℚ)) [X.IsLattice ℚ] : latticeRank (X.map e) = (2 ^ j) ^ 2 := by
  rw [h.rk_map, Submodule.IsLattice.finrank_of_pi ℚ, ← pow_mul']
  simp

private theorem norm_map (x : Idx (2 * j) → ℚ) : ‖e x‖ = √((x ⬝ᵥ x : ℚ) / 2 ^ j) := by
  rw [h.norm_eq, form, map_smul, show (2 * j + 1) / 2 = j by omega]
  simp [quad_apply, div_eq_inv_mul]

variable [FiniteDimensional ℝ F]

private theorem isLat_map (X : Submodule ℤ (Idx (2 * j) → ℚ)) [X.IsLattice ℚ] : IsDiscreteLattice (X.map e) :=
  h.isLat (Submodule.IsLattice.fg (A := ℚ))

private theorem map_ne_bot (X : Submodule ℤ (Idx (2 * j) → ℚ)) [X.IsLattice ℚ] : X.map e ≠ ⊥ :=
  (isLat_map h X).one_le_rk_iff.1 (rk_map h X ▸ Nat.one_le_iff_ne_zero.2 (by positivity))

omit [FiniteDimensional ℝ F] in
/-- The embedding carries `L' = L^♯` to the dual lattice. -/
private theorem dual_map_lat : Euclid.dual ((lat (2 * j)).map e) = (lat' (2 * j)).map e := by
  have fg : (lat (2 * j)).FG := Submodule.IsLattice.fg (A := ℚ)
  rw [← h.map_dualQ fg, ← ite_eq_left (t := lat' (2 * j)) (even_two_mul j), ← sharp_lat.2]
  congr 1
  ext y
  simp [mem_dualQ h.posDef fg, Pair.mem_sharp, Submodule.IsLattice.span_eq_top]

private theorem le_lam_map (X : Submodule ℤ (Idx (2 * j) → ℚ)) [X.IsLattice ℚ] {a : ℚ} (ha : 1 ≤ a)
    (long : ∀ {x}, x ∈ X → x ≠ 0 → 2 ^ (2 * j) ≤ a * x ⬝ᵥ x) : √(2 ^ j) / a ≤ successiveMinimum (X.map e) 1 := by
  rw [le_lam_one_iff (isLat_map h _) (map_ne_bot h _)]
  rintro _ ⟨x, hx, rfl⟩ ne_zero
  have le_dot := long hx fun zero => ne_zero (by simp [zero])
  rw [norm_map h]
  logs

private theorem lam_map_lat_le : successiveMinimum ((lat (2 * j)).map e) 1 ≤ √(2 ^ j) := by
  have tens_one : tensorOfFamily (fun _ : Fin (2 * j) => ![1, 1]) = (1 : Idx (2 * j) → ℤ√2) := by
    refine funext fun u => (tensorOfFamily_apply ..).trans (Finset.prod_eq_one fun i _ => ?_)
    generalize u i = a
    fin_cases a <;> rfl
  have one_mem : 1 ∈ lat (2 * j) := by
    refine ⟨1, Submodule.subset_span ⟨_, fun _ => Submodule.subset_span ?_, tens_one.symm⟩, fun u => ?_⟩ <;> simp
  refine (lam_one_le (Submodule.mem_map_of_mem one_mem) ((map_ne_zero_iff e h.injective).2 one_ne_zero)).trans ?_
  rw [norm_map h, show (1 : Idx (2 * j) → ℚ) ⬝ᵥ 1 = 2 ^ (2 * j) by simp [dotProduct]]
  logs

/-- As `2 L' ⊆ L ⊆ L' = L^♯`, the normalized determinant of `L` lies between `1` and `2`. -/
private theorem nd_map_lat_mem : normalizedDet ((lat (2 * j)).map e) ∈ Set.Icc 1 2 := by
  have pos : 0 < normalizedDet ((lat (2 * j)).map e) := (isLat_map h _).nd_pos
  have lower : normalizedDet ((lat' (2 * j)).map e) ≤ normalizedDet ((lat (2 * j)).map e) :=
    (isLat_map h _).nd_le_of_index (Submodule.map_mono bw_parts.le) (by rw [rk_map h, rk_map h])
  have double_le : (2 : ℝ) • (lat' (2 * j)).map e ≤ (lat (2 * j)).map e := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, bw_parts.two_smul_le ⟨x, hx, rfl⟩, by simp [two_smul]⟩
  have upper : normalizedDet ((lat (2 * j)).map e) ≤ 2 * normalizedDet ((lat' (2 * j)).map e) := by
    rw [← (isLat_map h _).nd_smul (map_ne_bot h _) two_pos]
    exact (isLat_map h _).nd_le_of_index double_le (by rw [(isLat_map h _).rk_smul two_ne_zero, rk_map h, rk_map h])
  rw [← dual_map_lat h, (isLat_map h _).nd_dual] at lower upper
  rw [div_le_iff₀ pos] at lower
  rw [mul_one_div, le_div_iff₀ pos] at upper
  constructor <;> nlinarith

private theorem gap_map_lat [MeasurableSpace F] [BorelSpace F] :
    √(2 ^ j) / 6 ≤ gap ((lat (2 * j)).map e) ∧ gap ((lat (2 * j)).map e) ≤ √(2 ^ j) := by
  obtain ⟨one_le_nd, nd_le_two⟩ := nd_map_lat_mem h
  have nd_dual_le : normalizedDet ((lat' (2 * j)).map e) ≤ 1 := by
    rw [← dual_map_lat h, (isLat_map h _).nd_dual]
    exact div_le_one_of_le₀ one_le_nd (by positivity)
  have root_rk (X : Submodule ℤ (Idx (2 * j) → ℚ)) [X.IsLattice ℚ] : √(latticeRank (X.map e)) = 2 ^ j := by
    simp [rk_map h]
  obtain ⟨lower, upper⟩ := gh_div_lam_bounds (isLat_map h _) (map_ne_bot h _) (by positivity)
    (le_lam_map h _ le_rfl fun hx h0 => (le_dot_lat hx h0).trans_eq (one_mul _).symm) (lam_map_lat_le h)
  obtain ⟨-, upper'⟩ := gh_div_lam_bounds (isLat_map h _) (map_ne_bot h _) (by positivity)
    (le_lam_map h _ one_le_two le_dot_lat') le_rfl
  rw [root_rk] at lower upper upper'
  rw [gap, dual_map_lat h]
  refine ⟨le_max_of_le_left (le_trans ?_ lower), max_le (upper.trans ?_) (upper'.trans ?_)⟩ <;> logs

end Embedded

/-- Section 31.4: the gaps of the Barnes-Wall lattices `L_l` and `L'_l` of rank `n = 2^l = 4^j` are of the order of
`n^(1/4)`, for every multiple `c ⟨·,·⟩` of the standard form (`BW.form l` is the case `c = 2^(-j)`). -/
theorem gap_barnesWall {j n : ℕ} (hn : n = 4 ^ j) {c : ℚ} (hc : 0 < c)
    {e : (Idx (2 * j) → ℚ) →ₗ[ℤ] EuclideanSpace ℝ (Idx (2 * j))} (h : Emb (c • 1) e e)
    {X : Submodule ℤ (Idx (2 * j) → ℚ)} (hX : X = lat (2 * j) ∨ X = lat' (2 * j)) :
    (n : ℝ) ^ (1 / 4 : ℝ) / 6 ≤ gap (X.map e) ∧ gap (X.map e) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  let a : ℝ := √(c * 2 ^ j)
  have emb : Emb (form (2 * j)) (a⁻¹ • e) (a⁻¹ • e) := by
    refine ⟨posDef_form, fun x y => ?_, fun _ => rfl⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, h.inner,
      ← mul_assoc, ← mul_inv, mul_self_sqrt (by positivity), form, show (2 * j + 1) / 2 = j by omega]
    simp
    field_simp
  have rescale : X.map e = a • X.map (a⁻¹ • e) := by
    rw [smul_eq_linearImage, linearImage, ← Submodule.map_comp]
    exact congrArg (X.map ·) (LinearMap.ext fun x => (smul_inv_smul₀ (by positivity : a ≠ 0) _).symm)
  rw [show (n : ℝ) ^ (1 / 4 : ℝ) = √(2 ^ j) by logs, rescale]
  rcases hX with rfl | rfl
  · rw [gap_smul (isLat_map emb _) (by positivity)]
    exact gap_map_lat emb
  · rw [gap_smul (isLat_map emb _) (by positivity), ← dual_map_lat emb, gap, (isLat_map emb _).dual_dual, max_comm]
    exact gap_map_lat emb

/-! ## Construction A -/

/-- Section 31.4: under the hypotheses of Corollary 42.6 (b) the gap of the Construction A lattice of a random code is
of the order of `1`, with the probability given there. -/
theorem pr_gap_consA {p m : ℕ} [Fact p.Prime] (h2 : 2 ≤ m) (he : Even m) (hp : max m 71 ≤ p) :
    1 - 3 / p - 2 ^ (1 - m : ℤ) ≤ Grass.pr fun C : Grass p m (m / 2) =>
      hull C.code = ⊥ ∧ 1 / 2 ≤ gap (consA C.code) ∧ gap (consA C.code) < 4 := by
  have half (C : Grass p m (m / 2)) : 1 / 2 ≤ gap (consA C.code) :=
    half_le_gap (isLat_consA C.code) ((isLat_consA C.code).one_le_rk_iff.1 (by rw [rk_consA]; omega))
  simp only [half, true_and]
  exact pr_hull_gap h2 he hp

end QL.Sharp
