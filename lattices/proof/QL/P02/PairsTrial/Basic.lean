/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PairsTrial.Sivp
public import QLStatement.P02.Lemmas.Pairs
import QL.Prob.Test.Solvers
import QL.P02.Probe.Properties
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 2, Algorithm 17.3: a trial for primal-dual pairs

Bounded pairs, the numbers, the basis `B̂` of step 1, the range of `σ`, and the set `ℰ` of the proof of
Proposition 17.4. -/

public section

namespace QL.P02.Rand

open Euclid Real Submodule Matrix End
open scoped Pointwise

variable {n : ℕ}

variable {δ g g' P η s q : ℚ} {B C D : List (QVec n)} {H : IMat n}
  {ask : IMat n → PMF (Option (QVec n × (Fin n → QVec n)))}

/-! ## Bounded pairs -/

/-- A nonzero vector of `Λ` has a nonzero integer inner product with one of `n` independent vectors of `Λ^*`; so the
product of their norms is at least `1`. -/
theorem exists_one_le_mul {Λ : Submodule ℤ (Vec (Fin n))} {w : Fin n → Vec (Fin n)} (hw : LinearIndependent ℝ w)
    (mem : ∀ i, w i ∈ dual Λ) {x} (hx : x ∈ Λ) (h0 : x ≠ 0) : ∃ i, 1 ≤ ‖w i‖ * ‖x‖ := by
  by_contra! short
  have orth (i) : w i ∈ (ℝ ∙ x)ᗮ := by
    obtain ⟨z, hz⟩ := (mem_dual.1 (mem i)).2 x hx
    have lt_one : |(z : ℝ)| < 1 := hz ▸ (abs_real_inner_le_norm _ _).trans_lt (short i)
    obtain rfl : z = 0 := Int.abs_lt_one_iff.1 (mod_cast lt_one)
    exact mem_orthogonal_singleton_iff_inner_left.2 (by simpa using hz)
  have top : span ℝ (Set.range w) = ⊤ := eq_top_of_finrank_eq (by rw [finrank_span_eq_card hw]; simp)
  have self_orth : x ∈ (ℝ ∙ x)ᗮ := span_le.2 (Set.range_subset_iff.2 orth) (top ▸ mem_top)
  exact h0 (inner_self_eq_zero (𝕜 := ℝ).1 (self_orth x (mem_span_singleton_self x)))

/-- PAPER. P02 Definition 17.1, second sentence: the solutions of `PrimalDualPair` are the `(g, g_*)`-bounded
primal-dual pairs. -/
theorem sol_pairs_iff {g g' : ℝ} {B : QMat n} {u : QVec n} {w : Fin n → QVec n} :
    (PrimalDualPair n g g').IsSolution B (u, w) ↔
    PrimalDual (Common.latticeOf B) (toSpace u) (fun i => toSpace (w i)) ∧
      ‖toSpace u‖ ≤ g * normalizedDet (Common.latticeOf B) ∧
      ∀ i, ‖toSpace (w i)‖ ≤ g' / normalizedDet (Common.latticeOf B) :=
  ⟨fun ⟨⟨mem, ne, short⟩, indep, dual⟩ => ⟨⟨vecR_ne_zero ne, mem, Common.linearIndependent_pt.2 indep,
      fun i => (dual i).1⟩, short, fun i => (dual i).2⟩,
    fun ⟨pair, short, short'⟩ => ⟨⟨pair.mem, toSpace_eq_zero.not.1 pair.ne, short⟩,
      (Common.linearIndependent_pt).1 pair.indep, fun i => ⟨pair.dual i, short' i⟩⟩⟩

/-- PAPER. P02, after Definition 17.1: `g g_* ≥ 1` if a lattice `Λ` of rank `n` has a `(g, g_*)`-bounded primal-dual
pair `(u; w)`. -/
theorem one_le_mul_of_pair {Λ : Submodule ℤ (Vec (Fin n))} (h : IsFullRankLattice Λ) {a a' : ℝ} {u w}
    (pair : PrimalDual Λ u w) (short : ‖u‖ ≤ a * normalizedDet Λ) (short' : ∀ i, ‖w i‖ ≤ a' / normalizedDet Λ) :
    1 ≤ a * a' := by
  obtain ⟨i, hi⟩ := exists_one_le_mul pair.indep pair.dual pair.mem pair.ne
  have nd_pos := h.isLattice.nd_pos
  calc (1 : ℝ) ≤ ‖w i‖ * ‖u‖ := hi
    _ ≤ a' / normalizedDet Λ * (a * normalizedDet Λ) :=
      mul_le_mul (short' i) short (norm_nonneg _) ((norm_nonneg _).trans (short' i))
    _ = a * a' := by field_simp

theorem one_le_of_pair (hH : H.det ≠ 0) {a} (h : (PrimalDualPair n g g').IsSolution (ratM H) a) : 1 ≤ g * g' :=
  have ⟨pair, short, short'⟩ := sol_pairs_iff.1 h
  mod_cast one_le_mul_of_pair (full_ratLat (det_ratM_ne hH)) pair short short'

/-- PAPER. P02, after Definition 17.1: the vectors `w_1, …, w_n` of a primal-dual pair are a certificate that
`λ₁(Λ) ≥ 1 / max_i ‖w_i‖`. -/
theorem inv_max_le_lam {Λ : Submodule ℤ (Vec (Fin n))} (h : IsFullRankLattice Λ) {u w} (pair : PrimalDual Λ u w) :
    1 / ⨆ i, ‖w i‖ ≤ successiveMinimum Λ 1 := by
  obtain ⟨x, hx, e⟩ := (isLeast_lam_one h.isLattice fun bot => pair.ne (bot.le pair.mem)).1
  obtain ⟨i, hi⟩ := exists_one_le_mul pair.indep pair.dual hx.1 hx.2
  have pos : 0 < ‖w i‖ := norm_pos_iff.2 (pair.indep.ne_zero i)
  calc 1 / ⨆ i, ‖w i‖ ≤ 1 / ‖w i‖ := one_div_le_one_div_of_le pos (le_ciSup (Finite.bddAbove_range fun i => ‖w i‖) i)
    _ ≤ successiveMinimum Λ 1 := e ▸ (div_le_iff₀' pos).2 hi

@[sign] theorem Range.pos_real (h : Range n δ) : (0 : ℝ) < δ := mod_cast h.pos

/-- An oracle that succeeds returns some bounded pair; so `g g_* ≥ 1`. -/
theorem Succeeds.one_le (h : Range n δ) {ask} (ha : Succeeds (n := n) δ ask (PrimalDualPair n g g')) :
    1 ≤ g * g' := by
  by_contra lt
  refine (h.pos_real.trans_le ha).not_ge (PMF.ex_le fun H hH => (PMF.pr_eq_zero ?_).le)
  rintro _ - ⟨u, -, hu⟩
  exact lt (one_le_of_pair ((mem_support_WnZ (one_le_of_large h.large)).1 hH).1.det_ne_zero hu)

/-! ## Numbers -/

section
variable (h : Range n δ)
include h

@[sign] theorem Range.large_real : (1000 : ℝ) ≤ n := Rand.large_real h.large

theorem Range.one_le_sqrt : 1 ≤ √n := Real.one_le_sqrt.2 (by linarith [h.large_real])

theorem Range.le_one_real : (δ : ℝ) ≤ 1 := mod_cast h.le_one

@[sign] theorem Range.eps_pos : 0 < epsOf n δ := pow_pos (div_pos h.pos_real (by linarith [h.large_real])) _

theorem Range.eps_le : n ^ 5 * epsOf n δ ≤ 10⁻¹ ^ 9 * δ := by logs [epsOf, cPair, h.large_real, h.pos_real, h.le_one]

theorem Range.sq_mul_eps_le : n ^ 2 * epsOf n δ ≤ 10⁻¹ ^ 9 := by logs [h.eps_le, h.le_one, h.large_real]

theorem Range.eps_le' : epsOf n δ ≤ 1 / 12 := by logs [h.sq_mul_eps_le, h.large_real]

theorem Range.eps_lt_one : epsOf n δ < 1 := by linarith [h.eps_le']

theorem Range.le_ratio : (1000 : ℝ) ≤ n / δ :=
  h.large_real.trans (le_div_self n.cast_nonneg h.pos_real h.le_one_real)

theorem Range.le_logb : 9 ≤ logb 2 (n / δ) := by logs [h.le_ratio]

/-- `η_ε(ℤ)² = Θ(log (n/δ))` -/
theorem etaZ_epsOf :
    integerSmoothing (epsOf n δ) ^ 2 ∈ Set.Icc (2 ^ 18 / 5 * logb 2 (n / δ)) (2 ^ 16 * logb 2 (n / δ)) := by
  have log_div (c : ℝ) (hc : 0 < c) : log (c / epsOf n δ) = log c + 2 ^ 18 * log 2 * logb 2 (n / δ) := by
    logs [epsOf, cPair, h.large_real, h.pos_real]
  obtain ⟨lower, upper⟩ := etaZ_mem h.eps_pos h.eps_le'
  rw [log_div _ (by norm_num)] at lower upper
  have log_ge := h.le_logb
  generalize logb 2 (n / δ) = L at *
  exact ⟨le_trans (by logs) (sqrt_le_iff.1 lower).2, ((le_sqrt' (etaZ_pos h.eps_pos)).1 upper).trans (by logs)⟩

/-- `η_ε(ℤ)² = O(n)` -/
theorem Range.etaZ_le : integerSmoothing (epsOf n δ) ≤ 2 ^ 9 * √n := by
  have log_le : logb 2 (n / δ) ≤ 2 * n := by logs [h.le, h.large_real]
  exact le_of_sq_le_sq ((etaZ_epsOf h).2.trans (by logs [√n ^ 2 = n])) (by positivity)

/-- `ϵ = e^(-3n) ≤ 10^(-4) δ / n³` -/
theorem Range.exp_le : exp (-3 * n) ≤ 10⁻¹ ^ 4 * δ / n ^ 3 := by logs [h.le, h.large_real]

end

theorem Range.epsSq_pos (h : Range n δ) : 0 < epsSq n δ :=
  sub_pos.2 (one_lt_pow₀ (by linarith [h.eps_pos]) (pow_ne_zero _ (Nat.one_le_iff_ne_zero.1 (one_le_of_large h.large))))

/-- `ε' ≤ 2 n² ε` -/
theorem Range.epsSq_le (h : Range n δ) : epsSq n δ ≤ 2 * (n ^ 2 * epsOf n δ) := by
  have small : ((n ^ 2 : ℕ) : ℝ) * epsOf n δ ≤ 1 := by num [h.sq_mul_eps_le]
  exact (one_add_pow_sub_one_le h.eps_pos.le small).trans_eq (by rw [Nat.cast_pow])

/-- `ε' ≤ 10^(-3)`, as `2 n² ε ≤ 10^(-3)`. -/
theorem Range.epsSq_small (h : Range n δ) : epsSq n δ ≤ 10⁻¹ ^ 3 :=
  calc epsSq n δ ≤ 2 * (n ^ 2 * epsOf n δ) := h.epsSq_le
    _ ≤ 10⁻¹ ^ 3 := by linarith [h.sq_mul_eps_le]

section
variable (h : PairParams n δ g g' P η)
include h

@[sign] theorem PairParams.pos_real : (0 : ℝ) < g := mod_cast h.pos

@[sign] theorem PairParams.dual_pos_real : (0 : ℝ) < g' := mod_cast h.pos'

@[sign] theorem PairParams.P_pos : (0 : ℝ) < P := by logs [h.le_P, h.pos', h.large_real]

@[sign] theorem PairParams.one_le_eta : (1 : ℝ) ≤ η := (one_le_etaZ h.eps_pos h.eps_le').trans h.le_eta

/-- `b P ≥ 1`, as `b P ≥ 32 √n g g_*`. -/
theorem PairParams.one_le_mul : (1 : ℝ) ≤ 2 * g * P :=
  calc (1 : ℝ) ≤ 32 * √n * g * g' := by logs [h.one_le, h.pos, h.pos', h.large_real]
    _ ≤ 2 * g * P := by logs [h.le_P, h.pos, h.pos', h.large_real]

theorem PairParams.one_le_mul_eta : (1 : ℝ) ≤ 2 * g * P * η := one_le_mul_of_one_le_of_one_le h.one_le_mul h.one_le_eta

theorem PairParams.trialParams {K : ℝ} (hK : 1 ≤ K) : TrialParams n (epsOf n δ) (2 * g) P (0.06 * δ) K where
  two_le := le_trans (by decide) h.large
  eps_pos := h.eps_pos
  eps_le := h.eps_le'
  b_pos := mul_pos two_pos h.pos
  P_pos := mod_cast h.P_pos
  one_le := mod_cast h.one_le_mul
  kappa_pos := by linarith [h.pos_real, h.toRange.pos_real]
  kappa_le := by linarith [h.le_one_real]
  one_le_K := hK

/-- `2 b P η̂ ≤ 2^(2n - 1)`, because `η̂² = O(n)`. -/
theorem PairParams.mul_le : 2 * (2 * (2 * g) * P * η : ℝ) ≤ 2 ^ (2 * n) := by
  have eta : (η : ℝ) ≤ 2 ^ 10 * √n := by linarith [h.eta_le, h.etaZ_le]
  have small : (g * g' : ℝ) ≤ 2 ^ n := mod_cast h.le_pow
  calc 2 * (2 * (2 * g) * P * η : ℝ) ≤ 2 * (2 * (2 * g) * (32 * √n * g') * (2 ^ 10 * √n)) := by grw [h.P_le, eta]
    _ = 2 ^ 18 * √n ^ 2 * (g * g') := by ring
    _ ≤ 2 ^ 18 * n * 2 ^ n := by grw [sq_sqrt n.cast_nonneg, small]
    _ ≤ 2 ^ (2 * n) := by logs [h.large_real]

/-- `8 b P ≤ 512 √n g g_*` -/
theorem PairParams.eight_mul_le : (8 * (2 * g) * P : ℝ) ≤ 512 * √n * g * g' :=
  calc (8 * (2 * g) * P : ℝ) ≤ 8 * (2 * g) * (32 * √n * g') := by grw [h.P_le]
    _ = 512 * √n * g * g' := by ring

end

/-! ## Step 1: the basis `B̂` -/

theorem normSq_pos {v : QVec n} (h : v ≠ 0) : 0 < normSq v :=
  mod_cast (pow_pos (norm_pos_iff.2 (vecR_ne_zero h)) 2).trans_eq (norm_vecR_sq v)

/-- Scaling by a power of two brings the squared norm into `(q/4, q]`. -/
theorem normSq_scaled (hq : 0 < q) {v : QVec n} (h : v ≠ 0) :
    normSq ((2 : ℚ) ^ Int.log 4 (q / normSq v) • v) ∈ Set.Ioc (q / 4) q := by
  have pos := normSq_pos h
  have scaled (z : ℤ) : normSq ((2 : ℚ) ^ z • v) = 4 ^ z * normSq v := by
    rw [normSq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_zpow]
    norm_num [normSq]
  have upper := Int.zpow_log_le_self (b := 4) (by norm_num) (div_pos hq pos)
  have lower := Int.lt_zpow_succ_log_self (b := 4) (by norm_num) (q / normSq v)
  rw [zpow_add_one₀ (by norm_num), div_lt_iff₀ pos] at lower
  rw [le_div_iff₀ pos] at upper
  push_cast at lower upper
  rw [scaled]
  exact ⟨by linarith, upper⟩

/-- The vectors `C` are pairwise orthogonal, orthogonal to `B`, and their norms lie in `(a/2, a]` for `a² = q`; with `B`
they are linearly independent, and the Gram-Schmidt norms are at most `max {‖B̃‖, a}`. -/
structure Extends (B : List (QVec n)) (q : ℚ) (C : List (QVec n)) : Prop where
  indep : Indep (B ++ C)
  orth : ∀ v ∈ C, toSpace v ∈ (spanL B)ᗮ
  normSq_mem : ∀ v ∈ C, normSq v ∈ Set.Ioc (q / 4) q
  pairwise : C.Pairwise fun v w => v ⬝ᵥ w = 0
  gsMax_le : maxGramSchmidtNorm (fam (B ++ C)) ≤ max (maxGramSchmidtNorm (fam B)) √q

theorem Extends.norm_le (h : Extends B q C) {v} (hv : v ∈ C) : ‖toSpace v‖ ≤ √q :=
  le_sqrt_of_sq_le ((norm_vecR_sq v).trans_le (mod_cast (h.normSq_mem v hv).2))

theorem Extends.ne_zero (h : Extends B q C) {v} (hv : v ∈ C) : toSpace v ≠ 0 := by
  refine vecR_ne_zero ?_
  rintro rfl
  obtain ⟨lower, upper⟩ := h.normSq_mem 0 hv
  simp only [normSq, dotProduct_zero] at lower upper
  linarith

private theorem Extends.concat (h : Extends B q C) {v : QVec n} (ne : v ≠ 0) (orth : toSpace v ∈ (spanL (B ++ C))ᗮ)
    (size : normSq v ∈ Set.Ioc (q / 4) q) : Extends B q (C ++ [v]) where
  indep := List.append_assoc B C [v] ▸ indep_concat.2
    ⟨h.indep, fun mem => vecR_ne_zero ne (inner_self_eq_zero (𝕜 := ℝ).1 (orth _ (mem_spanQ.1 mem)))⟩
  orth := List.forall_mem_append.2
    ⟨h.orth, List.forall_mem_singleton.2 (orthogonal_le (spanL_append B C ▸ le_sup_left) orth)⟩
  normSq_mem := List.forall_mem_append.2 ⟨h.normSq_mem, List.forall_mem_singleton.2 size⟩
  pairwise := by
    refine List.pairwise_append.2 ⟨h.pairwise, List.pairwise_singleton .., fun u hu w hw => ?_⟩
    obtain rfl := List.mem_singleton.1 hw
    have inner := orth _ (fam_mem_spanL (List.mem_append_right B hu))
    rw [inner_toSpace] at inner
    exact_mod_cast inner
  gsMax_le := by
    rw [← List.append_assoc, gsMax_concat]
    refine max_le h.gsMax_le (le_max_of_le_right ((norm_starProjection_apply_le ..).trans (le_sqrt_of_sq_le ?_)))
    rw [norm_vecR_sq]
    exact_mod_cast size.2

/-- The vectors that come from `e_1, …, e_j`. -/
private noncomputable def added (B : List (QVec n)) (q : ℚ) (j : ℕ) : List (QVec n) :=
  (((gsTail B).take j).filter (· ≠ 0)).map fun v => (2 : ℚ) ^ Int.log 4 (q / normSq v) • v

private theorem added_spec (hB : Indep B) (hq : 0 < q) (j : ℕ) (hj : j ≤ n) : Extends B q (added B q j) ∧
    spanL (B ++ added B q j) = spanL (B ++ ((List.finRange n).take j).map (Pi.single · 1)) := by
  induction j with
  | zero => exact ⟨⟨(List.append_nil B).symm ▸ hB, nofun, nofun, .nil, (List.append_nil B).symm ▸ le_max_left ..⟩, rfl⟩
  | succ j ih =>
    obtain ⟨hC, span⟩ := ih (by omega)
    have lt : j < (List.finRange n).length := by simpa using hj
    have lt' : j < (gsTail B).length := by simpa [gsTail] using hj
    set D := B ++ ((List.finRange n).take j).map (Pi.single · 1)
    set e : QVec n := Pi.single (List.finRange n)[j] 1
    have next : (gsTail B)[j] = e - projL D *ᵥ e := by simp [gsTail, e, D]
    have orth : toSpace (e - projL D *ᵥ e) ∈ (spanL D)ᗮ := by
      rw [map_sub toSpace, vecR_mulVec, act_projL]
      exact sub_starProjection_mem_orthogonal _
    have target : spanL (B ++ ((List.finRange n).take (j + 1)).map (Pi.single · 1)) = spanL D ⊔ spanL [e] := by
      rw [List.take_succ_eq_append_getElem lt, List.map_append, ← List.append_assoc, spanL_append]
      rfl
    rw [target, ← spanL_concat_gs e one_ne_zero, one_smul, added, List.take_succ_eq_append_getElem lt', next,
      List.filter_append, List.map_append]
    by_cases zero : e - projL D *ᵥ e = 0
    · rw [zero, List.filter_cons_of_neg (by simp), List.filter_nil, List.map_nil, List.append_nil]
      exact ⟨hC, span.trans (sup_eq_left.2 (spanL_le.2 (by simp))).symm⟩
    · rw [List.filter_cons_of_pos (by simpa using zero), List.filter_nil, List.map_singleton]
      have scale : (2 : ℚ) ^ Int.log 4 (q / normSq (e - projL D *ᵥ e)) ≠ 0 := by positivity
      refine ⟨hC.concat (smul_ne_zero scale zero) ?_ (normSq_scaled hq zero), ?_⟩
      · rw [span, toSpace_smul]
        exact smul_mem _ _ orth
      · rw [← List.append_assoc, spanL_append _ [_], ← added, span, spanL_concat_gs e scale,
          ← spanL_concat_gs e one_ne_zero, one_smul]

/-- Step 1 of Algorithm 17.3. -/
theorem exists_extends (hB : Indep B) (hq : 0 < q) :
    ∃ C, complete B q = B ++ C ∧ (B ++ C).length = n ∧ Extends B q C := by
  obtain ⟨hC, span⟩ := added_spec hB hq n le_rfl
  refine ⟨added B q n, by rw [added, List.take_of_length_le (by simp [gsTail]), complete, scaled], ?_, hC⟩
  have unit (j) : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j = toSpace (Pi.single j 1 : QVec n) := by
    ext
    simp [Pi.single_apply, apply_ite]
  have top : spanL (B ++ added B q n) = ⊤ := by
    rw [span, List.take_of_length_le (by simp), eq_top_iff, ← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq]
    refine span_le.2 (Set.range_subset_iff.2 fun j => ?_)
    exact unit j ▸ fam_mem_spanL (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j)))
  rw [← hC.indep.finrank_spanL, top]
  simp

/-- The bounds for `Υ = ln (s⁺/s)`. -/
structure UpsBounds (n : ℕ) (s : ℚ) (Υ : ℝ) : Prop where
  pos : 0 < s
  nonneg : 0 ≤ Υ
  exp_le : 2 * exp Υ ≤ 2 ^ (2 * n)
  le : Υ ≤ 2 * n

section
variable (h : PairParams n δ g g' P η) (hB : TrialPair (2 * g) B s)
include h hB

/-- `a = ‖B̃‖ / (4 b P η̂)` -/
theorem sqrt_hatSq :
    √(gsMaxSq B / (4 * (2 * g) * P * η) ^ 2 : ℚ) = maxGramSchmidtNorm (fam B) / (4 * (2 * g) * P * η) := by
  push_cast
  rw [hB.indep.gsMaxSq_eq, ← div_pow, sqrt_sq
    (div_nonneg (maxGramSchmidtNorm_nonneg _) (by linarith [h.one_le_mul_eta]))]

/-- Step 1 in squares of norms, with the bound for the Gram-Schmidt norms. -/
theorem hatB_spec : ∃ C, cols (hatB (2 * g) P η B) = B ++ C ∧ (B ++ C).length = n ∧
    Extends B (gsMaxSq B / (4 * (2 * g) * P * η) ^ 2) C := by
  have pos : (0 : ℝ) < √(gsMaxSq B / (4 * (2 * g) * P * η) ^ 2 : ℚ) :=
    sqrt_hatSq h hB ▸ div_pos (hB.indep.maxGramSchmidtNorm_pos hB.ne) (by linarith [h.one_le_mul_eta])
  obtain ⟨C, e, length, hC⟩ := exists_extends hB.indep (Rat.cast_pos.1 (sqrt_pos.1 pos))
  exact ⟨C, (cols_ofCols (e ▸ length)).trans e, length, hC⟩

omit h hB in
/-- PAPER. P02 Algorithm 17.3, step 1: `B̂` consists of the vectors of `B` and of pairwise orthogonal vectors `b̂_j`
that are orthogonal to `V` and have norms in `(a/2, a]`; it is a basis of `M̂ = M ⊕ ℤ b̂_(k+1) ⊕ ⋯ ⊕ ℤ b̂_n`. -/
theorem exists_hatB_eq (h : PairParams n δ g g' P η) (hB : TrialPair (2 * g) B s) :
    let a := maxGramSchmidtNorm (fam B) / (4 * (2 * g) * P * η)
    ∃ C, cols (hatB (2 * g) P η B) = B ++ C ∧ (C.Pairwise fun v w => v ⬝ᵥ w = 0) ∧
      (∀ v ∈ C, toSpace v ∈ (spanL B)ᗮ ∧ ‖toSpace v‖ ∈ Set.Ioc (a / 2) a) ∧ (hatB (2 * g) P η B).det ≠ 0 ∧
      Common.latticeOf (hatB (2 * g) P η B) = latL B ⊔ latL C := by
  intro a
  obtain ⟨C, e, -, hC⟩ := hatB_spec h hB
  have root : √(gsMaxSq B / (4 * (2 * g) * P * η) ^ 2 : ℚ) = a := sqrt_hatSq h hB
  refine ⟨C, e, hC.pairwise, fun v hv => ⟨hC.orth v hv, ?_, root ▸ hC.norm_le hv⟩, indep_cols_iff.1 (e ▸ hC.indep),
    by rw [lat_eq_latL, e, latL_append]⟩
  have lower : ((gsMaxSq B / (4 * (2 * g) * P * η) ^ 2 : ℚ) : ℝ) / 4 < ‖toSpace v‖ ^ 2 := by
    rw [norm_vecR_sq]
    exact_mod_cast (hC.normSq_mem v hv).1
  rw [← root, div_lt_iff₀ two_pos, sqrt_lt' (by nlinarith [norm_pos_iff.2 (hC.ne_zero hv)])]
  linarith

theorem det_hatB_ne : (hatB (2 * g) P η B).det ≠ 0 :=
  have ⟨_, _, _, _, ne, _⟩ := exists_hatB_eq h hB
  ne

theorem latL_le_hatB : latL B ≤ Common.latticeOf (hatB (2 * g) P η B) := by
  obtain ⟨C, -, -, -, -, sum⟩ := exists_hatB_eq h hB
  exact sum ▸ le_sup_left

/-- The Gram-Schmidt norms of `B̂` are at most `‖B̃‖`. -/
theorem gsMax_hatB_le : maxGramSchmidtNorm (fam (cols (hatB (2 * g) P η B))) ≤ maxGramSchmidtNorm (fam B) := by
  obtain ⟨C, e, -, hC⟩ := hatB_spec h hB
  rw [e]
  refine hC.gsMax_le.trans (max_le le_rfl ((sqrt_hatSq h hB).trans_le ?_))
  exact div_le_self (maxGramSchmidtNorm_nonneg _) (by linarith [h.one_le_mul_eta])

/-- `π_V` maps `M̂` to `M` and does not increase norms. -/
theorem proj_mem {w : QVec n} (hw : toSpace w ∈ Common.latticeOf (hatB (2 * g) P η B)) :
    toSpace (projL B *ᵥ w) ∈ latL B ∧ ‖toSpace (projL B *ᵥ w)‖ ≤ ‖toSpace w‖ := by
  obtain ⟨C, e, -, hC⟩ := hatB_spec h hB
  have basis : ∀ u ∈ B ++ C, (spanL B).starProjection (toSpace u) ∈ latL B := fun u hu => by
    rcases List.mem_append.1 hu with mem | mem
    · exact (starProjection_eq_self_iff.2 (fam_mem_spanL mem)).symm ▸ fam_mem_latL mem
    · exact ((starProjection_apply_eq_zero_iff _).2 (hC.orth u mem)).symm ▸ zero_mem _
  have le : latL (B ++ C) ≤ (latL B).comap ((spanL B).starProjection.toLinearMap.restrictScalars ℤ) := latL_le.2 basis
  rw [lat_eq_latL, e] at hw
  rw [vecR_mulVec, act_projL]
  exact ⟨le hw, norm_starProjection_apply_le ..⟩

/-! ## The range of `σ` -/

/-- `s ≥ ‖B̃‖ / (2b)` -/
theorem gsMax_le_mul : maxGramSchmidtNorm (fam B) ≤ 2 * (2 * g) * s := by logs [hB.le, h.pos]

@[sign] theorem scale_pos : (0 : ℝ) < s :=
  (mul_pos_iff_of_pos_left (by linarith [h.pos_real])).1
  ((hB.indep.maxGramSchmidtNorm_pos hB.ne).trans_le (gsMax_le_mul h hB))

/-- `s e^Υ = s⁺` -/
theorem mul_exp_ups : s * exp (ups P η B s) = max (s : ℝ) (P * η * maxGramSchmidtNorm (fam B)) := by
  have pos := scale_pos h hB
  rw [ups, exp_log (div_pos (lt_max_of_lt_left pos) pos), mul_div_cancel₀ _ pos.ne']

/-- `s⁺/s ≤ 2 b P η̂` -/
theorem exp_ups_le : exp (ups P η B s) ≤ 2 * (2 * g) * P * η := by
  have pos := scale_pos h hB
  refine le_of_mul_le_mul_left ((mul_exp_ups h hB).trans_le (max_le ?_ ?_)) pos
  · exact le_mul_of_one_le_right pos.le (by linarith [h.one_le_mul_eta])
  · calc P * η * maxGramSchmidtNorm (fam B) ≤ P * η * (2 * (2 * g) * s) := by grw [gsMax_le_mul h hB]
      _ = s * (2 * (2 * g) * P * η) := by ring

/-- `s⁺/s ≤ 2^(2n - 1)` and `Υ ≤ 2n`. -/
theorem ups_mem : UpsBounds n s (ups P η B s) := by
  have exp_le : 2 * exp (ups P η B s) ≤ 2 ^ (2 * n) := by linarith [exp_ups_le h hB, h.mul_le]
  have le : ups P η B s ≤ 2 * n := by logs
  exact ⟨mod_cast scale_pos h hB, log_nonneg ((one_le_div (scale_pos h hB)).2 (le_max_left ..)), exp_le, le⟩

/-- `σ ≤ 2^(2n - 1) s` for `σ = s e^λ ≤ s⁺`. -/
theorem two_mul_width_le {l : ℝ} (hl : l ≤ ups P η B s) : 2 * (s * exp l) ≤ 2 ^ (2 * n) * s :=
  calc 2 * (s * exp l) ≤ 2 * exp (ups P η B s) * s := by grw [hl, mul_comm (s : ℝ), mul_assoc]
    _ ≤ 2 ^ (2 * n) * s := by grw [(ups_mem h hB).exp_le]

/-- `(B̂, s, σ)` is an input of Algorithm 14.1 for `σ ∈ [s, s⁺] ⊆ [s, 2^(2n) s]`. -/
theorem probeInput {l : ℝ} (hl : l ∈ Set.Icc 0 (ups P η B s)) : ProbeInput (hatB (2 * g) P η B) s (s * exp l) where
  large := h.large
  det_ne := det_hatB_ne h hB
  pos := (ups_mem h hB).pos
  le := le_mul_of_one_le_right (scale_pos h hB).le (one_le_exp hl.1)
  le' := by linarith [two_mul_width_le h hB hl.2, mul_pos (scale_pos h hB) (exp_pos l)]

theorem mul_ups_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t * ups P η B s ∈ Set.Icc 0 (ups P η B s) :=
  ⟨mul_nonneg ht.1 (ups_mem h hB).nonneg, mul_le_of_le_one_left (ups_mem h hB).nonneg ht.2⟩

theorem probeInput_self : ProbeInput (hatB (2 * g) P η B) s s := by
  simpa using probeInput h hB ⟨le_rfl, (ups_mem h hB).nonneg⟩

end

/-! ## The set `ℰ` -/

/-- The function `p` of Proposition 14.7 is the function `p^∨` of Corollary 15.3 for the sets of bounded pairs. -/
theorem pValid_validPair : pValid (validPair (exact n) ask g g') H =
    (mirror (exact n) ask H).prob
      {o | ∃ A H' a, o = some (A, H', a) ∧ a ∈ {a | ∃ u ∈ a, (PrimalDualPair n g g').IsSolution (ratM H') u}} := by
  refine (PMF.pr_map ..).trans (congrArg _ ?_)
  ext (_ | ⟨A, H', _ | a⟩) <;> simp [pairSol]

theorem eligible_of_certified : ∀ H ∈ certified n g', Eligible H := fun _ h => h.1

theorem full_scale_latI (hH : Eligible H) : IsFullRankLattice ((dilation n : ℝ)⁻¹ • latI H) :=
  (full_latI hH.hnf.det_ne_zero).smul (by positivity)

/-- By Corollary 15.3 (b), a query that has a valid answer lies in `ℰ`. -/
theorem mem_certified (hn : nZero ≤ n) (hg : 0 < g') (hH : Eligible H) {u}
    (hu : some u ∈ (validPair (exact n) ask g g' H).support) : H ∈ certified n g' := by
  obtain ⟨o, mem, e⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨A, H', a, rfl, ⟨-, indep, dual⟩, -⟩ := pairSol_eq_some.1 e
  obtain ⟨rows, near, rfl : H' = flip H A, -⟩ := (mem_support_mirror hH.hnf.det_ne_zero).1 mem
  have short (i) := short_transpose_mulVec hn hH rows near (g := g') (by positivity) (lat_ratM _ ▸ dual i)
  have det := det_smul_ne (B := (ratM A)ᵀ) (by simpa using det_ratM_ne (near.norms hn).1)
  have injective := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 det.isUnit)
  refine ⟨hH, _, ⟨Common.linearIndependent_pt.2 ?_, fun i => (short i).1, (full_scale_latI hH).rk_eq_fin.symm⟩,
    fun i => (short i).2⟩
  simpa only [Function.comp_def, mulVecLin_apply, smul_mulVec] using
    indep.map' ((dilation n : ℚ)⁻¹ • (ratM A)ᵀ).mulVecLin (LinearMap.ker_eq_bot.2 injective)

theorem Run.In.isSome {E : Set (IMat n)} {r : Run n} (h : r.In E) : r.vec.isSome := by
  obtain ⟨H, U, u, e, -⟩ := h
  simp [Run.vec, e]

/-- `ψ = ψ_ℰ` in every run. -/
theorem isSome_iff_in (hn : nZero ≤ n) (hg : 0 < g') {M : QMat n} (hM : M.det ≠ 0) (hs : 0 < s) {first} {r : Run n}
    (hr : r ∈ (course (exact n) first (validPair (exact n) ask g g') M s).support) :
    r.vec.isSome ↔ r.In (certified n g') := by
  refine ⟨fun h => ?_, Run.In.isSome⟩
  obtain ⟨U₁, _ | ⟨H, U, _ | u⟩⟩ := r
  · simp [Run.vec] at h
  · simp [Run.vec] at h
  · obtain ⟨reached, answer⟩ := (course_support (one_le_of_large hn) hM hs hr).2 _ rfl
    exact ⟨H, U, u, rfl, mem_certified hn hg reached.eligible answer⟩

/-- `√2 · 1.1 g_* / r ≤ P` -/
theorem PairParams.sqrt_two_mul_le (h : PairParams n δ g g' P η) : √2 * (1.1 * g') / rW n ≤ P :=
  calc √2 * (1.1 * g') / rW n = 11 * √2 * √n * g' := by rw [rW, div_div_eq_mul_div]; ring
    _ ≤ 16 * √n * g' := by logs [h.pos', h.large_real]
    _ ≤ P := h.le_P

/-- PAPER. P02 (17.1), from (14.6); `M''` is any nonzero lattice, in particular a sublattice of `M̂`. -/
theorem etaOn_certified_le (h : PairParams n δ g g' P η) {M'' : Submodule ℤ (Vec (Fin n))} (hM : IsDiscreteLattice M'')
    (h0 : M'' ≠ ⊥) {s' μ : ℝ} (hs : 0 < s') (sm : IsSmooth (epsOf n δ) s' M'') (hμ : 1 ≤ μ) :
    etaOn (epsSq n δ ^ (μ ^ 2)) M'' (certified n g') ≤ rW n * (μ * P * s') / √2 := by
  refine (etaOn_le_iff eligible_of_certified (by positivity)).2 fun H ⟨hH, u, hu, le⟩ => ?_
  have width : 0 < rW n := rW_pos (one_le_of_large h.large)
  rw [← dual_yLat hH.hnf.det_ne_zero] at hu ⊢
  calc _ ≤ μ * (1.1 * g') * s' :=
        smoothing_tensor_le hM h0 (full_yLat hH.hnf.det_ne_zero) h.eps_pos hs sm h.epsSq_small hu le hμ
    _ = rW n * (μ * (√2 * (1.1 * g') / rW n) * s') / √2 := by field_simp
    _ ≤ rW n * (μ * P * s') / √2 := by grw [h.sqrt_two_mul_le]

/-- (17.1) for `μ = 1` and `s' = σ/P`; the bound for `ε'` holds for `10^(-3) ≥ ε'`. -/
theorem etaOn_certified_le_of_isSmooth (h : PairParams n δ g g' P η) {M'' : Submodule ℤ (Vec (Fin n))}
    (hM : IsDiscreteLattice M'') (h0 : M'' ≠ ⊥) {σ : ℝ} (hσ : 0 < σ) (sm : IsSmooth (epsOf n δ) (σ / P) M'') :
    etaOn (10⁻¹ ^ 3) M'' (certified n g') ≤ rW n * σ / √2 := by
  have bound : etaOn (epsSq n δ) M'' (certified n g') ≤ rW n * σ / √2 := by
    simpa [mul_div_cancel₀ _ h.P_pos.ne'] using etaOn_certified_le h hM h0 (div_pos hσ h.P_pos) sm le_rfl
  rw [etaOn_le_iff eligible_of_certified (by positivity)] at bound ⊢
  exact fun H hH => (eta_anti (isLat_latTensor hM (full_scale_latI hH.1).isLattice).1 h.epsSq_pos h.epsSq_small).trans
    (bound H hH)

end QL.P02.Rand
