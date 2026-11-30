/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.PartOne.Prep
public import QLStatement.P03.Lemmas.Peel.Induction
import QL.P03.Levels.Perturb
import QL.P03.Limits.Text
import QL.Analysis.Asymp.Tactic.Rules
import QL.Num.Logs.Basic
import QL.Prob.Pmf.Bits

/-! # Paper 3: good preprocessing strings exist; the parameters of Peel can be chosen

The lattice of the strings is `ℤⁿ + ℤ a/q`. Its dual consists of integer relations among the `a_i` modulo `q`, and
none is short; its index over `ℤⁿ` is so small that a narrow Gaussian is far from uniform. -/

public section

namespace QL.P03

open P02 Euclid Filter Matrix MeasureTheory Real
open scoped InnerProductSpace

variable {n K Q q : ℕ}

/-! ## Numbers without short relations -/

private theorem digits_eq_zero {d : ℕ → ℤ} (small : ∀ j < K, |d j| < Q)
    (sum : ∑ j ∈ Finset.range K, d j * Q ^ j = 0) : ∀ j < K, d j = 0 := by
  induction K generalizing d with
  | zero => simp
  | succ K ih =>
    have split : Q * ∑ j ∈ Finset.range K, d (j + 1) * Q ^ j + d 0 = 0 := by
      simpa [Finset.sum_range_succ', Finset.mul_sum, pow_succ', mul_left_comm] using sum
    have first : d 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-_, (eq_neg_of_add_eq_zero_right split).trans
      (mul_neg ..).symm⟩ (small 0 K.succ_pos)
    have pos : (Q : ℤ) ≠ 0 := ((abs_nonneg _).trans_lt (small 0 K.succ_pos)).ne'
    have rest := ih (fun j hj => small (j + 1) (by omega))
      ((mul_eq_zero.1 (by simpa only [first, add_zero] using split)).resolve_left pos)
    rintro (_ | j) hj
    exacts [first, rest j (by omega)]

/-- A vector with at most `K` nonzero entries is determined by `K` moments. -/
private theorem eq_zero_of_moments {y : Fin n → ℤ} (short : ∑ i, y i ^ 2 ≤ K)
    (moments : ∀ j < K, ∑ i, y i * (i : ℤ) ^ j = 0) : y = 0 := by
  let s := Finset.univ.filter (y · ≠ 0)
  have card : s.card ≤ K := by
    have one (i) (hi : i ∈ s) : 1 ≤ y i ^ 2 := sq_pos_of_ne_zero (Finset.mem_filter.1 hi).2
    have := (Finset.card_nsmul_le_sum s _ 1 one).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
    simp only [nsmul_eq_mul, mul_one] at this
    omega
  have distinct : Function.Injective fun t => ((s.equivFin.symm t).1 : ℤ) :=
    fun _ _ e => s.equivFin.symm.injective (Subtype.ext (Fin.ext (Nat.cast_injective e)))
  have zero := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun t => y (s.equivFin.symm t)) distinct
    fun j => by
      rw [s.equivFin.symm.sum_comp fun i => y i * (i.1 : ℤ) ^ j.1, Finset.sum_coe_sort s fun i => y i * (i : ℤ) ^ j.1,
        Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_mul]
      exact moments j (j.2.trans_le card)
  ext i
  by_contra ne
  exact ne (by simpa using congrFun zero (s.equivFin ⟨i, by simpa [s] using ne⟩))

/-- The number with the digits `1, i, i², …` in base `n^(K+1)`. -/
private def powers (n K : ℕ) (i : Fin n) : ℤ := ∑ j ∈ Finset.range K, (i : ℤ) ^ j * (n ^ (K + 1) : ℕ) ^ j

/-- A relation modulo `q` among these numbers is long: a short one holds over `ℤ`, digit by digit. -/
private theorem eq_zero_of_dvd (lt : K < n) {y : Fin n → ℤ} (short : ∑ i, y i ^ 2 ≤ K)
    (dvd : ((n ^ ((K + 2) * K + 2) : ℕ) : ℤ) ∣ ∑ i, y i * powers n K i) : y = 0 := by
  have one : (1 : ℤ) ≤ n := by omega
  have digit (j) (hj : j < K) : |∑ i, y i * (i : ℤ) ^ j| < (n ^ (K + 1) : ℕ) :=
    calc _ ≤ ∑ i, y i ^ 2 * (n : ℤ) ^ K := by
          refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_pow, Nat.abs_cast]
          gcongr
          exacts [(Int.natCast_natAbs _).ge.trans (Int.natAbs_le_self_sq _),
            (pow_le_pow_left₀ (by omega) (by omega) j).trans (pow_le_pow_right₀ one hj.le)]
      _ < _ := by
          rw [← Finset.sum_mul, Nat.cast_pow, pow_succ']
          gcongr
          omega
  have swap : ∑ i, y i * powers n K i =
      ∑ j ∈ Finset.range K, (∑ i, y i * (i : ℤ) ^ j) * (n ^ (K + 1) : ℕ) ^ j := by
    simp only [powers, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [swap] at dvd
  refine eq_zero_of_moments short (digits_eq_zero digit (Int.eq_zero_of_abs_lt_dvd dvd ?_))
  calc _ ≤ ∑ j ∈ Finset.range K, ((n ^ (K + 1) : ℕ) : ℤ) ^ K := by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj := Finset.mem_range.1 hj
        grw [abs_mul, digit j hj, abs_pow, Nat.abs_cast, ← pow_succ']
        exact pow_le_pow_right₀ (by simpa using one_le_pow₀ one) hj
    _ < _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        logs

/-! ## The lattice -/

variable [NeZero n] {a : Fin n → ℤ}

/-- The basis `a/q, e₁, …, e_(n-1)`. -/
private def basis (a : Fin n → ℤ) (q : ℕ) : Matrix (Fin n) (Fin n) ℚ := updateCol 1 0 fun i => a i / q

/-- The vector `a/q`. -/
private noncomputable def frac (a : Fin n → ℤ) (q : ℕ) : Vec (Fin n) := WithLp.toLp 2 fun i => a i / q

private theorem mem_basis (one : a 0 = 1) (hq : q ≠ 0) {y} :
    y ∈ latM ((basis a q).map re) ↔ ∃ c : ℤ, y - (c : ℝ) • frac a q ∈ integerLattice (Fin n) := by
  have entry (z : Fin n → ℤ) (i) : (((basis a q).map re) *ᵥ fun j => (z j : ℝ)) i =
      z 0 * (a i / q) + if i = 0 then 0 else z i := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Finset.sum_congr rfl
      (g := fun j => if i = j then (z j : ℝ) else 0) fun j hj => by
        obtain rfl | ne := eq_or_ne i j <;> simp [basis, Finset.ne_of_mem_erase hj, *]]
    simp [basis, mul_comm]
  rw [mem_latM_iff_mulVec]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z 0, fun i => ⟨if i = 0 then 0 else z i, by simp [hz, entry, frac]⟩⟩
  · rintro ⟨c, hc⟩
    choose w hw using hc
    refine ⟨fun i => if i = 0 then c + q * w 0 else w i - w 0 * a i, funext fun i => ?_⟩
    have ne : (q : ℝ) ≠ 0 := mod_cast hq
    have unit : (a 0 : ℝ) = 1 := mod_cast one
    have := hw i
    simp only [frac, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [entry]
    split_ifs with e <;> simp [field] <;> grind

/-- The test accepts the points near `ℤⁿ + ℤ a/q`, which are rare: `q` boxes of volume `4^(-n)`. -/
private theorem exists_far (one : a 0 = 1) (hq : q ≠ 0) (few : 8 * q ≤ 4 ^ n) {τ : ℝ} (hτ : 0 < τ)
    (narrow : τ ^ 2 ≤ π / (64 * log (4 * n))) (unit : IsUnit ((basis a q).map re).det) :
    ∃ f, IsAcceptOn (latM ((basis a q).map re)) f ∧ 5 / 8 ≤ adv (latM ((basis a q).map re)) f τ := by
  obtain ⟨box, far, mass, -⟩ := boxAcc_spec NeZero.one_le hτ narrow
  have square (z : Vec (Fin n)) : boxAcc z ^ 2 = boxAcc z := by
    by_cases hz : z ∈ {z : Vec (Fin n) | ∀ i, z i ∈ nearInt} <;> simp [boxAcc, hz]
  simp only [square] at mass
  let S : Set (Vec (Fin n)) := {z | ∃ c : ℤ, boxAcc (z + (c : ℝ) • frac a q) = 1}
  have whole : (q : ℝ) • frac a q ∈ integerLattice (Fin n) := fun i => ⟨a i, by simp [frac, field]⟩
  have accept : IsAcceptOn (latM ((basis a q).map re)) (S.indicator 1) := by
    refine isAcceptOn_indicator ?_ fun y hy x => ?_
    · simp only [S, Set.ofPred_exists]
      exact .iUnion fun c => (box.measurable.comp (measurable_add_const _)) (measurableSet_singleton 1)
    · obtain ⟨c, hc⟩ := (mem_basis one hq).1 hy
      refine (Equiv.addRight c).exists_congr fun c' => ?_
      rw [← box.per _ hc (x + _), Equiv.coe_addRight, Int.cast_add, add_smul]
      congr! 2
      abel
  have upper (z) : S.indicator 1 z ≤ ∑ u ∈ Finset.range q, boxAcc (z + (u : ℝ) • frac a q) := by
    refine Set.indicator_apply_le' (fun ⟨c, hc⟩ => ?_) fun _ => Finset.sum_nonneg fun _ _ => box.nonneg _
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg c (Int.natCast_ne_zero.2 hq))
    have lt : u < q := mod_cast hu.ge.trans_lt (Int.emod_lt_of_pos c (by omega))
    have split : (c : ℝ) • frac a q = (u : ℝ) • frac a q + (c / q) • (q : ℝ) • frac a q := by
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← add_smul]
      exact congrArg (· • _) (mod_cast hu ▸ (Int.emod_add_ediv_mul c q).symm)
    rw [split, ← add_assoc, box.per _ (Submodule.smul_mem _ _ whole)] at hc
    exact hc.ge.trans (Finset.single_le_sum (f := fun u : ℕ => boxAcc (z + (u : ℝ) • frac a q))
      (fun _ _ => box.nonneg _) (Finset.mem_range.2 lt))
  have lower (z) : boxAcc z ≤ S.indicator 1 z :=
    Set.indicator_apply_le' (fun hz => (Set.indicator_of_mem (show z ∈ S from ⟨0, by simp [boxAcc, hz]⟩) _).ge)
      fun _ => accept.nonneg _
  have spans : IsFullRankLattice (integerLattice (Fin n)) := by
    rw [integerLattice_eq_span]
    exact spans_lat (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have := spans.isProbabilityMeasure_unif
  obtain ⟨b, lattice, -⟩ := exists_basis_latM unit
  have rare : mean (latM ((basis a q).map re)) (S.indicator 1) ≤ q * (4 ^ n)⁻¹ := by
    have shifted (u : ℕ) := box.toIsAcceptanceFunction.comp (measurable_add_const ((u : ℝ) • frac a q))
    rw [spans.mean_comp (.refl ℝ _) (fun v hv => (mem_basis one hq).2 ⟨0, by simpa⟩) accept (lattice ▸ spans_lat b)]
    have terms (u) (_ : u ∈ Finset.range q) := (shifted u).integrable (μ := unif (integerLattice (Fin n)))
    refine (integral_mono accept.integrable (integrable_finsetSum _ terms) upper).trans_eq ?_
    rw [integral_finsetSum _ terms]
    simp [spans.integral_shift box.measurable box.per, mass]
  have often := integral_mono (μ := gaussianMeasure _ τ) box.integrable accept.integrable lower
  have small : (q * (4 ^ n)⁻¹ : ℝ) ≤ 1 / 8 ∧ ((4 ^ n)⁻¹ : ℝ) ≤ 1 / 8 := by logs
  rw [adv, mean, mass, le_abs] at far
  have nonneg : 0 ≤ ∫ z, boxAcc z ∂gaussianMeasure (Vec (Fin n)) τ := integral_nonneg box.nonneg
  exact ⟨_, accept, le_trans (by rcases far with far | far <;> linarith [small.1, small.2]) (le_abs_self _)⟩

/-- The dual lattice consists of integer relations modulo `q`. -/
private theorem exists_relation (one : a 0 = 1) (hq : q ≠ 0) {d} (mem : d ∈ dual (latM ((basis a q).map re))) :
    ∃ y : Fin n → ℤ, (∀ i, d i = y i) ∧ (q : ℤ) ∣ ∑ i, y i * a i := by
  have integral (i) : ∃ z : ℤ, d i = z := by
    have unit : EuclideanSpace.single i (1 : ℝ) ∈ integerLattice (Fin n) := fun j => ⟨if j = i then 1 else 0, by simp⟩
    have product := (mem_dual.1 mem).2 _ ((mem_basis one hq).2 ⟨0, by simpa using unit⟩)
    simpa [EuclideanSpace.inner_single_right] using product
  choose y hy using integral
  obtain ⟨c, hc⟩ := (mem_dual.1 mem).2 _ ((mem_basis one hq (y := frac a q)).2 ⟨1, by simp⟩)
  refine ⟨y, hy, c, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← hc, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [frac, hy, field]

/-- `n = 2^m`, `K = 704 (m + 2)²`, `τ² = 1 / (32 (m + 2))`. -/
private theorem exists_numbers (N : ℕ) : ∃ (n K : ℕ) (τ2 : ℚ), N ≤ n ∧ K ≠ 0 ∧ K < n ∧
    8 * n ^ ((K + 2) * K + 2) ≤ 4 ^ n ∧ 0 < τ2 ∧ τ2 ≤ π / (64 * log (4 * n)) ∧ 22 * log (4 * n) ≤ K * τ2 := by
  have large : ∀ᶠ m : ℕ in atTop, 704 * (m + 2) ^ 2 < 2 ^ m ∧
      3 + m * ((704 * (m + 2) ^ 2 + 2) * (704 * (m + 2) ^ 2) + 2) ≤ 2 * 2 ^ m := by asymp
  obtain ⟨m, ⟨lt, few⟩, le⟩ := (large.and (eventually_ge_atTop N)).exists
  refine ⟨2 ^ m, 704 * (m + 2) ^ 2, 1 / (32 * (m + 2)), le.trans m.lt_two_pow_self.le, by positivity, lt, ?_,
    by positivity, ?_, by logs⟩
  on_goal 2 =>
    rw [le_div_iff₀ (by logs)]
    logs [log (4 * (2 ^ m : ℕ)) ≤ m + 2]
  rw [← pow_mul, show 8 = 2 ^ 3 from rfl, ← pow_add, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos few

omit [NeZero n] in
/-- A test with a given advantage is carried out on a fine grid. -/
private theorem exists_gridAdv {B : Matrix (Fin n) (Fin n) ℝ} (unit : IsUnit B.det) {f}
    (accept : IsAcceptOn (latM B) f) {τ : ℝ} (hτ : 0 < τ) : ∃ (p : ℕ) (D : Grid p n → PMF Bool),
      adv (latM B) f τ - 1 / 8 ≤ gridAdv B p (fun y => (D y).real true) τ := by
  have fine (c : ℝ) : ∀ᶠ p : ℕ in atTop, 2 ^ n * (2⁻¹ ^ p * c) / τ + 2 * 0 ≤ 1 / 8 := by asymp
  obtain ⟨p, near⟩ := (fine _).exists
  let D (y : Grid p n) := PMF.bernoulliReal (∫ z, f z ∂cellLaw B p y)
  have error := (abs_gridAdv_sub_le unit accept hτ (acc := fun y => (D y).real true) fun y => by
    rw [(PMF.real_bernoulliReal (accept.integral_mem _)).1, sub_self, abs_zero]).trans near
  exact ⟨p, D, by linarith [(abs_le.1 error).1]⟩

/-- Definition 11.5: in arbitrarily large ranks there are a distinguisher and a string that is good for it. -/
theorem exists_good (N : ℕ) : ∃ n ≥ N, ∃ (p : ℕ) (s : Str n p) (D : Grid p n → PMF Bool), s.Good D := by
  obtain ⟨n, K, τ2, large, ne, lt, few, pos, narrow, wide⟩ := exists_numbers N
  refine ⟨n, large, ?_⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, q = n ^ ((K + 2) * K + 2) := ⟨_, rfl⟩
  have modulus : q ≠ 0 := hq ▸ pow_ne_zero _ (NeZero.ne n)
  have one : powers n K 0 = 1 := by simp [powers, zero_pow_eq, ne]
  have data : Data (basis (powers n K) q) τ2 := ⟨by simp [basis, ← cramer_apply, one, modulus], pos⟩
  have unit : IsUnit ((basis (powers n K) q).map re).det :=
    (RingHom.map_det re (basis (powers n K) q) ▸ data.unit.map re :)
  have hτ : (0 : ℝ) < τ2 := mod_cast pos
  obtain ⟨f, accept, far⟩ := exists_far one modulus (hq ▸ few) (sqrt_pos.2 hτ) ((sq_sqrt hτ.le).trans_le narrow) unit
  obtain ⟨p, D, near⟩ := exists_gridAdv unit accept (sqrt_pos.2 hτ)
  have range : Range n (1 / 2 : ℚ) := ⟨NeZero.pos n, by norm_num, by norm_num⟩
  obtain ⟨_ | d | s, good⟩ := Input.exists_prepGood (ε := 1 / 2) (D := D) ⟨data, range, by norm_num, by norm_num⟩
    ((le_trans (by push_cast; linarith) near).trans_eq (advantage_eq ..).symm)
  on_goal 3 => exact ⟨p, s, D, good⟩
  · exact good.elim
  obtain ⟨mem, nonzero, short⟩ := shortDual_iff.1 good
  obtain ⟨y, hy, dvd⟩ := exists_relation one modulus mem
  have square : ‖toSpace d‖ ^ 2 = (∑ i, y i ^ 2 : ℤ) := by
    simp only [EuclideanSpace.norm_sq_eq, hy]
    simp
  have width : (kappa n (1 / 2) : ℝ) ≤ K * τ2 :=
    range.kappa_le.trans (le_of_eq_of_le (by norm_num [ell]; ring_nf) wide)
  have bound : ‖toSpace d‖ ^ 2 ≤ K := by
    grw [short, div_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt hτ.le, div_le_iff₀ hτ]
    exact width
  have zero := eq_zero_of_dvd lt (mod_cast square ▸ bound) (hq ▸ dvd)
  exact (nonzero (funext fun i => by simpa [zero, toSpace, toSpace] using hy i)).elim

/-! ## Proposition 18.4 (b) -/

/-- The parameters of Peel and the condition `Fit` can be met together, with `W = 4^w` rational, for all factors, in all
large ranks and for unbounded area and height. -/
theorem eventually_exists_fit (g g' : ℝ) : ∀ᶠ n in atTop,
    ∃ (P : PeelPar n) (W : ℚ), P.Valid ∧ 0 < W ∧ P.w = logb 2 W / 2 ∧ Fit P g g' ⊤ ⊤ := by
  have ranks : ∀ᶠ n in atTop, rstar n < n := by asymp [rstar]
  filter_upwards [ranks] with n hn
  obtain ⟨w, large⟩ := exists_nat_ge (max (max 7 (8.3 * omega n * rstar n * 1))
    (max (logb 2 (2 * omega n * √n) + astar g g') (logb 2 g + 1.01 + cZero - astar g g')))
  simp only [max_le_iff] at large
  obtain ⟨⟨seven, pow⟩, room, high⟩ := large
  have power : (w : ℝ) ≤ 2 ^ (w : ℝ) := mod_cast w.lt_two_pow_self.le
  exact ⟨⟨n, rstar n, 1, w⟩, 4 ^ w, ⟨le_rfl, le_rfl, le_rfl, hn, pow.trans power, seven⟩, by positivity, by logs,
    by linarith, le_top, by linarith, le_top⟩

end QL.P03
