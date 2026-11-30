/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.Qary
public import QLStatement.P03.Lemmas.Two
import QL.Num.Series.Harmonic
import QL.P02.LweGap
import QL.Lattice.Geometry.Transference
import QL.Lattice.Euclid.Short.Minima
import QL.Num.Logs.Basic
import QL.Num.ZMod.Basic
import QL.Num.Special.Numbers

/-! # Paper 3, Lemma 19.1: random `q`-ary lattices -/

namespace QL.P03

open QL.Common Euclid Matrix Real Finset

variable {N k q d y : ℕ} {r t : ℝ}

/-! ## Integer points in a ball -/

/-- The nonzero integer vectors of norm less than `r`. -/
private noncomputable def ball (N : ℕ) (r : ℝ) : Finset (Fin N → ℤ) :=
  (Fintype.piFinset fun _ => Icc (-⌈r⌉) ⌈r⌉).filter fun x => x ≠ 0 ∧ ‖integerPoint x‖ < r

private theorem abs_le_norm (x : Fin N → ℤ) (i) : |(x i : ℝ)| ≤ ‖integerPoint x‖ :=
  PiLp.norm_apply_le (integerPoint x) i

private theorem mem_ball {x : Fin N → ℤ} : x ∈ ball N r ↔ x ≠ 0 ∧ ‖integerPoint x‖ < r := by
  refine mem_filter.trans (and_iff_right_of_imp fun ⟨_, short⟩ => Fintype.mem_piFinset.2 fun i => ?_)
  have coord_le : |(x i : ℝ)| ≤ ⌈r⌉ := ((abs_le_norm x i).trans short.le).trans (Int.le_ceil r)
  exact mem_Icc.2 (abs_le.1 (mod_cast coord_le))

private theorem one_le_norm {x : Fin N → ℤ} (hx : x ≠ 0) : 1 ≤ ‖integerPoint x‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact (one_le_abs_intCast hi).trans (abs_le_norm x i)

private theorem ball_eq_empty (hr : r ≤ 1) : ball N r = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => (one_le_norm (mem_ball.1 hx).1).not_gt ((mem_ball.1 hx).2.trans_le hr)

/-- `vol_N (r + √N/2)^N ≤ (4.14 r/√N + 2.07)^N`, as `vol_N ≤ (2πe/N)^(N/2)`. -/
private theorem card_ball_le (hN : 1 ≤ N) (hr : 0 ≤ r) : #(ball N r) ≤ (4.14 * r / √N + 2.07) ^ N := by
  calc (#(ball N r) : ℝ) ≤ (2 * π * exp 1 / N) ^ (N / 2 : ℝ) * (r + √N / 2) ^ N :=
        (P02.card_lt_ball hN hr fun _ hx => (mem_ball.1 hx).2).le
    _ = (√(2 * π * exp 1) / √N * (r + √N / 2)) ^ N := by
        rw [rpow_half (by positivity), sqrt_div (by positivity), mul_pow]
    _ ≤ (4.14 / √N * (r + √N / 2)) ^ N := by gcongr; exact sqrt_two_pi_exp_bounds.2.le
    _ = _ := by
        congr 1
        field

/-! ## Tails of `∑ j^(-x)` -/

/-- `∑_(j ≥ E) j^(-x) ≤ E^(-x) + E^(1-x)/(x - 1)` for `x = y + 1`, over the numbers `j = q/d`. -/
private theorem sum_div_le (hy : 1 ≤ y) {E : ℝ} (hE : 0 < E) (hq : q ≠ 0) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ∣ q ∧ E ≤ (q / d : ℕ)) :
    ∑ d ∈ D, 1 / ((q / d : ℕ) : ℝ) ^ (y + 1) ≤ 1 / E ^ (y + 1) + 1 / E ^ y / y := by
  have y_pos : (0 : ℝ) < y := mod_cast hy
  have le_ceil : E ≤ ⌈E⌉₊ := Nat.le_ceil E
  have ceil_pos : (0 : ℝ) < ⌈E⌉₊ := hE.trans_le le_ceil
  have inj : Set.InjOn (q / ·) D := fun a ha b hb (same : q / a = q / b) => by
    rw [← Nat.div_div_self (hD a ha).1 hq, same, Nat.div_div_self (hD b hb).1 hq]
  have subset : D.image (q / ·) ⊆ (range (q + 1)).image (⌈E⌉₊ + ·) := image_subset_iff.2 fun d hd => by
    have lower : ⌈E⌉₊ ≤ q / d := Nat.ceil_le.2 (hD d hd).2
    have upper : q / d ≤ q := Nat.div_le_self q d
    exact mem_image.2 ⟨q / d - ⌈E⌉₊, mem_range.2 (by omega), by omega⟩
  have tail : ∑ i ∈ range q, 1 / (⌈E⌉₊ + i + 1 : ℝ) ^ (y + 1) ≤ 1 / (⌈E⌉₊ : ℝ) ^ y / y := by
    rw [le_div_iff₀' y_pos]
    exact (mul_sum_one_div_pow_le ceil_pos y q).trans (sub_le_self _ (by positivity))
  calc ∑ d ∈ D, 1 / ((q / d : ℕ) : ℝ) ^ (y + 1) = ∑ j ∈ D.image (q / ·), 1 / (j : ℝ) ^ (y + 1) :=
        (sum_image (f := fun j : ℕ => 1 / (j : ℝ) ^ (y + 1)) inj).symm
    _ ≤ ∑ j ∈ (range (q + 1)).image (⌈E⌉₊ + ·), 1 / (j : ℝ) ^ (y + 1) :=
        sum_le_sum_of_subset_of_nonneg subset fun _ _ _ => by positivity
    _ = 1 / (⌈E⌉₊ : ℝ) ^ (y + 1) + ∑ i ∈ range q, 1 / (⌈E⌉₊ + i + 1 : ℝ) ^ (y + 1) := by
        rw [sum_image (by simp), sum_range_succ', add_comm]
        simp [add_assoc]
    _ ≤ 1 / E ^ (y + 1) + 1 / E ^ y / y := by
        grw [tail]
        gcongr

/-! ## The greatest common divisor of `q` and the coordinates of `s` -/

variable {s : Fin k → ZMod q}

/-- The ideal of `ℤ_q` that the coordinates of `s` generate. -/
private abbrev idealOf (s : Fin k → ZMod q) : AddSubgroup (ZMod q) := (Ideal.span (Set.range s)).toAddSubgroup

/-- The index `d` of that ideal, which is the greatest common divisor of `q` and the coordinates of `s`
(`dvd_gcdWith_iff`). -/
private noncomputable def gcdWith (s : Fin k → ZMod q) : ℕ := (idealOf s).index

private theorem card_mul_gcdWith (s : Fin k → ZMod q) : Nat.card (idealOf s) * gcdWith s = q :=
  (idealOf s).card_mul_index.trans (Nat.card_zmod q)

private theorem gcdWith_dvd (s : Fin k → ZMod q) : gcdWith s ∣ q := Dvd.intro_left _ (card_mul_gcdWith s)

private theorem gcdWith_zero : gcdWith (0 : Fin k → ZMod q) = q := by
  rw [gcdWith, idealOf, Ideal.span_eq_bot.2 (by simp), Submodule.bot_toAddSubgroup, AddSubgroup.index_bot,
    Nat.card_zmod]

private theorem div_pos_of_mem (hd : d ∈ q.properDivisors) : (0 : ℝ) < (q / d : ℕ) :=
  mod_cast Nat.div_pos (Nat.mem_properDivisors.1 hd).2.le (Nat.pos_of_mem_properDivisors hd)

private theorem cast_div_of_mem (hd : d ∈ q.properDivisors) : ((q / d : ℕ) : ℝ) = q / d :=
  Nat.cast_div (Nat.mem_properDivisors.1 hd).1 (mod_cast (Nat.pos_of_mem_properDivisors hd).ne')

variable [NeZero q]

private theorem gcdWith_pos (s : Fin k → ZMod q) : 0 < gcdWith s := Nat.pos_of_dvd_of_pos (gcdWith_dvd s) (NeZero.pos q)

private theorem gcdWith_dvd_val (s : Fin k → ZMod q) (i) : gcdWith s ∣ (s i).val :=
  Int.natCast_dvd_natCast.1 (ZMod.index_dvd_of_mem (by simpa using Ideal.subset_span (Set.mem_range_self i)))

/-- P03, proof of Lemma 19.1: `d` is the greatest common divisor of `q` and the coordinates of `s`. -/
private theorem dvd_gcdWith_iff {c : ℕ} : c ∣ gcdWith s ↔ c ∣ q ∧ ∀ i, c ∣ (s i).val := by
  refine ⟨fun h => ⟨h.trans (gcdWith_dvd s), fun i => h.trans (gcdWith_dvd_val s i)⟩, fun ⟨dvd, coords⟩ => ?_⟩
  have le : Ideal.span (Set.range s) ≤ RingHom.ker (ZMod.castHom dvd (ZMod c)) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using (ZMod.natCast_eq_zero_iff ..).2 (coords i))
  have index : (ZMod.castHom dvd (ZMod c)).toAddMonoidHom.ker.index = c := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 (ZMod.castHom_surjective dvd), AddSubgroup.card_top,
      Nat.card_zmod]
  exact index ▸ AddSubgroup.index_dvd_of_le le

private theorem gcdWith_mem (hs : s ≠ 0) : gcdWith s ∈ q.properDivisors := by
  have gcdWith_le : gcdWith s ≤ q := Nat.le_of_dvd (NeZero.pos q) (gcdWith_dvd s)
  refine Nat.mem_properDivisors.2 ⟨gcdWith_dvd s, gcdWith_le.lt_of_ne fun eq => hs (funext fun i => ?_)⟩
  rw [← ZMod.natCast_zmod_val (s i)]
  exact (ZMod.natCast_eq_zero_iff ..).2 ((dvd_gcdWith_iff.1 eq.symm.dvd).2 i)

/-- There are at most `(q/d)^k` vectors `s` for a given `d`. -/
private theorem card_gcdWith_le (S : Finset (Fin k → ZMod q)) : #{s ∈ S | gcdWith s = d} ≤ (q / d) ^ k := by
  have dvd {s} (hs : s ∈ ({s ∈ S | gcdWith s = d} : Finset _)) (i) : d ∣ (s i).val :=
    (dvd_gcdWith_iff.1 (mem_filter.1 hs).2.symm.dvd).2 i
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin k => range (q / d)) (fun s i => (s i).val / d)
    (fun s hs => ?_) fun s hs s' hs' same => funext fun i => ?_).trans_eq (by simp)
  · obtain rfl := (mem_filter.1 hs).2
    exact Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.div_lt_div_of_lt_of_dvd (gcdWith_dvd s) (ZMod.val_lt _))
  · exact ZMod.val_injective q ((Nat.div_left_inj (dvd hs i) (dvd hs' i)).1 (congrFun same i))

/-- `Aᵀ s` lies in `d ℤ_q^N`. -/
private theorem gcdWith_dvd_of_eq {A : Matrix (Fin k) (Fin N) (ZMod q)} {z : Fin N → ℤ}
    (h : Aᵀ *ᵥ s = fun j => (z j : ZMod q)) (j) : (gcdWith s : ℤ) ∣ z j :=
  ZMod.index_dvd_of_mem (congrFun h j ▸ Ideal.mem_span_range_iff_exists_fun.2 ⟨Aᵀ j, rfl⟩)

/-- `Aᵀ s` is uniform in the group `d ℤ_q^N` of order `(q/d)^N`. -/
private theorem pr_eq_le (s : Fin k → ZMod q) (v : Fin N → ZMod q) :
    (uniformLaw (Matrix (Fin k) (Fin N) (ZMod q))).prob {A | Aᵀ *ᵥ s = v} ≤ 1 / (q / gcdWith s : ℕ) ^ N := by
  have card : q / gcdWith s = Nat.card (idealOf s) :=
    Nat.div_eq_of_eq_mul_left (gcdWith_pos s) (card_mul_gcdWith s).symm
  rw [card, ← uniformLaw_map_transpose, PMF.pr_map]
  simpa using pr_mulVec_eq_le s v

/-- The union bound over `s ≠ 0` and the at most `c d` values `v ∈ V s` of `Aᵀ s`, where `N - k = y + 1`. -/
private theorem pr_exists_le (gap : N = k + (y + 1)) {β : Type} {V : (Fin k → ZMod q) → Finset β}
    {val : (Fin k → ZMod q) → β → Fin N → ZMod q} {c : ℕ → ℝ} (card : ∀ s, #(V s) = c (gcdWith s)) (hc : ∀ d, 0 ≤ c d) :
    (uniformLaw (Matrix (Fin k) (Fin N) (ZMod q))).prob {A | ∃ s ≠ 0, ∃ x ∈ V s, Aᵀ *ᵥ s = val s x} ≤
      ∑ d ∈ q.properDivisors, c d * (1 / ((q / d : ℕ) : ℝ) ^ (y + 1)) :=
  calc _ ≤ ∑ s ∈ univ.erase 0, (uniformLaw _).prob {A | ∃ x ∈ V s, Aᵀ *ᵥ s = val s x} :=
        (PMF.pr_mono _ fun A => by simp).trans (PMF.pr_biUnion_le _ _ _)
    _ ≤ ∑ s ∈ univ.erase (0 : Fin k → ZMod q), c (gcdWith s) * (1 / (q / gcdWith s : ℕ) ^ N) :=
        sum_le_sum fun s _ => card s ▸ PMF.pr_exists_le _ _ fun x _ => pr_eq_le s _
    _ = ∑ d ∈ q.properDivisors,
      #{s ∈ univ.erase (0 : Fin k → ZMod q) | gcdWith s = d} * (c d * (1 / (q / d : ℕ) ^ N)) := by
        rw [← sum_fiberwise_of_maps_to' (fun s hs => gcdWith_mem (ne_of_mem_erase hs))
          fun d => c d * (1 / (q / d : ℕ) ^ N)]
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ q.properDivisors, ((q / d : ℕ) : ℝ) ^ k * (c d * (1 / (q / d : ℕ) ^ N)) := by
        gcongr with d
        · have := hc d
          positivity
        · exact_mod_cast card_gcdWith_le _
    _ = _ := sum_congr rfl fun d hd => by
        have := div_pos_of_mem hd
        rw [gap, pow_add]
        field_simp

/-! ## The two steps -/

/-- The hypotheses of Lemma 19.1, with `x₀ = N - k = y + 1` and `t = q^(k/N)`. -/
private structure Sizes (N k q y : ℕ) (t : ℝ) : Prop where
  rank : 16 ≤ N
  dim : 1 ≤ k
  gap : N = k + (y + 1)
  quarter : N ≤ 4 * (y + 1)
  root_pow : t ^ N = q ^ k
  le_root : 2 ^ 8 * √N ≤ t
  log_le : log q ≤ 2 ^ N

/-- `b = √N q^(1 - k/N)/20` -/
private noncomputable def radius (N q : ℕ) (t : ℝ) : ℝ := √N * (q / t) / 20

namespace Sizes

variable (H : Sizes N k q y t)
include H

omit [NeZero q] in
private theorem three_le : 3 ≤ y := by
  have := H.rank
  have := H.quarter
  omega

omit [NeZero q] in
/-- `x₀ ≥ N/4` -/
private theorem quarter_le : (N / 4 : ℝ) ≤ y + 1 := by logs [H.quarter]

omit [NeZero q] in
private theorem sqrt_pos : 0 < √N := Real.sqrt_pos.2 (mod_cast lt_of_lt_of_le (by norm_num) H.rank)

omit [NeZero q] in
@[sign] private theorem root_pos : 0 < t := lt_of_lt_of_le (mul_pos (by norm_num) H.sqrt_pos) H.le_root

@[sign] private theorem radius_pos : 0 < radius N q t :=
  div_pos (mul_pos H.sqrt_pos (div_pos (mod_cast NeZero.pos q) H.root_pos)) (by norm_num)

/-- `E = q/b = 20 q^(k/N)/√N ≥ 5120` -/
private theorem le_div_radius : 5120 ≤ q / radius N q t :=
  calc (5120 : ℝ) ≤ 20 * t / √N := by logs [H.le_root, H.rank]
    _ = q / radius N q t := by logs [radius, H.root_pos, H.rank]

private theorem radius_lt : radius N q t < q :=
  (one_lt_div H.radius_pos).1 (lt_of_lt_of_le (by norm_num) H.le_div_radius)

/-- The step «Injectivity». -/
private theorem pr_not_injective :
    (uniformLaw (Matrix (Fin k) (Fin N) (ZMod q))).prob {A | ∃ s ≠ 0, Aᵀ *ᵥ s = 0} ≤ 2 ^ (1 - N / 4 : ℝ) := by
  calc _ ≤ ∑ d ∈ q.properDivisors, (1 : ℝ) * (1 / ((q / d : ℕ) : ℝ) ^ (y + 1)) := by
        simpa using pr_exists_le (q := q) H.gap (V := fun _ => {()}) (val := fun _ _ => 0) (c := fun _ => 1)
          (by simp) (by simp)
    _ ≤ 1 / 2 ^ (y + 1) + 1 / 2 ^ y / y := by
        simp only [one_mul]
        exact sum_div_le (le_trans (by norm_num) H.three_le) two_pos (NeZero.ne q) fun d hd =>
          ⟨(Nat.mem_properDivisors.1 hd).1, mod_cast Nat.one_lt_div_of_mem_properDivisors hd⟩
    _ ≤ 2 * (1 / 2 ^ (y + 1)) := by logs [H.three_le]
    _ ≤ 2 ^ (1 - N / 4 : ℝ) := by logs [H.quarter_le]

/-- The term of `d < b`, by the convexity of `x ↦ x^N`. -/
private theorem term_le (hd : d ∈ q.properDivisors) :
    #(ball N (radius N q t / d)) * (1 / ((q / d : ℕ) : ℝ) ^ (y + 1)) ≤
      1 / 2 * (0.414 ^ N * (1 / d ^ k : ℝ)) + 1 / 2 * (4.14 ^ N * (1 / ((q / d : ℕ) : ℝ) ^ (y + 1))) := by
  have one_le_d : (1 : ℝ) ≤ d := mod_cast Nat.pos_of_mem_properDivisors hd
  have one_le_N : 1 ≤ N := le_trans (by norm_num) H.rank
  have half : (2 : ℝ) ^ (N - 1) = 1 / 2 * 2 ^ N := by logs
  have first : (q / t / d) ^ N * (1 / (q / d : ℝ) ^ (y + 1)) = 1 / d ^ k := by logs [H.root_pow, H.gap, H.root_pos]
  rw [cast_div_of_mem hd]
  calc _ ≤ (4.14 * (radius N q t / d) / √N + 2.07) ^ N * (1 / (q / d : ℝ) ^ (y + 1)) := by
        gcongr
        exact card_ball_le one_le_N (by positivity)
    _ = (0.207 * (q / t / d) + 2.07) ^ N * (1 / (q / d : ℝ) ^ (y + 1)) := by
        congr 3
        rw [radius]
        field_simp
        norm_num
    _ ≤ 2 ^ (N - 1) * ((0.207 * (q / t / d)) ^ N + 2.07 ^ N) * (1 / (q / d : ℝ) ^ (y + 1)) := by
        gcongr
        exact add_pow_le (by positivity) (by positivity) N
    _ = 1 / 2 * ((2 * 0.207) ^ N * (1 / d ^ k) + (2 * 2.07) ^ N * (1 / (q / d : ℝ) ^ (y + 1))) := by
        rw [half, ← first]
        simp only [mul_pow]
        ring
    _ = _ := by
        norm_num only
        ring

omit [NeZero q] in
/-- The first terms add up to at most `2^(-N/4)`, as `∑_(d ≤ q) 1/d ≤ 1 + ln q`. -/
private theorem first_terms_le {D : Finset ℕ} (hD : D ⊆ q.properDivisors) :
    ∑ d ∈ D, 1 / 2 * (0.414 ^ N * (1 / d ^ k : ℝ)) ≤ 2 ^ (-N / 4 : ℝ) := by
  have subset : D ⊆ Icc 1 q := fun d hd =>
    mem_Icc.2 ⟨Nat.pos_of_mem_properDivisors (hD hd), (Nat.mem_properDivisors.1 (hD hd)).2.le⟩
  have harmonic_le : ∑ d ∈ D, (1 / d : ℝ) ≤ 1 + log q := by
    refine le_trans ?_ (harmonic_le_one_add_log q)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    exact sum_le_sum_of_subset_of_nonneg subset fun _ _ _ => by positivity
  calc _ ≤ ∑ d ∈ D, 1 / 2 * (0.414 ^ N * (1 / d : ℝ)) := by
        gcongr with d hd
        · exact_mod_cast (mem_Icc.1 (subset hd)).1
        · exact le_self_pow₀ (mod_cast (mem_Icc.1 (subset hd)).1) (Nat.one_le_iff_ne_zero.1 H.dim)
    _ ≤ 1 / 2 * (0.414 ^ N * (1 + log q)) := by grw [← mul_sum, ← mul_sum, harmonic_le]
    _ ≤ 0.84 ^ N := by logs [H.log_le]
    _ ≤ 2 ^ (-N / 4 : ℝ) := by logs

/-- The second terms add up to at most `2^(-N/4)`: `j = q/d` runs over integers above `E = q/b`. -/
private theorem second_terms_le {D : Finset ℕ} (hD : ∀ d ∈ D, d ∈ q.properDivisors ∧ d < radius N q t) :
    ∑ d ∈ D, 1 / 2 * (4.14 ^ N * (1 / ((q / d : ℕ) : ℝ) ^ (y + 1))) ≤ 2 ^ (-N / 4 : ℝ) := by
  have three_le : (3 : ℝ) ≤ y := mod_cast H.three_le
  have above (d) (hd : d ∈ D) : d ∣ q ∧ q / radius N q t ≤ (q / d : ℕ) := by
    obtain ⟨divisor, lt⟩ := hD d hd
    have d_pos : (0 : ℝ) < d := mod_cast Nat.pos_of_mem_properDivisors divisor
    refine ⟨(Nat.mem_properDivisors.1 divisor).1, ?_⟩
    rw [cast_div_of_mem divisor]
    gcongr
  have le_E := H.le_div_radius
  generalize q / radius N q t = E at above le_E
  have tail : ∑ d ∈ D, 1 / ((q / d : ℕ) : ℝ) ^ (y + 1) ≤ 0.34 * 5120 ^ (1 - N / 4 : ℝ) :=
    calc _ ≤ 1 / E ^ (y + 1) + 1 / E ^ y / y :=
          sum_div_le (le_trans (by norm_num) H.three_le) (by linarith) (NeZero.ne q) above
      _ = (1 / E + 1 / y) * (1 / E ^ y) := by field
      _ ≤ 0.34 * (1 / E ^ y) := by
          gcongr
          grw [← le_E, ← three_le]
          norm_num
      _ ≤ 0.34 * 5120 ^ (1 - N / 4 : ℝ) := by logs [H.quarter_le]
  have base_le : 4.14 / 5120 ^ (1 / 4 : ℝ) ≤ (0.49 : ℝ) := by logs
  calc _ ≤ 1 / 2 * (4.14 ^ N * (0.34 * 5120 ^ (1 - N / 4 : ℝ)) : ℝ) := by grw [← mul_sum, ← mul_sum, tail]
    _ ≤ 871 * (4.14 / 5120 ^ (1 / 4 : ℝ)) ^ N := by logs
    _ ≤ 871 * 0.49 ^ N := by gcongr
    _ ≤ 2 ^ (-N / 4 : ℝ) := by logs [H.rank]

/-- The step «The last successive minimum»: the probability of a nonzero vector of `Λ_q(A)` of norm below `b`. -/
private theorem pr_short : (uniformLaw (Matrix (Fin k) (Fin N) (ZMod q))).prob {A | ∃ s ≠ 0,
    ∃ x ∈ ball N (radius N q t / gcdWith s), Aᵀ *ᵥ s = fun j => ((gcdWith s * x j : ℤ) : ZMod q)} ≤
      2 ^ (-N / 4 : ℝ) + 2 ^ (-N / 4 : ℝ) := by
  let D := q.properDivisors.filter fun d : ℕ => d < radius N q t
  calc _ ≤ ∑ d ∈ q.properDivisors, #(ball N (radius N q t / d)) * (1 / ((q / d : ℕ) : ℝ) ^ (y + 1)) :=
        pr_exists_le H.gap (c := fun d => #(ball N (radius N q t / d))) (fun _ => rfl) fun _ => by positivity
    _ ≤ ∑ d ∈ D, (1 / 2 * (0.414 ^ N * (1 / d ^ k : ℝ)) +
          1 / 2 * (4.14 ^ N * (1 / ((q / d : ℕ) : ℝ) ^ (y + 1)))) := by
        rw [sum_filter]
        refine sum_le_sum fun d hd => ?_
        split_ifs with lt
        · exact H.term_le hd
        · simp [ball_eq_empty (div_le_one_of_le₀ (not_lt.1 lt) d.cast_nonneg)]
    _ ≤ _ := by
        grw [sum_add_distrib, H.first_terms_le (filter_subset ..), H.second_terms_le fun _ => mem_filter.1]

variable {A : Matrix (Fin k) (Fin N) (ZMod q)}

/-- A nonzero vector of `Λ_q(A)` of norm less than `b` is a representative in `d ℤ^N` of some `Aᵀ s` with `s ≠ 0`. -/
private theorem exists_mem_ball {z : Fin N → ℤ} (hs : Aᵀ *ᵥ s = fun j => (z j : ZMod q)) (hz : z ≠ 0)
    (short : ‖integerPoint z‖ < radius N q t) :
    s ≠ 0 ∧ ∃ x ∈ ball N (radius N q t / gcdWith s), Aᵀ *ᵥ s = fun j => ((gcdWith s * x j : ℤ) : ZMod q) := by
  choose x hx using gcdWith_dvd_of_eq hs
  have gcdWith_pos : (0 : ℝ) < gcdWith s := mod_cast gcdWith_pos s
  have x_ne : x ≠ 0 := fun eq => hz (funext fun j => by simp [hx, eq])
  have scaled : integerPoint z = (gcdWith s : ℝ) • integerPoint x := PiLp.ext fun i => by simp [hx]
  rw [scaled, norm_smul, norm_of_nonneg gcdWith_pos.le] at short
  refine ⟨?_, x, mem_ball.2 ⟨x_ne, (lt_div_iff₀' gcdWith_pos).2 short⟩, by simp only [hs, hx]⟩
  rintro rfl
  rw [gcdWith_zero] at short gcdWith_pos
  nlinarith [one_le_norm x_ne, H.radius_lt]

/-- If there is no such vector, then `λ₁(Λ^⊥(A)^*) ≥ b/q` and `λ_N(Λ^⊥(A)) ≤ N q/b`. -/
private theorem lam_le
    (long : ∀ s (z : Fin N → ℤ), (Aᵀ *ᵥ s = fun j => (z j : ZMod q)) → z ≠ 0 → radius N q t ≤ ‖integerPoint z‖) :
    successiveMinimum (kernelLattice A) N ≤ 20 * √N * t := by
  have := H.sqrt_pos
  have q_pos : (0 : ℝ) < q := mod_cast NeZero.pos q
  have lattice : IsDiscreteLattice (kernelLattice A) := Euclid.isLat_relationLattice A.col
  have rank_pos : 1 ≤ latticeRank (kernelLattice A) := (le_trans (by norm_num) H.rank).trans_eq (rk_qperp A).symm
  have dual_ne : dual (kernelLattice A) ≠ ⊥ := lattice.isLat_dual.one_le_rk_iff.1 (lattice.rk_dual ▸ rank_pos)
  have le_dual : radius N q t / q ≤ successiveMinimum (dual (kernelLattice A)) 1 := by
    refine (le_lam_one_iff lattice.isLat_dual dual_ne).2 fun w hw w_ne => ?_
    obtain ⟨z, ⟨s, hs⟩, coords⟩ := mem_qspan.1 (mem_dual_qperp.1 hw)
    have scaled : (q : ℝ) • w = integerPoint z := PiLp.ext coords
    have z_ne : z ≠ 0 := by
      rintro rfl
      exact smul_ne_zero q_pos.ne' w_ne (scaled.trans (PiLp.ext fun i => by simp))
    rw [div_le_iff₀' q_pos, ← norm_of_nonneg q_pos.le, ← norm_smul, scaled]
    exact long s z hs z_ne
  have transference : successiveMinimum (kernelLattice A) N * successiveMinimum (dual (kernelLattice A)) 1 ≤ N := by
    simpa only [rk_qperp, mul_comm] using (minkowski_transference lattice rank_pos).2.2
  calc successiveMinimum (kernelLattice A) N ≤ N * q / radius N q t := by
        logs [(div_pos H.radius_pos q_pos).trans_le le_dual]
    _ = 20 * √N * t := by logs [radius, H.root_pos, H.rank]

end Sizes

/-- PAPER. P03 Lemma 19.1; `q ≥ 2` follows from `root`. -/
public theorem relations {q : ℕ} [NeZero q] (hN : 16 ≤ N) (hk : 1 ≤ k) (hk' : k ≤ (3 / 4 : ℝ) * N)
    (root : 2 ^ 8 * √N ≤ q ^ (k / N : ℝ)) (lg : logb 2 q ≤ 2 ^ N) :
    1 - 2 ^ (2 - N / 4 : ℝ) ≤ (uniformLaw (Matrix (Fin k) (Fin N) (ZMod q))).prob {A | Generic A} := by
  have dim_le : 4 * k ≤ 3 * N := mod_cast (by linarith : (4 * k : ℝ) ≤ 3 * N)
  have N_pos : (0 : ℝ) < N := mod_cast (by omega : 0 < N)
  have H : Sizes N k q (N - k - 1) (q ^ (k / N : ℝ)) :=
    { rank := hN, dim := hk, gap := by omega, quarter := by omega, le_root := root
      root_pow := by logs
      log_le := (log_le_logb (mod_cast NeZero.one_le)).trans lg }
  have total : (2 : ℝ) ^ (2 - N / 4 : ℝ) = 2 ^ (1 - N / 4 : ℝ) + (2 ^ (-N / 4 : ℝ) + 2 ^ (-N / 4 : ℝ)) := by
    rw [show (2 - N / 4 : ℝ) = 2 + -N / 4 by ring, show (1 - N / 4 : ℝ) = 1 + -N / 4 by ring, rpow_add two_pos,
      rpow_add two_pos]
    norm_num
    ring
  rw [sub_le_comm, ← PMF.pr_compl, total]
  refine le_trans ?_ ((PMF.pr_union_le ..).trans (add_le_add H.pr_not_injective H.pr_short))
  refine PMF.pr_mono _ fun A not_generic => by_contra fun neither => not_generic ?_
  obtain ⟨injective, long⟩ := not_or.1 neither
  refine ⟨(injective_iff_map_eq_zero Aᵀ.mulVecLin).2 fun s eq => by_contra fun s_ne => injective ⟨s, s_ne, eq⟩, ?_⟩
  exact H.lam_le fun s z hs z_ne => not_lt.1 fun short => long ⟨s, H.exists_mem_ball hs z_ne short⟩

end QL.P03
