/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.End.Text
public import QL.P04.End.ModuliCheck
import QL.P04.End.Main
import QL.P04.End.Maps
import QL.Run.Texts.Repeat
import QL.Close.Party.Bridge
import QL.Prob.Test.Solvers
import QL.Close.Short.ToPoly
public import QL.Close.Words.Classical

/-! # Paper 4, Section 8.2: polynomial moduli -/

public section

namespace QL.P04.End

open Real Common MeasureTheory
open Euclid (successiveMinimum)

/-! ## Proof of Corollary 8.3: the numbers -/

namespace Moduli

/-- An exponent `e` with `k, m, 8m, 1/α ≤ n^e`: the number `c` of Theorem 1.2. -/
@[expose] def expo (c c' c₀ : ℕ) : ℕ := c₀ + c + 8 * c' + 4

/-- The rank from which on Corollary 8.3 is proved («for all sufficiently large `n`»). -/
@[expose] def start (c c' c₀ : ℕ) : ℕ := max (2 ^ 14) ((4 * expo c c' c₀) ^ 2)

/-- The number `C` of Corollary 8.3: that of Theorem 1.2 times the constant of `factor_growing` for `K = 18 c₀`. -/
@[expose] def const (c c' c₀ : ℕ) : ℕ :=
  10 ^ 4 * Numbers.cMain (expo c c' c₀) ^ 2 * (8 * c₀ ^ 3 * (18 * c₀) * (3 * 3 ^ 24) ^ (1 + c) * (3 ^ 24) ^ 2)

variable {c c' c₀ : ℕ} (y : Moduli c c' c₀)

private theorem b_pos : (0 : ℝ) < y.b := sqrt_pos.1 y.sqrt_b_pos

private theorem m_le : y.m ≤ y.n ^ c' := mod_cast y.range.m_le

private theorem α_eq : y.num.α = √y.b / √(20 * dim c₀ y.n) := by
  simp only [Numbers.α, num]
  push_cast
  exact sqrt_div' _ (by positivity)

/-- `10 n' α² = β²/2` -/
private theorem rate_sq : (√(10 * dim c₀ y.n) * y.num.α) ^ 2 = y.b / 2 := by
  rw [α_eq]
  logs [y.b_pos]

/-- `β² q'² ≥ 4 n n'` -/
private theorem le_b_mul : 4 * (y.n * dim c₀ y.n : ℝ) ≤ y.b * y.q ^ 2 := by logs [y.range.le_q, y.b_pos]

private theorem pow_le {i j : ℕ} (le : i ≤ j) : y.n ^ i ≤ y.n ^ j := Nat.pow_le_pow_right y.n_pos le

/-- «We may suppose that `n` is large.» -/
structure Large : Prop where
  one_le : 1 ≤ c₀
  large : 2 ^ 14 ≤ y.n
  pow : y.n ^ (4 * expo c c' c₀) ≤ 2 ^ y.n

theorem isLarge (h₀ : 1 ≤ c₀) (hn : start c c' c₀ ≤ y.n) : y.Large :=
  have ⟨large, square⟩ := max_le_iff.1 hn
  ⟨h₀, large, pow_le_two_pow (le_trans (by norm_num) large) square⟩

namespace Large

variable {y} (L : y.Large)
include L

private theorem k_pos : 1 ≤ growing c₀ y.n := one_le_growing y.four L.one_le

private theorem count_le : 8 * y.count ≤ y.n ^ expo c c' c₀ := by
  have large := L.large
  have samples : y.par.ms ≤ y.n ^ (c₀ + c + 8 * c' + 3) :=
    (Par.ms_le : _ ≤ 2 ^ 14 * (y.m * y.n ^ c') ^ 4).trans (by logs [y.m_le])
  have dimension : dim c₀ y.n ≤ y.n ^ (c₀ + c + 8 * c' + 3) :=
    (End.dim_le y.four L.one_le).trans (by logs [growing_le (c₀ := c₀) y.four])
  logs [count, expo]

private theorem inv_le {a : ℝ} (h : (y.n : ℝ) ^ (-a) ≤ √y.b) :
    1 / y.num.α ≤ 9 * growing c₀ y.n * y.n * (y.n : ℝ) ^ a := by
  have root : √(20 * dim c₀ y.n) ≤ 9 * growing c₀ y.n * y.n := by logs [End.dim_le y.four L.one_le, L.k_pos]
  logs [y.α_eq, y.n_pos, y.b_pos]

private theorem inv_le_pow : 1 / y.num.α ≤ (y.n : ℝ) ^ expo c c' c₀ := by
  logs [L.inv_le y.range.le_b, growing_le (c₀ := c₀) y.four, L.large, expo]

private theorem pow_le_half : (y.n : ℝ) ^ (2 * expo c c' c₀) ≤ 2 ^ (y.n / 2 : ℝ) :=
  pow_le_two_rpow_half (by rw [← mul_assoc]; exact L.pow)

/-- `2^(n/2) ≥ 16 m²` -/
private theorem sq_count_le : 16 * (y.count : ℝ) ^ 2 ≤ 2 ^ (y.n / 2 : ℝ) := by logs [L.count_le, L.pow_le_half, y.n_pos]

theorem basic : y.num.Basic := by
  have count_pos : 0 < y.count := NeZero.pos _
  have root : 1 ≤ √(20 * dim c₀ y.n) := one_le_sqrt.2 (by num [y.dim_pos])
  have α_pos : 0 < y.num.α := y.α_eq ▸ div_pos y.sqrt_b_pos (by linarith)
  have inv_le : 1 / y.num.α ≤ 2 ^ (y.n / 2 : ℝ) :=
    L.inv_le_pow.trans (le_trans (mod_cast y.pow_le (by omega)) L.pow_le_half)
  refine ⟨le_trans (by norm_num) y.four, L.k_pos, count_pos, Nat.mul_pos (by norm_num) count_pos, α_pos, ?_,
    modulus_of_inv_le α_pos inv_le⟩
  exact y.α_eq ▸ (div_lt_one (by linarith)).2 (y.range.b_lt.trans_le root)

theorem bounded : y.num.Bounded (expo c c' c₀) := by
  simp only [Numbers.Bounded, rpow_natCast]
  refine ⟨?_, ?_, mod_cast L.count_le, L.inv_le_pow⟩
  · exact_mod_cast (growing_le y.four).trans (y.pow_le (by unfold expo; omega))
  · exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans L.count_le

/-- `2n'(1 + 2^n) ≤ 2^(5n/4)` -/
private theorem size : 2 * dim c₀ y.n * (1 + 2 ^ y.n) ≤ (2 : ℝ) ^ (5 * y.n / 4 : ℝ) := by
  have root : 8 * (dim c₀ y.n : ℝ) ≤ 2 ^ (y.n / 4 : ℝ) := by
    logs [L.count_le, L.pow, L.large, show dim c₀ y.n ≤ y.count from Nat.le_add_right ..]
  logs

private theorem log_le : log (2 * dim c₀ y.n * (1 + 1 / (1 / 2 ^ y.n))) ≤ 0.875 * y.n := by
  rw [one_div_one_div]
  logs [L.size]

/-- The hypothesis of [BLPRS13, Corollary 3.2] for `ε = 2^(-n)`. -/
private theorem switch :
    y.b / 2 + 4 / π * log (2 * dim c₀ y.n * (1 + 1 / (1 / 2 ^ y.n))) * (dim c₀ y.n / y.q ^ 2) ≤ y.b := by
  grw [L.log_le, ← pi_gt_three, ← le_sub_iff_add_le', ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [y.le_b_mul, mul_nonneg (y.n.cast_nonneg (α := ℝ)) (dim c₀ y.n).cast_nonneg]

/-- The hypothesis of [BLPRS13, Theorem 4.1] on the noise rate. -/
private theorem smooth : BLPRS.etaBound (dim c₀ y.n) (1 / 2 ^ y.n) / y.num.q ≤ y.num.α := by
  refine (div_le_iff₀ (mod_cast NeZero.pos _)).2 (le_trans (sqrt_le_of_le_sq (by positivity) ?_) L.basic.modulus)
  grw [show y.num.n = y.n from rfl, rpow_half_sq zero_le_two, rpow_natCast,
    L.log_le, ← pi_gt_three, ← Nat.cast_le_two_pow]
  num

/-- The display in the step «The oracles». -/
private theorem display : 1 / (4 * y.count : ℝ) - 26 * (1 / 2 ^ y.n) ≤
    (3 / 4 - (0 + 14 * (1 / 2 ^ y.n) * y.count) - 1 / 2 ^ y.n) / (3 * y.count) - 41 * (1 / 2 ^ y.n) / 2 -
      ∑ p ∈ y.num.q.primeFactors, (1 / p : ℝ) ^ (y.num.k * y.num.n + 1) := by
  have count : (1 : ℝ) ≤ y.count := mod_cast L.basic.m
  have primes : ∑ p ∈ y.num.q.primeFactors, (1 / p : ℝ) ^ (y.num.k * y.num.n + 1) ≤ 1 / 2 ^ y.n * (1 / 2) := by
    rw [show y.num.q.primeFactors = {2} from Nat.primeFactors_prime_pow y.n_pos.ne' Nat.prime_two, Finset.sum_singleton,
      ← one_div_pow, ← pow_succ]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.le_mul_of_pos_left _ L.k_pos))
  have small : (1 : ℝ) / 2 ^ y.n / (3 * y.count) ≤ 1 / 2 ^ y.n / 3 := by gcongr; linarith
  have split : (3 / 4 - (0 + 14 * (1 / 2 ^ y.n) * y.count) - 1 / 2 ^ y.n : ℝ) / (3 * y.count) =
      1 / (4 * y.count) - 14 / 3 * (1 / 2 ^ y.n) - 1 / 2 ^ y.n / (3 * y.count) := by
    field
  linarith

/-- `1/(4m) - 26 · 2^(-n) - m 2^(-n/2) ≥ 1/(8m) + 2 · 2^(-n)` -/
private theorem adv : 1 / (y.num.p : ℝ) ≤
    1 / (4 * y.count) - 26 * (1 / 2 ^ y.n) - y.count * (1 / 2 ^ (y.n / 2 : ℝ)) - 2 * (1 / 2 ^ y.n) := by
  have count : (1 : ℝ) ≤ y.count := mod_cast L.basic.m
  have two : 2 ≤ y.count := le_add_right (le_trans (by omega) (Nat.mul_le_mul (Nat.le_add_left 3 _) y.four))
  have whole : (1 : ℝ) / 2 ^ y.n ≤ 1 / 2048 * (1 / y.count) := by logs [L.sq_count_le]
  have half : y.count * (1 / 2 ^ (y.n / 2 : ℝ)) ≤ 1 / 16 * (1 / y.count : ℝ) := by logs [L.sq_count_le]
  rw [show (y.num.p : ℝ) = 8 * y.count from Nat.cast_mul .., ← one_div_mul_one_div, ← one_div_mul_one_div 4]
  linarith [one_div_pos.2 (zero_lt_one.trans_le count)]

/-- The approximation factor, for `β ≥ n^(-a)`. -/
private theorem factor_le {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ c) (h : (y.n : ℝ) ^ (-a) ≤ √y.b) :
    (10 ^ 4 * Numbers.cMain (expo c c' c₀) ^ 2 : ℕ) * √y.num.n *
        y.num.factor (log y.num.n + √(y.num.k * log (log y.num.n))) ≤
      const c c' c₀ * y.n * log y.n ^ (3 / 2 + (1 + a) / c₀ : ℝ) := by
  have inv_le : 1 / y.num.α ≤ 18 * c₀ * (y.n : ℝ) ^ (1 + a) * log y.n ^ 1 := by
    logs [L.inv_le h, growing_le_log (c₀ := c₀) y.four, y.n_pos]
  have factor := factor_growing y.four L.one_le false L.basic.pos (by linarith) (by num [L.one_le]) inv_le
  simp only [lnLead, Bool.cond_false] at factor
  grw [rpow_le_pow (n := 1 + c) (by norm_num) (by num)] at factor
  rw [mul_assoc, const, Nat.cast_mul _ (_ * _), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (factor.trans_eq (by push_cast; ring)) (Nat.cast_nonneg _)

end Large

variable {Γ : Ctx} {y : Γ.ι → Moduli c c' c₀}

variable (Γ y) in
/-- The numbers that the oracles and the algorithm of Theorem 1.2 read. -/
private structure Known : Prop where
  par : Given Γ (fun i => (y i).par) fun i => (y i).b
  pairs : PolyU Γ fun i => (y i).num.k * (y i).num.n
  count : PolyU Γ fun i => (y i).count
  data : Poly Γ fun i => (y i).num.data

local_rules [le] Known

/-- After the test of the hypotheses, each of these numbers is computed once. -/
private theorem known (hn : PolyU Γ fun i => (y i).n) (ha : Poly Γ fun i => ((y i).q, (y i).m, (y i).b)) :
    Γ.After fun w => Known (Γ.on w) y := by
  have level : PolyU Γ fun i => growing c₀ (y i).n := ((Poly.const 2).nat_clog hn.toPoly).un_log (hn.un_pow c₀).toPoly
  have hp : PolyU Γ fun i => (y i).par.p := hn.un_pow c'
  have hm : PolyU Γ fun i => (y i).par.m := .of_bd ha.snd.fst (hp.bd.of_le fun i => (y i).m_le)
  refine .next (level.mk (hp.mk hm)) fun u down₁ first => ?_
  have hp : PolyU (Γ.on u) fun i => (y i).par.p := first.snd.fst
  have hm : PolyU (Γ.on u) fun i => (y i).par.m := first.snd.snd
  have lists : PolyU (Γ.on u) fun i => (y i).par.rs := by poly [Par.rs, Par.cs]
  have levels : PolyU (Γ.on u) fun i => (y i).par.k := (first.fst.un_mul (hn.le down₁)).un_add (.un_const 3)
  refine .next (lists.mk levels) fun v down₂ second => ?_
  have par : Given (Γ.on v) (fun i => (y i).par) fun i => (y i).b :=
    have ha := ha.le (down₂.trans down₁)
    ⟨second.snd, hm.le down₂, hp.le down₂, hn.le (down₂.trans down₁), ha.fst, ha.snd.snd,
      fun i => (sq_sqrt (y i).b_pos.le).symm, second.fst⟩
  have level : PolyU (Γ.on v) fun i => growing c₀ (y i).n := first.fst.le down₂
  have rank : PolyU (Γ.on v) fun i => (y i).n := par.n
  have dimension : PolyU (Γ.on v) fun i => dim c₀ (y i).n := par.k.un_mul rank
  have samples : PolyU (Γ.on v) fun i => (y i).par.ms := by poly [Par.ms, par.cs, par.rs, par.m]
  have both : Poly (Γ.on v) fun i => (UnaryNumber.mk (dim c₀ (y i).n), UnaryNumber.mk (y i).count) :=
    dimension.share fun dimension => dimension.mk (Poly.un_add dimension samples.weaken)
  refine .next both fun w down₃ third => ?_
  have dimension : PolyU (Γ.on w) fun i => dim c₀ (y i).n := third.fst
  have count : PolyU (Γ.on w) fun i => (y i).count := third.snd
  have data : Poly (Γ.on w) fun i =>
      ((y i).n, 2 ^ (y i).n, growing c₀ (y i).n, (y i).count, 8 * (y i).count, (y i).b / (20 * dim c₀ (y i).n)) := by
    poly [rank.le down₃, level.le down₃, par.sqr.le down₃]
  refine .next (data.mk ((level.un_mul rank).le down₃)) fun w' down₄ last => .now ?_
  exact ⟨par.le (down₄.trans down₃), last.snd, count.le down₄, last.fst⟩

end Moduli

/-! ## Proof of Corollary 8.3: the oracles `O_i` and `Ô_i` -/

/-- Secrets in `{0, 1}^n` have norm at most `√n`. -/
private theorem pr_binSecret (n : ℕ) : (BLPRS.binSecret n).prob {s | √((n : ℚ) : ℝ) ^ 2 < (s ⬝ᵥ s : ℤ)} ≤ 0 := by
  rw [BLPRS.binSecret_eq, PMF.pr_map, sq_sqrt (by positivity)]
  refine (PMF.pr_eq_zero fun z _ (long : ((n : ℚ) : ℝ) < _) => long.not_ge ?_).le
  exact_mod_cast BLPRS.binVec_dot_self_le z

/-- Step 1 turns uniform samples into uniform samples, and LWE samples nearly into samples with continuous errors. -/
private theorem adv_sub_le {k m q : ℕ} [NeZero q] {T : (Fin m → Common.Pair k q) → ℝ} (hT : IsAcceptanceFunction T)
    {O : RandomFunction (Samples (ZMod q) (ZMod q) m k) fun _ => Bool} {α δ : ℝ} (hα : 0 < α)
    (h : ∀ x, |(O x).real (some true) - ∫ z, T z ∂blur x| ≤ δ) :
    BLPRS.adv T (BLPRS.lweLaw m q (BLPRS.anySecret k q) fun _ => α) (BLPRS.unifLaw k m q) - m * (1 / (α * q)) - 2 * δ ≤
      |O.signedAdvantage (lweRounded k m q α) (uniformLaw _)| := by
  have near (ν) : |O.accepts ν - ∫ z, T z ∂ν.mix blur| ≤ δ := by
    rw [RandomFunction.accepts_eq_ex, hT.integral_mix]
    exact PMF.abs_ex_sub_ex_le fun x _ => h x
  have blurred := BLPRS.adv_le_adv_add hT (μ := BLPRS.lweLaw m q (BLPRS.anySecret k q) fun _ => α)
    (μ' := (lweRounded k m q α).mix blur) (ν := BLPRS.unifLaw k m q) (ν' := (uniformLaw _).mix blur)
  have oracle : BLPRS.adv T ((lweRounded k m q α).mix blur) ((uniformLaw _).mix blur) ≤
      |O.signedAdvantage (lweRounded k m q α) (uniformLaw _)| + 2 * δ := by
    rw [BLPRS.adv, RandomFunction.signedAdvantage]
    num [near (lweRounded k m q α), near (uniformLaw _)]
  rw [mix_blur_uniformLaw] at blurred oracle
  linarith [tv_mix_blur (k := k) (m := m) (q := q) hα, (BLPRS.unifLaw k m q).tv_self]

namespace Moduli

variable {c c' c₀ : ℕ} {y : Moduli c c' c₀}

open Classical in
/-- The law of the answer of `O_i`, when the queries of the distinguisher have been formed. -/
private noncomputable def verdict (𝒪 : RandomFunction y.par.Asked fun _ => Bool) :
    Option (y.par.Call → y.par.Query) → PMF (Option Bool)
  | none => .pure (some false)
  | some Q => (Par.answers 𝒪 Q).map fun β => some (decide (y.par.Accepts β))

private theorem real_bind_verdict (𝒪 : RandomFunction y.par.Asked fun _ => Bool)
    (μ : PMF (Option (y.par.Call → y.par.Query))) :
    (μ.bind (verdict 𝒪)).real (some true) = μ.expectation (Par.accepting 𝒪) := by
  rw [PMF.real_bind]
  refine PMF.ex_congr fun o _ => ?_
  cases o
  · simp [verdict, Par.accepting, PMF.real]
  · simp [verdict, Par.accepting, ← PMF.pr_singleton, PMF.pr_map, Set.preimage]

private theorem Large.a_pos (L : y.Large) : 0 < y.num.a := Rat.cast_pos.1 (sqrt_pos.1 L.basic.pos)

/-- The widths that occur on `ℤ` are at least `1`. -/
private theorem wide_lists (L : y.Large) {ans} (i) (x : y.num.Asked) :
    (y.par.lists y.dim_le y.places_le y.num.a y.b i x).Asks ans (Sum.elim ⊤ (·.1.Above 1)) := by
  refine Par.wide_lists y.places_le y.dim_le i x L.a_pos ?_ ?_
  · rw [L.basic.sq, ← mul_pow, mul_comm]
    exact one_le_pow₀ ((one_le_rpow one_le_two (by positivity)).trans L.basic.modulus)
  · change 1 ≤ (y.q : ℝ) ^ 2 * (y.b / (4 * dim c₀ y.n) : ℚ)
    logs [y.le_b_mul, y.n_pos]

variable (L : y.Large) {𝒪 : RandomFunction y.par.Asked fun _ => Bool}
  (h : (y.n : ℝ) ^ (-c' : ℝ) ≤ |𝒪.signedAdvantage (lweRounded (dim c₀ y.n) y.m y.q √y.b) (uniformLaw _)|)
include L h

variable (y 𝒪) in
/-- Steps 3 and 4 of the oracles. -/
private noncomputable abbrev switched : (Fin y.count → Common.Pair (dim c₀ y.n) y.num.q) → ℝ :=
  BLPRS.after (y.par.switch y.b y.count y.num.q) (y.par.test (y.par.oracle 𝒪) (y.par.first y.places_le))

/-- The step «The oracles»: the distinguisher, then [BLPRS13, Corollary 3.2] and [BLPRS13, Theorem 4.1]. -/
private theorem exists_adv_switched : ∃ i, 1 / (4 * y.count : ℝ) - 26 * (1 / 2 ^ y.n) ≤
    BLPRS.adv (BLPRS.afterRed y.dim_le y.num.α i (y.switched 𝒪))
      (BLPRS.lweLaw y.count y.num.q (BLPRS.anySecret (y.num.k * y.num.n) y.num.q) fun _ => y.num.α)
      (BLPRS.unifLaw _ y.count y.num.q) := by
  have dim_pos : (0 : ℝ) < dim c₀ y.n := mod_cast y.dim_pos
  have b_pos := y.b_pos
  have ε_pos : (0 : ℝ) < 1 / 2 ^ y.n := by positivity
  have ε_lt : (1 : ℝ) / 2 ^ y.n < 1 / 2 := by logs [y.four]
  have good : y.par.Good (y.par.oracle 𝒪) := by
    rw [Par.Good, adv_oracle]
    exact le_trans (by simp [par, rpow_neg]) h
  have distinguisher := Par.wins_test (idx := y.par.first y.places_le)
    ((Fin.castLE_injective _).comp (Enumeration.equiv _).symm.injective) good (BLPRS.binSecret _)
  have switch : BLPRS.Wins (y.switched 𝒪) (BLPRS.binSecret _) (√(10 * dim c₀ y.n) * y.num.α)
      (3 / 4 - (0 + 14 * (1 / 2 ^ y.n) * y.count)) := by
    have r_pos : (0 : ℝ) < (y.b / (4 * dim c₀ y.n) : ℚ) := by num
    have B_pos : (0 : ℝ) < (dim c₀ y.n : ℚ) := mod_cast dim_pos
    have rate : √y.b ^ 2 = (√(10 * dim c₀ y.n) * y.num.α) ^ 2 +
        2 * (√(y.b / (4 * dim c₀ y.n) : ℚ) * √(dim c₀ y.n : ℚ)) ^ 2 := by
      rw [rate_sq, mul_pow, sq_sqrt r_pos.le, sq_sqrt B_pos.le, sq_sqrt b_pos.le]
      push_cast
      field
    have width := (BLPRS.printed_iff_le_width (w := (y.q : ℝ)⁻¹) ε_pos y.dim_pos (sqrt_nonneg _) (sqrt_pos.2 B_pos)
      rate).1 <| by
        rw [rate_sq, inv_mul_eq_div, div_pow, sq_sqrt B_pos.le, sq_sqrt b_pos.le]
        simpa using L.switch
    rw [abs_of_nonneg (by positivity)] at width
    exact BLPRS.wins_switchAll ε_pos ε_lt y.dim_pos y.range.q_le (sqrt_nonneg _) y.sqrt_b_pos (pr_binSecret _) width
      rate.ge Par.isAccept_test distinguisher
  have binary : ((y.num.k * y.num.n : ℕ) + 1) * logb 2 y.num.q + 2 * logb 2 (1 / (1 / 2 ^ y.n)) ≤ dim c₀ y.n := by
    simp only [num, dim, one_div_one_div, logb_cast_two_pow, logb_two_pow]
    push_cast
    linarith
  exact (BLPRS.exists_adv_of_wins y.dim_le ε_pos ε_lt ε_pos binary L.smooth
    (Par.isAccept_test.after (BLPRS.isRandom_switchAll ..)) switch).imp fun _ => L.display.trans

/-- The step «The oracles»: the queries have laws `μ₀`; with laws within `δ` of these, one
of the three oracles has advantage at least `1/(4m) - 26 · 2^(-n) - m 2^(-n/2) - 2δ`. -/
private theorem exists_adv : ∃ μ₀ : Fin 3 → y.num.Asked → PMF (Option (y.par.Call → y.par.Query)),
    (∀ i x, (y.par.lists y.dim_le y.places_le y.num.a y.b i x).Dist (askLaws realBd realSpec) (μ₀ i x)) ∧
    ∀ (μ : Fin 3 → y.num.Asked → PMF (Option (y.par.Call → y.par.Query))) (δ : ℝ),
      (∀ i x, (μ i x).totalVariation (μ₀ i x) ≤ δ) →
      ∃ i, 1 / (4 * y.count) - 26 * (1 / 2 ^ y.n) - y.count * (1 / 2 ^ (y.n / 2 : ℝ)) - 2 * δ ≤
        |RandomFunction.signedAdvantage (show y.num.Test from fun x => (μ i x).bind (verdict 𝒪))
          (lweRounded (y.num.k * y.num.n) y.num.m y.num.q y.num.α) (uniformLaw _)| := by
  choose μ₀ dist accepting using fun i (x : y.num.Asked) =>
    Par.dist_lists y.places_le y.dim_le i x L.a_pos (sq_sqrt y.b_pos.le).symm
  refine ⟨μ₀, dist, fun μ δ close => (exists_adv_switched L h).imp fun i adv => ?_⟩
  have test : IsAcceptanceFunction (BLPRS.afterRed (k := y.num.k * y.num.n) y.dim_le y.num.α i (y.switched 𝒪)) :=
    BLPRS.isAccept_afterRed _ _ _ (Par.isAccept_test.after (BLPRS.isRandom_switchAll ..))
  have blurring : y.count * (1 / (y.num.α * y.num.q)) ≤ y.count * (1 / 2 ^ (y.n / 2 : ℝ)) := by
    gcongr
    exact L.basic.modulus
  refine le_trans (by gcongr) (adv_sub_le test L.basic.pos fun x => ?_)
  calc _ = |((μ i x).bind (verdict 𝒪)).prob {some true} - ((μ₀ i x).bind (verdict 𝒪)).prob {some true}| := by
        simp only [PMF.pr_singleton, real_bind_verdict, accepting i x 𝒪]
        rfl
    _ ≤ (μ i x).totalVariation (μ₀ i x) := (PMF.abs_pr_sub_le_tv ..).trans (PMF.tv_bind_left ..)
    _ ≤ δ := close i x

/-- The step «Rational approximations»: one of the three oracles has advantage at least `1/(8m)`. -/
theorem answer_dist : ∃ O : Fin 3 → y.num.Test,
    (∀ i x, (y.answer i x).Dist (askLaws (fun _ => 8) 𝒪.spec) (O i x)) ∧ ∃ i, y.num.Good (O i) := by
  obtain ⟨μ₀, exact, adv⟩ := exists_adv L h
  choose μ rational close using fun i (x : y.num.Asked) =>
    exists_dist_withBits (T := y.n + (2 * Enumeration.card y.par.Call + 9)) (by omega) (exact i x) (wide_lists L i x)
      (Par.asks_lists _ _ _ _ _ _) (Par.events_lists ..)
  have error (E : ℕ) : E * (1 / 2 ^ (y.n + E) : ℝ) ≤ 1 / 2 ^ y.n := by
    grw [Nat.cast_le_two_pow E]
    exact le_of_eq (by field_simp; ring)
  refine ⟨fun i x => (μ i x).bind (verdict 𝒪), fun i x => ((rational i x).coined fair_ask).bind ?_,
    (adv μ _ fun i x => (close i x).trans (error _)).imp fun _ => L.adv.trans⟩
  rintro (_ | Q) -
  · exact .pure _
  · rw [askLaws_spec_eq_add, 𝒪.clip_bool fun _ => by norm_num]
    exact ((dist_judge 𝒪 Q).inr.map some).congr (PMF.map_comp ..)

omit L h

variable {Γ : Ctx} {y : Γ.ι → Moduli c c' c₀}

private theorem brisk_answer {j : Γ.ι → Fin 3} {x : ∀ i, (y i).num.Asked} (h : Known Γ y) (hj : Poly Γ j)
    (hx : Poly Γ x) : Brisk Γ (fun _ => askAns fun _ => 8) fun i => (y i).answer (j i) (x i) := by
  have given := h.par
  have calls : PolyEnum Γ fun i => (y i).par.Call := by poly [given.cs, given.rs]
  have events := ((Poly.un_const 2).un_mul calls.enumCard).un_add (.un_const 9)
  have precision := given.n.un_add events
  obtain ⟨-, modulus, -, -, -, rate⟩ := Numbers.poly_of_data h.data
  have lists := feas_lists (q := fun i => (y i).num.q) (a := fun i => (y i).num.a) (h' := fun i => (y i).dim_le)
    (h := fun i => (y i).places_le) given h.pairs h.count modulus rate hj hx
  refine .step_share precision.toPoly fun recorded => ?_
  have rational := brisk_withBits (lists.brisk ⟨_, events.bd, fun i => Par.events_lists ..⟩).weaken
    (fun p => Par.asks_lists _ _ _ _ _ _) (.of_bd recorded precision.bd.weaken)
  refine .bind (rational.coined quick_ask) ?_
  poly

end Moduli

/-! ## Proof of Corollary 8.3: the step «The algorithm» -/

section
variable {S : Interface} [HasCoins S] {x : Numbers} {h : x.Basic} {B : RatMatrix x.n x.n} {d : ℚ}
  {s : Fin 3 → x.Asked → Alg S (Option Bool)} {L : Laws S} {𝒪 : Fin 3 → x.Test}

/-- The numbers at the end of the proof of Corollary 8.3. -/
private theorem majority_error : exp (-41 / 18) < 1 / 9 := by interval

/-- A majority of 41 independent runs. -/
private theorem prob_majority (fair : Fair L) (law : ∀ i y, (s i y).Dist L (𝒪 i y)) (i) {b : Bool}
    (errs : (mainText false x h B d).prob (askLaws (fun _ => 8) (RandomFunction.spec (𝒪 i))) (· ≠ b) ≤
      .ofReal (1 - 2 / 3)) :
    (Alg.majority 41 (((mainText false x h B d).via (fun _ => 8) (s i)).bind fun b => .pure (some b))).prob L
      (· ≠ some b) ≤ .ofReal (exp (-41 / 18)) :=
  Alg.prob_majority_third (((prob_via_le fair (law i) b).trans errs).trans_eq (by norm_num))

/-- The algorithm errs with probability at most `3 exp (-41/18)`, in the second case if one of the three oracles has
advantage at least `1/p`. -/
theorem voteText_prob {c : ℕ} (bounded : x.Bounded c) (hB : HasIndependentColumns B) (hd : 0 < d) (fair : Fair L)
    (law : ∀ i y, (s i y).Dist L (𝒪 i y)) :
    (successiveMinimum (latticeOf B) 1 ≤ d → (voteText x h B d s).prob L (· ≠ some true) ≤
      .ofReal (3 * exp (-41 / 18))) ∧
    ((10 ^ 4 * Numbers.cMain c ^ 2 : ℕ) * √x.n * x.factor (log x.n + √(x.k * log (log x.n))) * d <
      successiveMinimum (latticeOf B) 1 →
      (∃ i, x.Good (𝒪 i)) → (voteText x h B d s).prob L (· ≠ some false) ≤ .ofReal (3 * exp (-41 / 18))) := by
  have votes (A : Option Bool → Prop) : (voteText x h B d s).prob L A = Alg.prob L (Alg.tab _)
      fun o : Fin 3 → Option Bool => A (some (decide (∀ i, o i = some true))) := rfl
  have three : ∑ _ : Fin 3, ENNReal.ofReal (exp (-41 / 18)) = .ofReal (3 * exp (-41 / 18)) := by simp
  refine ⟨fun near => ?_, fun far ⟨i, good⟩ => ?_⟩ <;> rw [votes, ← three]
  · simpa using Alg.prob_tab (P := fun _ o => o = some true) fun i =>
      prob_majority fair law i ((decider_main c false).accepts h bounded (𝒪 i) hB hd near)
  refine (Alg.prob_mono fun o _ wrong rejects => wrong ?_).trans
    (Alg.prob_tab (P := fun j o => j = i → o = some false) fun j => ?_)
  · obtain rfl | ne := eq_or_ne j i
    · simpa using prob_majority fair law j ((decider_main c false).rejects h bounded hB hd far good)
    · exact (Alg.prob_eq_zero fun _ _ => by simp [ne]).trans_le zero_le
  · simpa using ⟨i, by simp [rejects i rfl]⟩

end

theorem feas_voteText {Γ : Ctx} {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, HasCoins (S i)]
    {ans : ∀ i, AllowedAnswers (S i)}
    {x : Γ.ι → Numbers} {h : ∀ i, (x i).Basic} {B : ∀ i, RatMatrix (x i).n (x i).n} {d : Γ.ι → ℚ}
    {s : ∀ i, Fin 3 → (x i).Asked → Alg (S i) (Option Bool)}
    (ht : Feas Γ (fun _ => askAns fun _ => 8) fun i => mainText false (x i) (h i) (B i) (d i))
    (hc : QuickCoins Γ ans) (hs : Feas ((Γ.all fun _ => Fin 3).all fun p => (x p.1).Asked) (fun p => ans p.1.1)
      fun p => s p.1.1 p.1.2.1 p.2.1) : Feas Γ ans fun i => voteText (x i) (h i) (B i) (d i) (s i) := by
  have runs := (ht.weaken (α := fun _ => Fin 3) (P := fun _ _ => True)).via_ask
    (ans := fun p : (Γ.all fun _ => Fin 3).ι => ans p.1) (s := fun p => s p.1 p.2.1)
    (hc.le Ctx.Le.refl.ext.all) (.un_const 8) (by poly)
  poly [voteText]

end QL.P04.End

namespace QL.P04

open Real End Common

variable {c c' c₀ : ℕ} {a a' : ℝ}

private theorem brisk_votes {Γ : Ctx} {y : Γ.ι → Moduli c c' c₀} (L : ∀ i, (y i).Large)
    {z : ∀ i, RatMatrix (y i).n (y i).n × ℚ} (hn : PolyU Γ fun i => (y i).n)
    (ha : Poly Γ fun i => ((y i).q, (y i).m, (y i).b)) (hz : Poly Γ z)
    (ok : ∀ i, HasIndependentColumns (z i).1 ∧ 0 < (z i).2) :
    Brisk Γ (fun _ => askAns fun _ => 8) fun i => voteText (y i).num (L i).basic (z i).1 (z i).2 (y i).answer := by
  have time (i) : (y i).n * log (y i).n ^ growing c₀ (y i).n ≤ ((y i).n ^ (c₀ + 1) : ℕ) := by
    grw [log_pow_growing_le (y i).four, Nat.cast_pow, pow_succ']
  obtain ⟨w, prepared, down, known⟩ := Moduli.known hn ha
  have main := (decider_main _ false).time (Γ := Γ.on w) (fun i => (L i).basic) (fun i => (L i).bounded)
    (hn.bd.pow (c₀ + 1)) time known.data (hz.le down).fst (hz.le down).snd (fun i => (ok i).1) fun i => (ok i).2
  have answers := Moduli.brisk_answer (Γ := ((Γ.on w).all fun _ => Fin 3).all fun p => (y p.1).num.Asked)
    (known.le Ctx.Le.refl.ext.ext) Poly.var.weaken .var
  exact .le (feas_voteText (Γ := Γ.on w) (s := fun i => (y i).answer) main quick_ask answers) prepared

private theorem voteText_wins {y : Moduli c c' c₀} (L : y.Large) (pos : 0 < a) (hc : a ≤ c)
    (noise : (y.n : ℝ) ^ (-a) ≤ √y.b) {𝒪 : RandomFunction y.par.Asked fun _ => Bool}
    (adv : (y.n : ℝ) ^ (-c' : ℝ) ≤ |𝒪.signedAdvantage (lweRounded (dim c₀ y.n) y.m y.q √y.b) (uniformLaw _)|)
    {z : RatMatrix y.n y.n × ℚ}
    (hB : HasIndependentColumns z.1) (hd : 0 < z.2) {μ}
    (hμ : Alg.Below (voteText y.num L.basic z.1 z.2 y.answer) (askLaws (fun _ => 8) 𝒪.spec) μ) :
    GapAnswered (Moduli.const c c' c₀ * y.n * log y.n ^ (3 / 2 + (1 + a) / c₀ : ℝ)) z μ := by
  obtain ⟨O, law, good⟩ := Moduli.answer_dist L adv
  obtain ⟨accepts, rejects⟩ := voteText_prob (h := L.basic) L.bounded hB hd fair_ask law
  have third : ENNReal.ofReal (3 * exp (-41 / 18)) ≤ .ofReal (1 - 2 / 3) :=
    ENNReal.ofReal_le_ofReal (by linarith [majority_error])
  exact (gapAnswered (fun near => (accepts near).trans third) (fun far => (rejects far good).trans third) hμ).mono
    (L.factor_le pos.le hc noise) hd

variable (c c' c₀) (h₀ : 1 ≤ c₀) {U : Crypto.Prog Empty Empty} {s : ℕ} {q m : ℕ → ℕ} {b : ℕ → ℚ}

/-- «For all sufficiently large `n`»: the rank is large and the conditions hold for the integers `c` and `c'`. -/
private def InRange (n q m : ℕ) (b : ℚ) : Prop := Moduli.start c c' c₀ ≤ n ∧ Admissible c c' c₀ n q m b

/-- The same in rational numbers. -/
private theorem inRange_iff {n q m : ℕ} {b : ℚ} : InRange c c' c₀ n q m b ↔ Moduli.start c c' c₀ ≤ n ∧ q ≤ 2 ^ n ∧
    1 ≤ m ∧ m ≤ n ^ c' ∧ 1 ≤ (n ^ c : ℕ) ^ 2 * b ∧ b < 1 ∧ (4 * (n * dim c₀ n) : ℕ) ≤ b * q ^ 2 := by
  refine and_congr_right fun large => ?_
  have rank : (0 : ℝ) < n := mod_cast lt_of_lt_of_le (by norm_num) ((le_max_left ..).trans large)
  have noise : (n : ℝ) ^ (-c : ℝ) ≤ √b ↔ 1 ≤ (n ^ c : ℕ) ^ 2 * b := by
    rw [le_sqrt' (by positivity), rpow_neg rank.le, rpow_natCast, inv_pow, inv_le_iff_one_le_mul₀' (by positivity)]
    norm_cast
  have below : √b < 1 ↔ b < 1 := by rw [sqrt_lt' one_pos, one_pow]; norm_cast
  have modulus (hb : (0 : ℝ) ≤ b) : 2 * √(n * dim c₀ n) ≤ √b * q ↔ (4 * (n * dim c₀ n) : ℕ) ≤ b * q ^ 2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hb]
    norm_cast
  have nonneg (h : (n : ℝ) ^ (-c : ℝ) ≤ √b) : (0 : ℝ) ≤ b := (sqrt_pos.1 (lt_of_lt_of_le (by positivity) h)).le
  exact ⟨fun h =>
      ⟨h.q_le, h.one_le_m, mod_cast h.m_le, noise.1 h.le_b, below.1 h.b_lt, (modulus (nonneg h.le_b)).1 h.le_q⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ =>
      ⟨h₁, h₂, mod_cast h₃, noise.2 h₄, below.2 h₅, (modulus (nonneg (noise.2 h₄))).2 h₆⟩⟩

private theorem poly_inRange {Γ : Ctx} {n q m : Γ.ι → ℕ} {b : Γ.ι → ℚ} (hn : PolyU Γ n) (hq : Poly Γ q) (hm : Poly Γ m)
    (hb : Poly Γ b) : Poly Γ fun i => InRange c c' c₀ (n i) (q i) (m i) (b i) := by poly [inRange_iff, dim, growing]

variable {c c' c₀} in
private abbrev InRange.numbers {n q m : ℕ} {b : ℚ} (h : InRange c c' c₀ n q m b) : Moduli c c' c₀ :=
  ⟨n, q, m, b, le_trans (le_max_of_le_left (by norm_num)) h.1, h.2⟩

open Classical in
/-- The algorithm in all ranks: there is no output where the numbers do not fit. -/
private noncomputable def inAllRanks (n q m : ℕ) (b : ℚ) (z : RatMatrix n n × ℚ) :
    Alg (Ask (Samples (ZMod q) (ZMod q) m (dim c₀ n)) fun _ => Bool) (Option Bool) :=
  (Alg.step [8, 3, 6] (q, m, b)).bind fun _ => if h : InRange c c' c₀ n q m b then
    voteText h.numbers.num (h.numbers.isLarge h₀ h.1).basic z.1 z.2 h.numbers.answer else .pure none

/-- The numbers `q'`, `m'`, `β²` are computed by the given program and kept. -/
private theorem fast_text (par : FPBy U s unary fun n => (q n, m n, b n)) :
    Fast Gap.ctx (fun _ _ => 8) fun i => inAllRanks c c' c₀ h₀ i.n (q i.n) (m i.n) (b i.n) i.y := by
  classical
  have rank := Gap.polyU_rank
  refine .of_brisk (P := fun _ _ => True) (.step_share (par.poly.le (Poly.le_given (x := unary) rank.un_units))
    fun numbers => .dite (poly_inRange c c' c₀ rank.weaken numbers.fst numbers.snd.fst numbers.snd.snd) ?_
      (.pure (.const none))) ⟨.un_const 8, .bool⟩
  exact brisk_votes (Γ := (Gap.ctx.ext _ _).sub _) (fun p => (InRange.numbers p.2).isLarge h₀ p.2.1) rank.weaken⁺
    numbers.weakenSub Gap.poly_input.weaken⁺ fun p => ⟨p.1.1.basis, p.1.1.pos⟩

include h₀ in
/-- P04 Corollary 8.3; the oracle machine is a function of the program for the parameters and of its exponent, the same
for all real `a`, `a'` with `⌈a⌉ = c`, `⌈a'⌉ = c'` (as `CorModuli`: `moduliProgram_spec`). Nothing is assumed. Not
vacuous: `End.moduliExist` (`c = 2`, `c' = 3`), `End.exists_no`, `RandomFunction.exists_obeys`. Range: the algorithm of
Theorem 1.2 uses its oracle only under (Large rank), which forces `n ≥ 2^35` (`Par.Ok.pow_le_n`). -/
theorem cor_moduli (pos : 0 < a) (hc : ⌈a⌉₊ = c) (hc' : ⌈a'⌉₊ = c') [∀ n, NeZero (q n)]
    (par : FPBy U s unary fun n => (q n, m n, b n)) :
    ∃ᵈ P : Made, HaltsOnBases P.oalg ∧ ∀ n ≥ Moduli.start c c' c₀, Admissible a a' c₀ n (q n) (m n) (b n) →
      (∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 →
        ∃ text, ModuliText a a' c₀ n (q n) (m n) (b n) y text ∧ P.oalg.Executes 0 y (fun _ => 8) text) ∧
      ∀ 𝒪 : RandomFunction (Samples (ZMod (q n)) (ZMod (q n)) (m n) (dim c₀ n)) fun _ => Bool,
        (n : ℝ) ^ (-a') ≤ |𝒪.signedAdvantage (lweRounded (dim c₀ n) (m n) (q n) √(b n)) (uniformLaw _)| →
        ∀ y : RatMatrix n n × ℚ, HasIndependentColumns y.1 → 0 < y.2 → P.oalg.Runs 0 y 𝒪.spec ⊤ ⊤
          (GapAnswered (Moduli.const c c' c₀ * n * log n ^ (3 / 2 + (1 + a) / c₀ : ℝ)) y) := by
  obtain ⟨P, hP⟩ := (fast_text c c' c₀ h₀ par).exists_oalg
  refine ⟨P, fun n z hB hd => (hP ⟨n, z, hB, hd⟩).halts, fun n hn h => ?_⟩
  subst hc hc'
  have wider {e : ℝ} : (n : ℝ) ^ e ≤ n ^ (⌈e⌉₊ : ℝ) ∧ (n : ℝ) ^ (-⌈e⌉₊ : ℝ) ≤ n ^ (-e) := by
    have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (le_trans (le_max_of_le_left (by norm_num)) hn)
    constructor <;> gcongr <;> exact Nat.le_ceil e
  have fits : InRange _ _ c₀ n (q n) (m n) (b n) :=
    ⟨hn, { h with m_le := h.m_le.trans wider.1, le_b := wider.2.trans h.le_b }⟩
  have L := fits.numbers.isLarge h₀ hn
  have carried z hB hd := hP ⟨n, z, hB, hd⟩
  simp only [inAllRanks, dite_eq_left fits] at carried
  refine ⟨fun z hB hd => ⟨_, ⟨_, fits.2, L.basic, rfl⟩, (carried z hB hd).executes⟩, fun 𝒪 adv z hB hd => ?_⟩
  exact (carried z hB hd).law fun _ => voteText_wins L pos (Nat.le_ceil a) h.le_b (wider.2.trans adv) hB hd

end QL.P04
