/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Gauss.Continuous.Basic
import QL.Lattice.Module.Ideals
public import QL.P01.Main.Dictionary
public import QL.P01.MLWE.Rates
public import QL.Analysis.Growth.Tactic
import QL.P01.LS15.Main
import QL.P01.SIS.Lattice
import QL.P01.MLWE.Lattice
public import QLStatement.P01.Side.Rates
import QL.Num.Logs.Basic
import QL.Analysis.Asymp.Tactic.Rules
import QL.Host.Device.Formats
public import PaperDetails.Common.GaussianMeasure

/-! # Moduli and ratios `σ/q` of Module-LWE: the abstract, Remarks 9.2 and 12.12, Sections 9.5, 9.6, 12.5 and 13.4 -/

public section

namespace QL.Text

open Real MLWE Euclid Filter MeasureTheory ProbabilityTheory
open ModuleLattices (Rows)

/-! ## Remark 9.2, the text after Corollary 12.10, and decoding (Section 9.5) -/

variable {n q d m k : ℕ} {σ B a γ₀ η α : ℝ} {E : ErrParams}

private theorem log_four_le (hq : 2 ≤ q) : 1.38 ≤ log (2 * q) := by interval

/-- PAPER. Remark 9.2 (after Theorem 9.1), first item; the Overview repeats it: the bound is less than `1` if and only
if `n > 10 B⁴ log(13 (3/2)^k log 2q)`. -/
theorem errBound_lt_one_iff (hq : 2 ≤ q) (hB : 1 ≤ B) :
    errBound n k q B < 1 ↔ 10 * B ^ 4 * log (13 * (3 / 2) ^ k * log (2 * q)) < n := by
  have := log_four_le hq
  have h : 0 < 13 * (3 / 2 : ℝ) ^ k * log (2 * q) := by positivity
  rw [errBound, ← exp_log h, ← exp_add, exp_lt_one_iff, log_exp, neg_div, add_neg_lt_iff_lt_add, zero_add,
    lt_div_iff₀' (by positivity)]

section Large

variable (h : 4 * 10 ^ 4 * (log n + 2) ^ 4 ≤ q)
include h

private theorem two_le_of_le : 2 ≤ q := by logs

private theorem two_mul_sq_le : 2 * tZero n ^ 2 ≤ √q := le_sqrt_of_sq_le (by unfold tZero; nlinarith)

/-- The largest integer `c'` with `2 t₀^c' ≤ q^(1/2)` is at least `2`. -/
private theorem exists_largest : ∃ c, 2 ≤ c ∧ 2 * tZero n ^ c ≤ √q ∧ √q < 2 * tZero n ^ (c + 1) := by
  have ht : 1 < tZero n := by unfold tZero; linarith [log_natCast_nonneg n]
  have sq_le : tZero n ^ 2 ≤ √q / 2 := by linarith [two_mul_sq_le h]
  obtain ⟨c, le, lt⟩ := exists_nat_pow_near ((one_le_pow₀ ht.le).trans sq_le) ht
  have : 2 < c + 1 := (pow_lt_pow_iff_right₀ ht).1 (sq_le.trans_lt lt)
  exact ⟨c, by omega, by linarith, by linarith⟩

end Large

/-- PAPER. Remark 9.2 (after Theorem 9.1), second item: for `m = d` the two inequalities for `q` hold if
`q ≥ 4 · 10⁴ (log n + 2)⁴` and `q ≥ 18 d σ² n`. -/
theorem hyp_self (h : 4 * 10 ^ 4 * (log n + 2) ^ 4 ≤ q) (hd : 1 ≤ d) (h₂ : 18 * d * σ ^ 2 * n ≤ q) : Hyp n q d d σ := by
  constructor
  · simpa using mul_pow_le_rpow one_le_two (two_le_of_le h) hd le_rfl (two_mul_sq_le h)
  · rw [show (d : ℝ) / (d + d) = 1 / 2 by field_simp; ring, ← sqrt_eq_rpow]
    refine le_sqrt_of_sq_le ?_
    calc (3 * σ * √((d + d) * n)) ^ 2 = (18 * d * σ ^ 2 * n : ℝ) := by rw [mul_pow, sq_sqrt (by positivity)]; ring
      _ ≤ q := h₂

/-- PAPER. After Corollary 12.10: `6 · 6^(-1/2) t₀³ < 2450 (log n + 2)³`. -/
theorem six_mul_tZero_pow_lt (n : ℕ) : 6 * (√6)⁻¹ * tZero n ^ 3 < 2450 * (log n + 2) ^ 3 := by logs [tZero]

/-- PAPER. Remark 9.2 (after Theorem 9.1), second item, and the text after Corollary 12.10: for a suitable `m`, all
ratios `σ/q` up to the printed bound meet the two inequalities. -/
theorem exists_hyp (hd : 1 ≤ d) (ha : 0 < a) (h₁ : 4 * 10 ^ 4 * (log n + 2) ^ 4 ≤ q) (h₂ : (q : ℝ) ≤ (n : ℝ) ^ a) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ a * d * log n / 6 ∧ ∀ σ : ℝ, 0 ≤ σ →
      σ / q ≤ (√n)⁻¹ / (2450 * √(a * d * log n) * (log n + 2) ^ 3) → Hyp n q d m σ := by
  obtain ⟨c, hc, le, lt⟩ := exists_largest h₁
  have hq := two_le_of_le h₁
  have c_le := le_mul_log_div one_le_two hq le h₂ ha
  have root_le := rpow_inv_mul_sqrt_le (d := d) one_le_two hq hc c_le lt
  have hd' : (1 : ℝ) ≤ d := mod_cast hd
  have cast_m : (((c - 1) * d : ℕ) : ℝ) = (c - 1) * d := by rw [Nat.cast_mul, Nat.cast_pred (by omega)]
  refine ⟨(c - 1) * d, Nat.mul_pos (by omega) hd, by rw [cast_m]; nlinarith, fun σ hσ h => ⟨?_, ?_⟩⟩
  · exact mul_pow_le_rpow one_le_two hq hd hc le
  have log_pos : 0 < a * d * log n := by nlinarith
  have hn : (0 : ℝ) < n := n.cast_nonneg.lt_of_ne fun e => by simp [← e] at log_pos
  have exponent : (c - 1) * d / (c * d) = 1 - (c : ℝ)⁻¹ := by field_simp
  rw [cast_m, show (d : ℝ) + (c - 1) * d = c * d by ring, exponent, rpow_sub (by positivity), rpow_one,
    le_div_iff₀ (by positivity), sqrt_mul (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
  calc _ = 3 * σ * √n * ((q : ℝ) ^ (c : ℝ)⁻¹ * √(c * d)) := by ring
    _ ≤ 3 * σ * √n * (2 * tZero n ^ 3 * ((√6)⁻¹ * √(a * d * log n))) := by gcongr
    _ = σ * (6 * (√6)⁻¹ * tZero n ^ 3 * √(a * d * log n)) * √n := by ring
    _ ≤ σ * (2450 * (log n + 2) ^ 3 * √(a * d * log n)) * √n := by grw [six_mul_tZero_pow_lt n]
    _ = σ * (2450 * √(a * d * log n) * (log n + 2) ^ 3) * √n := by ring
    _ ≤ q := h

/-- PAPER. Section 9.6, the ratio `σ/q`: the bound `n^(-1/2)` corresponds to `α = (2π)^(1/2) / n`. -/
theorem alpha_limit : √(2 * π / n) * (√n)⁻¹ = √(2 * π) / n := by
  rw [sqrt_div' _ n.cast_nonneg, ← div_eq_mul_inv, div_div, mul_self_sqrt n.cast_nonneg]

/-- PAPER. Remark 9.2 (after Theorem 9.1), second item: these ratios correspond to numbers `α = (2π/n)^(1/2) σ/q <
1/n`. -/
theorem alpha_lt (hd : 1 ≤ d) (ha : 0 < a) (h₁ : 4 * 10 ^ 4 * (log n + 2) ^ 4 ≤ q) (h₂ : (q : ℝ) ≤ (n : ℝ) ^ a)
    (h : σ / q ≤ (√n)⁻¹ / (2450 * √(a * d * log n) * (log n + 2) ^ 3)) : √(2 * π / n) * (σ / q) < 1 / n := by
  have h1 := le_mul_log_div one_le_two (two_le_of_le h₁) (two_mul_sq_le h₁) h₂ ha
  have hn : (0 : ℝ) < n := (Nat.cast_nonneg n).lt_of_ne fun e => by norm_num [← e] at h1
  have large : √(2 * π) < 2450 * √(a * d * log n) * (log n + 2) ^ 3 := by logs [1 ≤ a * d * log n, 1 ≤ log n + 2]
  calc _ ≤ √(2 * π / n) * ((√n)⁻¹ / (2450 * √(a * d * log n) * (log n + 2) ^ 3)) := by gcongr
    _ = √(2 * π) / (2450 * √(a * d * log n) * (log n + 2) ^ 3) / n := by
      rw [← mul_div_assoc, alpha_limit, div_right_comm]
    _ < 1 / n := by
      gcongr
      exact (div_lt_one ((sqrt_nonneg _).trans_lt large)).2 large

/-- The fourth power of `3 σ √(kn) ≤ q^(m/k)`, with `n > 10 B⁴ log(…)` from the first item. -/
private theorem lt_pow_four (hd : 1 ≤ d) (hq : 2 ≤ q) (hn : 1 ≤ n) (hB : 1 ≤ B) (hBσ : 1 ≤ B * σ)
    (h : 3 * σ * √((d + m) * n) ≤ (q : ℝ) ^ ((m : ℝ) / (d + m))) (lt : errBound n (d + m) q B < 1) :
    810 * (d + m) ^ 2 * n * log (13 * (3 / 2) ^ (d + m) * log (2 * q)) < ((q : ℝ) ^ ((m : ℝ) / (d + m))) ^ 4 := by
  rw [errBound_lt_one_iff hq hB] at lt
  have hL : 0 ≤ log (13 * (3 / 2) ^ (d + m) * log (2 * q)) := by logs [log_four_le hq]
  have hσ : 0 < σ := by logs
  have root : √((d + m) * n) ^ 4 = ((d + m) * n) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (by positivity)]
  generalize log _ = L, (q : ℝ) ^ ((m : ℝ) / (d + m)) = Q at *
  calc 810 * (d + m) ^ 2 * n * L ≤ 810 * (d + m) ^ 2 * n * L * (B * σ) ^ 4 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hBσ)
    _ = 81 * σ ^ 4 * (d + m) ^ 2 * n * (10 * B ^ 4 * L) := by ring
    _ < 81 * σ ^ 4 * (d + m) ^ 2 * n * n := by gcongr
    _ = (3 * σ * √((d + m) * n)) ^ 4 := by rw [mul_pow _ (√_), root]; ring
    _ ≤ Q ^ 4 := by gcongr

/-- PAPER. Remark 9.2 (after Theorem 9.1), second item: if `B σ ≥ 1`, the bound is less than `1` only if
`q⁴ > 810 k² n`. -/
theorem lt_of_errBound_lt_one (hd : 1 ≤ d) (hq : 2 ≤ q) (hn : 1 ≤ n) (hB : 1 ≤ B) (hBσ : 1 ≤ B * σ)
    (h : 3 * σ * √((d + m) * n) ≤ (q : ℝ) ^ ((m : ℝ) / (d + m))) (lt : errBound n (d + m) q B < 1) :
    810 * (d + m) ^ 2 * n < q ^ 4 := by
  have key := lt_pow_four hd hq hn hB hBσ h lt
  have h1 : 1 ≤ log (13 * (3 / 2) ^ (d + m) * log (2 * q)) := by logs [log_four_le hq]
  have h2 : (q : ℝ) ^ ((m : ℝ) / (d + m)) ≤ q :=
    rpow_le_self_of_one_le (by exact_mod_cast one_le_two.trans hq) (div_le_one_of_le₀ (by simp) (by positivity))
  have real : (810 * (d + m) ^ 2 * n : ℝ) < q ^ 4 :=
    ((le_mul_of_one_le_right (by positivity) h1).trans_lt key).trans_le (by gcongr)
  exact_mod_cast real

/-- PAPER. Remark 9.2 (after Theorem 9.1), second item: for `m = d`, only if `q > 100 d √n`. -/
theorem lt_of_errBound_lt_one_self (hd : 1 ≤ d) (hq : 2 ≤ q) (hn : 1 ≤ n) (hB : 1 ≤ B) (hBσ : 1 ≤ B * σ)
    (h : 3 * σ * √((d + d) * n) ≤ (q : ℝ) ^ ((d : ℝ) / (d + d))) (lt : errBound n (d + d) q B < 1) :
    100 * d * √n < q := by
  have key := lt_pow_four hd hq hn hB hBσ h lt
  have h1 : 3.5 ≤ log (13 * (3 / 2) ^ (d + d) * log (2 * q)) := by logs [log_four_le hq]
  rw [show (d : ℝ) / (d + d) = 1 / 2 by field_simp; ring, ← sqrt_eq_rpow, show 4 = 2 * 2 from rfl, pow_mul,
    sq_sqrt q.cast_nonneg] at key
  have real : (100 * d * √n) ^ 2 < (q : ℝ) ^ 2 :=
    calc (100 * d * √n) ^ 2 = (2500 * (d + d) ^ 2 * n : ℝ) := by rw [mul_pow, sq_sqrt n.cast_nonneg]; ring
      _ ≤ 810 * (d + d) ^ 2 * n * 3.5 := by linarith [show (0 : ℝ) ≤ (d + d) ^ 2 * n by positivity]
      _ < _ := lt_of_le_of_lt (by gcongr) key
  exact lt_of_pow_lt_pow_left₀ 2 q.cast_nonneg real

private theorem eq_zero_of_coef {s : Rows d n} {e : Rows m n} (h : ∀ p, |(allCoeffs s e p : ℝ)| < 1) : s = 0 ∧ e = 0 :=
  have z (p) : allCoeffs s e p = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h p)
  ⟨Matrix.ext fun i j => z (.inl i, j), Matrix.ext fun i j => z (.inr i, j)⟩

@[sign] theorem σ_pos (E : ErrParams) (d m : ℕ) : 0 < E.σ d m :=
  mul_pos (rpow_pos_of_pos E.σs_pos _) (rpow_pos_of_pos E.σe_pos _)

private theorem σ_eq (hk : d + m ≠ 0) (h : E.σs = E.σe) : E.σ d m = E.σe := by
  have hk' : (0 : ℝ) < d + m := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [ErrParams.σ, h, ← rpow_add E.σe_pos, ← add_div, div_self hk'.ne', rpow_one]

section Probability

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- PAPER. Remark 9.2 (after Theorem 9.1), second item: `B σ ≥ 1` unless `(s, e) = 0` with probability one. -/
theorem one_le_or_ae_zero {s : Ω → Rows d n} {e : Ω → Rows m n}
    (bound : ∀ p, ∀ᵐ x ∂P, |(allCoeffs (s x) (e x) p : ℝ)| ≤ B * σ) : 1 ≤ B * σ ∨ ∀ᵐ x ∂P, s x = 0 ∧ e x = 0 :=
  (le_or_gt 1 (B * σ)).imp_right fun h =>
    (ae_all_iff.2 bound).mono fun _ hx => eq_zero_of_coef fun p => (hx p).trans_lt h

/-- PAPER. After Corollary 12.10: for `σ_s = σ_e = σ` and under (Small ratio) the bound for the probability in Theorem C
(a) is at least `min {Pr[(s, e) ≠ 0], exp(-q⁴ / (k n))}`. -/
theorem min_le_prob_bound {x : ModuleLattices.Numbers} {s : Ω → Rows x.d x.n} {e : Ω → Rows x.m x.n}
    (low : x.LowRate σ σ B) :
    (B * σ < 1 → ModuleLattices.pZero P s e σ σ B = P.real {ω | (s ω, e ω) ≠ 0}) ∧
    (1 ≤ B * σ → x.η ^ 2 * (x.k * x.n) / B ^ 4 ≤ x.k * x.n * σ ^ 4 ∧ x.k * x.n * σ ^ 4 < x.q ^ 4 / (x.k * x.n)) ∧
    min (P.real {ω | (s ω, e ω) ≠ 0}) (exp (-x.q ^ 4 / (x.k * x.n))) ≤
      x.bad + exp (-x.η ^ 2 * (x.k * x.n) / B ^ 4) + ModuleLattices.pZero P s e σ σ B := by
  have hq : (2 : ℝ) ≤ x.q := mod_cast x.two_le
  have hk : x.d + x.m ≠ 0 := (x.one_le_d.trans_lt' one_pos |>.trans_le (Nat.le_add_right ..)).ne'
  have hK : (0 : ℝ) < x.k * x.n := by positivity
  have hσ := low.pos
  have hB := low.one_le
  have hη : (0 : ℝ) < x.η := mod_cast x.pos
  have hγ : (1 : ℝ) < x.γ₀ := mod_cast x.one_lt
  have below (hlt : B * σ < 1) : ModuleLattices.pZero P s e σ σ B = P.real {ω | (s ω, e ω) ≠ 0} := by
    rw [ModuleLattices.pZero]
    congr 2 with ω
    refine ⟨fun large zero => ?_, fun ne => by_contra fun small => ne (Prod.mk_eq_zero.2 (eq_zero_of_coef ?_))⟩
    · simp [(Prod.mk_eq_zero.1 zero).1, (Prod.mk_eq_zero.1 zero).2, (show 0 ≤ B * σ by positivity).not_gt] at large
    · push Not at small
      rintro ⟨i | i, t⟩
      exacts [(small.1 i t).trans_lt hlt, (small.2 i t).trans_lt hlt]
  have above (hge : 1 ≤ B * σ) :
      x.η ^ 2 * (x.k * x.n) / B ^ 4 ≤ x.k * x.n * σ ^ 4 ∧ x.k * x.n * σ ^ 4 < x.q ^ 4 / (x.k * x.n) := by
    have hr := low.smallRate
    rw [smallRate_iff_mul_le hk (NeZero.ne _) (NeZero.ne _) (by linarith), σ_eq hk rfl, ← Nat.cast_add] at hr
    change _ * (σ * √(x.k * x.n)) ≤ (x.q : ℝ) ^ ((x.m : ℝ) / x.k) at hr
    have hη' : (x.η : ℝ) ≤ 1 := mod_cast x.le_one
    have hm : (x.m : ℝ) / x.k ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    exact ⟨by logs, by logs⟩
  refine ⟨below, above, ?_⟩
  have bad_nonneg : 0 ≤ x.bad := by rw [ModuleLattices.Numbers.bad]; num
  have hp : 0 ≤ ModuleLattices.pZero P s e σ σ B := measureReal_nonneg
  rcases lt_or_ge (B * σ) 1 with hlt | hge
  · linarith [min_le_left (P.real {ω | (s ω, e ω) ≠ 0}) (exp (-x.q ^ 4 / (x.k * x.n))), below hlt,
      exp_pos (-x.η ^ 2 * (x.k * x.n) / B ^ 4)]
  · have : exp (-x.q ^ 4 / (x.k * x.n)) ≤ exp (-x.η ^ 2 * (x.k * x.n) / B ^ 4) := by
      rw [exp_le_exp, neg_mul, neg_div, neg_div]; linarith [above hge]
    linarith [min_le_right (P.real {ω | (s ω, e ω) ≠ 0}) (exp (-x.q ^ 4 / (x.k * x.n)))]

variable {l : ℕ} [NeZero q] [IsProbabilityMeasure P] {s : Ω → Rows d (2 ^ l)} {e : Ω → Rows m (2 ^ l)}

/-- PAPER. Section 9.5, decoding: for `u ≡ A s + e` the point `(s, u - e)` lies in `Λ_A` and differs from `(0, u)` by
`(-s, e)`. -/
theorem mem_qary_of_sample {q : ℕ} {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {s : Fin d → Negacyclic ℤ n}
    {e u : Fin m → Negacyclic ℤ n}
    (sample : Negacyclic.reduceVector q u = A.mulVec (Negacyclic.reduceVector q s) + Negacyclic.reduceVector q e) :
    Sum.elim s (u - e) ∈ qary A ∧ Sum.elim (0 : Fin d → _) u - Sum.elim s (u - e) = Sum.elim (-s) e :=
  ⟨(bijOn_solutions A u).mapsTo (x := (s, e)) sample, by ext (i | i) : 1 <;> simp⟩

/-- PAPER. Section 9.5, decoding: `Λ_A` is a module lattice, of rank `k = d + m`. -/
theorem isModLat_latA_one {q : ℕ} [NeZero q] (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ l) q)) :
    IsModLat (2 ^ l) (d + m) (latA 1 A) (zetaVec _ (2 ^ l)) ∧ IsRational (latA 1 A) :=
  ⟨isModLat_latA (NeZero.ne q) one_ne_zero A, isRational_latA ⟨le_rfl, 1, by simp⟩ A⟩

/-- PAPER. Section 9.5, decoding: `nd(Λ_A) = q^(m/k)`. -/
theorem nd_latA_one {q : ℕ} [NeZero q] (hk : d + m ≠ 0) (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ l) q)) :
    normalizedDet (latA 1 A) = (q : ℝ) ^ ((m : ℝ) / (d + m)) := by
  rw [nd_latA hk (NeZero.ne q) one_pos, lamq, one_rpow, one_mul]

/-- PAPER. Section 9.5, decoding: under the hypotheses of Theorem 9.1, `nd_min(Λ_A) > e^(-1/10) q^(m/k)` with high
probability, by Proposition 12.7. -/
theorem prob_ndMin_le_tenth {q : ℕ} [NeZero q] (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : q.Prime) (h : Hyp (2 ^ l) q d m σ) :
    (Nat.card {A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ l) q) |
        extendedMinNormalizedDet (latA 1 A) ≤ .ofReal (exp (-(1 / 10)) * (q : ℝ) ^ ((m : ℝ) / (d + m)))} /
        Nat.card (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ l) q)) : ℝ) ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(1 / 10) * (2 ^ l : ℕ)) := by
  simpa only [nd_latA_one (show d + m ≠ 0 by omega), unif_real] using prob_ndMin_le_nd hd hm hq.two_le le_rfl
    (η := 1 / 10) (by norm_num) (isT0_tZero hq.ne_zero) (largeModulus_of_prime hq (by unfold tZero; positivity) h.large)

/-- PAPER. Section 9.5, decoding: under the hypotheses of Theorem 9.1, `‖(s, e)‖ < 0.39 q^(m/k)` with high probability,
by Hoeffding's inequality. -/
theorem prob_le_norm {q : ℕ} {P : Measure Ω} [NeZero q] [IsProbabilityMeasure P] (hd : 1 ≤ d) (hσ : 0 ≤ σ) (hB : 1 ≤ B)
    (h : Hyp (2 ^ l) q d m σ) (small : ModuleLattices.Small P s e σ σ)
    (bound : ∀ p, ∀ᵐ x ∂P, |(allCoeffs (s x) (e x) p : ℝ)| ≤ B * σ) :
    P.real {x | 0.39 * (q : ℝ) ^ ((m : ℝ) / (d + m)) ≤ ‖ModuleLattices.scaled 1 (s x, e x)‖} ≤
      exp (-((d + m) * (2 ^ l : ℕ)) / (4 * B ^ 4)) := by
  have moment : ∀ p, ModuleLattices.Moment P (fun x => allCoeffs (s x) (e x) p) σ :=
    fun | (.inl i, t) => small.moment_s i t | (.inr i, t) => small.moment_e i t
  set Q := (q : ℝ) ^ ((m : ℝ) / (d + m))
  set τ := Q / (3 * √((d + m) * (2 ^ l : ℕ))) with hτ
  have hτ0 : 0 < τ := by positivity
  have le : σ ≤ τ := by
    rw [le_div_iff₀ (by positivity)]
    linarith [h.small]
  have key := prob_sum_sq_ge (P := P) (y := fun p x => (allCoeffs (s x) (e x) p : ℝ))
    (fun p => (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp_aemeasurable (small.independent.1 p))
    (small.independent.2.comp (fun _ (z : ℤ) => (z : ℝ)) fun _ => measurable_from_top) hτ0 (one_pos.trans_le hB)
    one_half_pos fun p => ⟨(moment p).1, (moment p).2.trans (by gcongr)⟩
  have h0 : P.real {x | ∃ p, B * τ < |(allCoeffs (s x) (e x) p : ℝ)|} = 0 := by
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2, ENNReal.toReal_zero]
    filter_upwards [ae_all_iff.2 bound] with x hx ⟨p, hp⟩
    exact ((hx p).trans (by gcongr)).not_gt hp
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, h0, add_zero] at key
  refine (measureReal_mono fun x hx => ?_).trans (key.trans_eq (by congr 1; ring))
  have e1 : ∑ p, (allCoeffs (s x) (e x) p : ℝ) ^ 2 = ‖ModuleLattices.scaled 1 (s x, e x)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun ⟨i, _⟩ _ => by cases i <;> simp [ModuleLattices.scaled]
  have h2 : 1 / 2 / √2 ≤ (0.36 : ℝ) := by interval
  rw [Set.mem_ofPred_eq, e1, hτ, div_pow, mul_pow, sq_sqrt (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hx 2)
  rw [mul_assoc, mul_div_assoc', mul_comm (3 ^ 2 : ℝ), mul_div_mul_left _ _ (by positivity)]
  nlinarith [sq_nonneg Q]

/-- PAPER. Section 9.5, decoding: `0.39 < e^(-1/10) / 2`. -/
theorem lt_half_exp : (0.39 : ℝ) < 1 / 2 * exp (-(1 / 10)) := by interval

end Probability

/-! ## The abstract and Table 2 -/

/-- The number of steps in Theorem 9.1 is quasi-polynomial for `m = d ≤ lg^b n`. -/
private theorem exponent_le {C a b : ℕ} (hd : 1 ≤ d) (hdb : d ≤ a ^ b) (ha : 1 ≤ a) :
    C * ((d + d) ^ 2 * a + (d + d) ^ 4) ^ 2 ≤ 400 * C * a ^ (8 * b + 2) := by
  rw [show a ^ (8 * b + 2) = (a * (a ^ b) ^ 4) ^ 2 by ring]
  generalize a ^ b = y at *
  have sq_le : (d + d) ^ 2 ≤ 4 * y ^ 4 := by
    nlinarith [Nat.pow_le_pow_right (hd.trans hdb) (show 2 ≤ 4 by norm_num), Nat.pow_le_pow_left hdb 2]
  have fourth_le : (d + d) ^ 4 ≤ 16 * y ^ 4 := by nlinarith [Nat.pow_le_pow_left hdb 4]
  calc _ ≤ C * (4 * y ^ 4 * a + 16 * y ^ 4 * a) ^ 2 := by
        gcongr
        exact fourth_le.trans (Nat.le_mul_of_pos_right _ ha)
    _ = _ := by ring

/-- The bound for the probability in Theorem 9.1 is exponentially small for `m = d ≤ lg^b n`, `q ≤ 2^n` and `B = 1`. -/
theorem eventually_errBound_le (b : ℕ) : ∀ᶠ a in atTop, ∀ d q : ℕ, d ≤ a ^ b → 1 ≤ q → q ≤ 2 ^ 2 ^ a →
    errBound (2 ^ a) (d + d) q 1 ≤ exp (-(2 ^ a : ℕ) / 20) := by asymp [errBound]

/-- The first condition on `q` in Remark 9.2, second item, holds for all `q ≥ 1400000 n`. -/
private theorem modulus_le (hn : 1 ≤ n) : 4 * 10 ^ 4 * (log n + 2) ^ 4 ≤ 1400000 * n := by
  logs [add_one_le_exp ((log n - 2) / 4)]

section
open Crypto
variable {P : Prog Empty Empty} {N : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ}

/-- PAPER. Table 2: the algorithm of Theorem 9.1 runs within `2^(C' log² m_*) β^C'` steps for `k_* = d + m`. -/
theorem _root_.QL.SearchMLWE.le_two_rpow_log_mStar (h : SearchMLWE P N C) {a κ d m : ℕ} (hκ : 1 ≤ κ) (hd : 1 ≤ d)
    (hm : 1 ≤ m) :
    (N (2 ^ a) κ d m : ℝ) ≤ 2 ^ ((2 * C : ℕ) * log (ModuleLattices.samplingRank (2 * C) (2 ^ a) (d + m)) ^ 2) *
      instanceBits κ d m (2 ^ a) ^ (2 * C) := by
  refine (h.fast a κ d m hκ hd hm).trans (ModuleLattices.two_rpow_mul_le
    (le_add_right (le_add_right (by simp only [matrixBits, wordBits]; omega))) (by positivity) ?_)
  logs

/-- PAPER. Table 2: the same for the bound in `SolvesNormalForm`. -/
theorem _root_.QL.ModuleLattices.searchSteps_le_steps (C a k : ℕ) {κ : ℕ} (hκ : 1 ≤ κ) :
    ModuleLattices.searchSteps C (2 ^ a) k κ ≤ ModuleLattices.steps (2 * C) (2 ^ a) k κ := by
  have bound := ModuleLattices.two_rpow_mul_le (C := C) (a := a) (k := k) (β := 64 * κ)
    (x := k ^ 2 * log (2 ^ a : ℕ) + k ^ 4) (by omega) (by positivity) (by logs)
  simpa only [ModuleLattices.searchSteps, ModuleLattices.steps, Nat.cast_mul, Nat.cast_ofNat] using bound

variable (h : ModuleLattices.SolvesNormalForm P C)
include h

/-- Theorem 9.1 for `m = d ≤ lg^b n` and `B = 1`, under the two conditions of Remark 9.2, second item. -/
private theorem solvesPlainAt {c b l : ℕ} {wrong : ℕ → ℕ → ℝ} (hl : 1 ≤ l) (hc : 18 ≤ c)
    (modulus : 4 * 10 ^ 4 * (log (2 ^ l : ℕ) + 2) ^ 4 ≤ c * (2 ^ l : ℕ))
    (errBound_le : ∀ d q : ℕ, d ≤ l ^ b → 1 ≤ q → q ≤ 2 ^ 2 ^ l → errBound (2 ^ l) (d + d) q 1 ≤ wrong d q) :
    SolvesPlainAt P C c b l wrong := by
  intro d hd hdb Ω _ μ _ q σ A s e u ⟨hq, hσ, hqσ, hqn, hA, hm, hi, hb, hu⟩
  have steps_le (κ : ℕ) :
      ModuleLattices.searchSteps C (2 ^ l) (d + d) κ ≤ 2 ^ (400 * C * l ^ (8 * b + 2)) * (64 * κ) ^ C := by
    have log_le : log ((2 ^ l : ℕ) : ℝ) ≤ l := by logs
    have exponent : (C : ℝ) * ((d + d : ℕ) ^ 2 * log (2 ^ l : ℕ) + (d + d : ℕ) ^ 4) ^ 2 ≤
        (400 * C * l ^ (8 * b + 2) : ℕ) :=
      calc _ ≤ (C : ℝ) * ((d + d : ℕ) ^ 2 * l + (d + d : ℕ) ^ 4) ^ 2 := by gcongr
        _ ≤ _ := mod_cast exponent_le hd hdb hl
    refine (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le one_le_two exponent) (by positivity)).trans_eq ?_
    rw [rpow_natCast]
  have hd' : (1 : ℝ) ≤ d := mod_cast hd
  have hc' : (18 : ℝ) ≤ c := mod_cast hc
  have large : 4 * 10 ^ 4 * (log ((2 ^ l : ℕ) : ℝ) + 2) ^ 4 ≤ q :=
    calc _ ≤ c * 1 * 1 ^ 2 * ((2 ^ l : ℕ) : ℝ) := by simpa using modulus
      _ ≤ c * d * σ ^ 2 * (2 ^ l : ℕ) := by gcongr
      _ ≤ q := hqσ
  have H := hyp_self large hd (le_trans (by gcongr) hqσ)
  refine ⟨fun ω κ hκ => (h.answers l d d q _ _ κ hd hd hq.two_le hκ).mono (steps_le κ) fun _ => id, ?_⟩
  refine (measureReal_mono fun ω => mt fun solves κ hκ => (solves κ hκ).mono (steps_le κ) fun _ => id).trans
    ((h.correct l d d q hd hd Ω μ σ 1 (by linarith) le_rfl A s e u
      ⟨hq, ⟨_, .inl rfl, H.large⟩, H.small, hA, hm, hi, by simpa using hb, fun p => ?_⟩ hu).trans
      (errBound_le d q hdb hq.one_le hqn))
  calc _ ≤ ∫ _, σ ^ 2 ∂μ := integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
        ((hb p).mono fun ω hω => sq_le_sq' (abs_le.1 hω).1 (abs_le.1 hω).2)
    _ = σ ^ 2 := by simp

/-- The abstract: the program of Theorem 9.1 solves random instances of rank `d ≤ lg^b n` with `d` samples and
independent coefficients in `[-σ, σ]`, `σ ≥ 1`, modulo primes `q` with `C d σ² n ≤ q ≤ 2^n`, in quasi-polynomial time
(Remark 9.2, first and second item). -/
theorem abstract_mlwe (b : ℕ) : SolvesPlain P C b where
  all l hl := solvesPlainAt h hl (by norm_num) (mod_cast modulus_le Nat.one_le_two_pow) fun d q _ _ _ => by
    rw [errBound, ← two_mul, pow_mul]
    norm_num
  large := by
    have modulus : ∀ᶠ l : ℕ in atTop, 4 * 10 ^ 4 * (log (2 ^ l : ℕ) + 2) ^ 4 ≤ (18 : ℕ) * (2 ^ l : ℕ) := by asymp
    filter_upwards [eventually_ge_atTop 1, modulus, eventually_errBound_le b] with l hl modulus errBound_le
    exact solvesPlainAt h hl le_rfl modulus errBound_le

end

/-! ## The ratio `σ/q` (Sections 9.6, 12.5 and 13.4, Remark 12.12) -/

/-- PAPER. Overview (success probabilities), on Theorem C (a): the bound exceeds `exp(-kn/B₀⁴) + p₀`. -/
theorem lt_bound {n q k : ℕ} {η B₀ p₀ : ℝ} (hq : 2 ≤ q) (hη : 0 < η) (hη' : η ≤ 1) :
    exp (-(k * n) / B₀ ^ 4) + p₀ <
      12 * (3 / 2) ^ k * log (2 * q) * exp (-(η / 5) * n) + exp (-η ^ 2 * (k * n) / B₀ ^ 4) + p₀ := by
  have h1 : 0 < log (2 * q) := log_pos (by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq])
  have h2 : exp (-(k * n) / B₀ ^ 4) ≤ exp (-η ^ 2 * (k * n) / B₀ ^ 4) := by
    gcongr
    nlinarith [show 0 ≤ (k * n : ℝ) by positivity, show η ^ 2 ≤ 1 by nlinarith]
  have : 0 < 12 * (3 / 2) ^ k * log (2 * q) * exp (-(η / 5) * n) := by positivity
  linarith

/-- PAPER. Section 9.6, the ratio `σ/q`: no `σ/q ≥ q^(-d/k) (kn)^(-1/2)` satisfies the hypotheses of Theorem 9.1. -/
theorem Hyp.rate_lt (h : Hyp n q d m σ) (hn : 1 ≤ n) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    σ / q < (q : ℝ) ^ (-(d : ℝ) / (d + m)) * (√((d + m) * n))⁻¹ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < √((d + m) * n) := by positivity
  have h1 := h.small
  rw [show (m : ℝ) / (d + m) = -d / (d + m) + 1 by field_simp; ring, rpow_add_one hq'.ne'] at h1
  rw [← div_eq_mul_inv, div_lt_div_iff₀ hq' hs]
  nlinarith [show 0 < (q : ℝ) ^ (-(d : ℝ) / (d + m)) * q by positivity]

/-- The limit `q^(-d/k) (kn)^(-1/2)` for the ratios `σ/q` is at most `n^(-1/2)`. -/
theorem limit_le (hn : 1 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ d + m) :
    (q : ℝ) ^ (-(d : ℝ) / (d + m)) * (√((d + m) * n))⁻¹ ≤ (√n)⁻¹ := by
  have modulus : (q : ℝ) ^ (-(d : ℝ) / (d + m)) ≤ 1 := by logs
  have rank : (√((d + m) * n))⁻¹ ≤ (√n)⁻¹ := by logs
  exact (mul_le_of_le_one_left (by positivity) modulus).trans rank

/-- The bound in (Small ratio) is less than `q^(-d/k) (kn)^(-1/2)`. -/
theorem smallRate_bound_lt (hn : 1 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ d + m) (hγ : 1 < γ₀) (hη : 0 < η) :
    (q : ℝ) ^ (-(d : ℝ) / (d + m)) / (2 ^ η * γ₀ * √((d + m) * n)) <
    (q : ℝ) ^ (-(d : ℝ) / (d + m)) * (√((d + m) * n))⁻¹ := by
  have factor : 1 < 2 ^ η * γ₀ := one_lt_mul_of_le_of_lt (one_le_rpow one_le_two hη.le) hγ
  have rank : (0 : ℝ) < d + m := mod_cast hk
  rw [← div_eq_mul_inv]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (lt_mul_of_one_lt_left (by positivity) factor)

section
variable (hn : 1 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ d + m) (hγ : 1 < γ₀) (hη : 0 < η)
include hn hq hk hγ hη

/-- No ratio `σ/q ≥ q^(-d/k) (kn)^(-1/2)` satisfies (Small ratio). -/
theorem rate_lt_limit_of_smallRate (h : SmallRate n q d m E γ₀ η) :
    E.rate d m q < (q : ℝ) ^ (-(d : ℝ) / (d + m)) * (√((d + m) * n))⁻¹ :=
  lt_of_le_of_lt h (smallRate_bound_lt hn hq hk hγ hη)

/-- Section 12.5: no ratio `α_e ≥ n^(-1/2)` satisfies (Small ratio). -/
theorem rate_lt_of_smallRate (h : SmallRate n q d m E γ₀ η) : E.rate d m q < (√n)⁻¹ :=
  (rate_lt_limit_of_smallRate hn hq hk hγ hη h).trans_le (limit_le hn hq hk)

end

/-- PAPER. Section 9.6, the ratio `σ/q`, and the Overview (limitations): the condition (Small ratio) of Theorem C
excludes all `σ/q ≥ q^(-d/k) (kn)^(-1/2)`, in particular all `σ/q ≥ n^(-1/2)`. -/
theorem rate_lt_of_lowRate {x : ModuleLattices.Numbers} {σs σe B₀ : ℝ} (h : x.LowRate σs σe B₀) :
    x.σ σs σe / x.q < (x.q : ℝ) ^ (-(x.d : ℝ) / x.k) * (√(x.k * x.n))⁻¹ ∧ x.σ σs σe / x.q < (√x.n)⁻¹ := by
  have hn : 1 ≤ x.n := Nat.one_le_two_pow
  have hq := one_le_two.trans x.two_le
  have hk : 1 ≤ x.d + x.m := x.one_le_d.trans (Nat.le_add_right ..)
  have bound := smallRate_bound_lt (γ₀ := x.γ₀) (η := x.η) hn hq hk (mod_cast x.one_lt) (mod_cast x.pos)
  have limit := limit_le hn hq hk
  rw [← Nat.cast_add] at bound limit
  exact ⟨h.small.trans_lt bound, (h.small.trans_lt bound).trans_le limit⟩

/-- PAPER. Section 9.6, the ratio `σ/q`: for `m = d` the number is `(2dnq)^(-1/2)`. -/
theorem limit_self (hd : 1 ≤ d) :
    (q : ℝ) ^ (-(d : ℝ) / (d + d)) * (√((d + d) * n))⁻¹ = (√(2 * d * n * q))⁻¹ := by
  rw [show -(d : ℝ) / (d + d) = -(1 / 2) by field_simp; ring, rpow_neg (by positivity), ← sqrt_eq_rpow, ← mul_inv,
    ← sqrt_mul (by positivity)]
  congr 2
  ring

/-- PAPER. Remark 12.12, and Remark 9.2: `α_e = (n/2π)^(1/2) α` is `α = (2π/n)^(1/2) α_e`. -/
theorem rate_eq_iff (hn : 1 ≤ n) {αe : ℝ} : αe = √(n / (2 * π)) * α ↔ α = √(2 * π / n) * αe := by
  have e : √(2 * π / n) * √(n / (2 * π)) = 1 := by
    rw [← sqrt_mul (by positivity), div_mul_div_cancel₀ (by positivity), div_self (by positivity), sqrt_one]
  constructor <;> rintro rfl
  · rw [← mul_assoc, e, one_mul]
  · rw [← mul_assoc, mul_comm (√_), e, one_mul]

/-- PAPER. Remark 12.12: the ratios `α_e ≤ n^(-1/2-ε)` correspond to `α ≤ (2π)^(1/2) n^(-1-ε)`. -/
theorem rate_le_iff (hn : 1 ≤ n) (ε : ℝ) :
    √(n / (2 * π)) * α ≤ (n : ℝ) ^ (-1 / 2 - ε) ↔ α ≤ √(2 * π) * (n : ℝ) ^ (-1 - ε) := by
  rw [← le_div_iff₀' (by positivity), sqrt_div' _ (by positivity), div_div_eq_mul_div, mul_comm, mul_div_assoc,
    sqrt_eq_rpow n, ← rpow_sub (by positivity), show -1 / 2 - ε - 1 / 2 = -1 - ε by ring]

/-- PAPER. Text after Proposition 13.5, last sentence: let `σ_s = σ_e` be the standard deviation `α q (n/2π)^(1/2)` of
the coefficients of a Gaussian error of width `α` (`sqrt_variance_ellipt`). Under (Small ratio),
`α = (2π/n)^(1/2) α_e < (2π)^(1/2)/n`. -/
theorem lt_of_lowRate {x : ModuleLattices.Numbers} {σ B₀ α : ℝ} (h : x.LowRate σ σ B₀)
    (hα : σ = α * x.q * √(x.n / (2 * π))) :
    α = √(2 * π / x.n) * (x.σ σ σ / x.q) ∧ α < √(2 * π) / x.n := by
  have rank : 1 ≤ x.d + x.m := x.one_le_d.trans (Nat.le_add_right ..)
  have modulus := one_le_two.trans x.two_le
  have rate : x.σ σ σ / x.q = h.params.rate x.d x.m x.q := by
    simp [ErrParams.rate, ErrParams.σ, ModuleLattices.Numbers.Widths.params, ModuleLattices.Numbers.σ]
  have corresponds : α = √(2 * π / x.n) * h.params.rate x.d x.m x.q := (rate_eq_iff Nat.one_le_two_pow).1 (by
    rw [ErrParams.rate, σ_eq (by omega) rfl, show h.params.σe = _ from hα]
    field_simp)
  refine ⟨rate ▸ corresponds, ?_⟩
  rw [corresponds, ← alpha_limit]
  gcongr
  exact rate_lt_of_smallRate Nat.one_le_two_pow modulus rank (mod_cast x.one_lt) (mod_cast x.pos) h.smallRate

/-- PAPER. Text after Proposition 13.5, last sentence: this is a smaller range than `α ≤ f(n)/√n`. -/
theorem eventually_lt_div {f : ℕ → ℝ} (hf : LS15.IsOmegaSqrtLog f) :
    ∀ᶠ a : ℕ in atTop, √(2 * π) / (2 ^ a : ℕ) < f (2 ^ a) / √(2 ^ a : ℕ) := by
  filter_upwards [(LS15.tendsto_of_isOmega hf).eventually_gt_atTop √(2 * π)] with a h
  logs

/-- The coefficients of an error of width `α` in the canonical embedding are independent normal variables of variance
`α² / (2π n)`. -/
theorem ellipt_const [NeZero n] (hα : 0 < α) : LS15.ellipt (fun _ : Fin n => α) =
    (Measure.pi fun _ => gaussianReal 0 (α ^ 2 / (2 * π * n)).toNNReal).map (WithLp.toLp 2) := by
  rw [LS15.ellipt_const hα, gaussianMeasure_eq_pi, Common.realGaussian, div_pow, sq_sqrt n.cast_nonneg, div_div,
    mul_comm (n : ℝ)]

/-- PAPER. Remark 12.12: after multiplication by `q n` the coefficients of an error of width `α` in the canonical
embedding have standard deviation `α q (n/2π)^(1/2)`. -/
theorem sqrt_variance_ellipt [NeZero n] (hα : 0 < α) (q : ℕ) (i : Fin n) :
    √(Var[fun x => ((q * n : ℝ) • x) i; LS15.ellipt fun _ : Fin n => α]) = α * q * √(n / (2 * π)) := by
  have e (v : NNReal) : Var[fun c => c i; Measure.pi fun _ : Fin n => gaussianReal 0 v] = v :=
    ((measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v) i).variance_fun_comp (f := fun x => x)
      aemeasurable_id).trans variance_fun_id_gaussianReal
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [ellipt_const hα, variance_const_mul, variance_map (by fun_prop) (by fun_prop)]
  refine (sqrt_eq_iff_eq_sq (mul_nonneg (sq_nonneg _) (variance_nonneg ..)) (by positivity)).2
    ((congrArg _ (e _)).trans ?_)
  rw [coe_toNNReal _ (by positivity), mul_pow _ (√_), sq_sqrt (by positivity)]
  field_simp

/-- PAPER. Remark 12.12: multiplication by `q n` takes `R^∨` onto `q R`. -/
theorem mem_codiff_iff [NeZero n] {q : ℕ} (hq : q ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ LS15.codiff n ↔ ∃ y : Negacyclic ℤ n, (q * n : ℝ) • x = embed ((q : Negacyclic ℤ n) * y) := by
  have e (y : Negacyclic ℤ n) : embed ((q : Negacyclic ℤ n) * y) = (q : ℝ) • embed y := by
    rw [← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]
  simp only [e, mul_smul, (smul_right_injective _ (Nat.cast_ne_zero.2 hq : (q : ℝ) ≠ 0)).eq_iff, LS15.codiff,
    Submodule.mem_comap, show integerLattice (Fin n) = idealLat ⊤ from idealLat_top.symm, mem_idealLat,
    Submodule.mem_top, true_and, LinearMap.lsmul_apply,
    natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  exact exists_congr fun _ => eq_comm

end QL.Text
