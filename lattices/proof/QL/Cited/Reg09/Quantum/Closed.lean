/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.LweDigits
import QL.Lattice.Euclid.Short.Minima
import QL.Num.Logs.Basic
public import QL.Cited.Reg09.Quantum.Programs
import QL.Lattice.Smoothing.Smooth

/-! # Reg09, Theorem 3.1 and its corollaries for `GIVP`, `SIVP` and `GapSVP`: the numbers, and the programs -/

public section

namespace QL.Reg09

section

open Common Cryptography Real Filter
open Euclid (successiveMinimum smoothingParameter)
open Process hiding log

variable {n m q p k κ : ℕ} {α ε : ℝ} {a : ℚ} {B : RatMatrix n n}

/-- If `a` has `lg (c m q)` digits of `α ≥ 1/q`, then `m (a/α - 1) ≤ 1/c`. -/
theorem rate_loss_le {c j : ℕ} (hc : 0 < c) (large : 1 ≤ α * q) (hj : c * m * q ≤ 2 ^ j) (near : a ≤ α + 1 / 2 ^ j) :
    m * (a / α - 1) ≤ 1 / c := by
  have α_pos : 0 < α := pos_of_mul_pos_left (one_pos.trans_le large) q.cast_nonneg
  have digits : (c * m * q : ℝ) ≤ 2 ^ j := mod_cast hj
  calc m * (a / α - 1) ≤ m * ((α + 1 / 2 ^ j) / α - 1) := by gcongr
    _ = c * m * 1 / 2 ^ j / (c * α) := by field
    _ ≤ c * m * (α * q) / 2 ^ j / (c * α) := by gcongr
    _ = c * m * q / 2 ^ j / c := by field
    _ ≤ 1 / c := by gcongr; exact (div_le_one (by positivity)).2 digits

/-- GUARD. The algorithm of [Reg09] Theorem 3.1 is given the first binary digits of the rate `α`. Its hypotheses hold
for `lg (12 m q)` digits, rounded up, if the solver errs with probability at most `1/4`. -/
theorem Setting.of_digits {n m q p j : ℕ} [NeZero q] {α : ℝ} {a : ℚ} {W : Solver n m q p} (hn : 1 ≤ n) (h1 : α < 1)
    (hq : 2 * √n < α * q) (hj : 12 * m * q ≤ 2 ^ j) (le : α ≤ a) (near : a ≤ α + 1 / 2 ^ j) (le_one : a ≤ 1)
    (hW : ∀ s, 3 / 4 ≤ ((lweTorusAt m q p α s).bind W).prob {o | o = some s}) : Setting α a W := by
  have large : 1 ≤ α * q := by linarith [one_le_sqrt.2 (show (1 : ℝ) ≤ n from mod_cast hn)]
  have loss : m * (a / α - 1) ≤ 1 / (12 : ℕ) := rate_loss_le (by norm_num) large hj near
  exact ⟨hn, pos_of_mul_pos_left (one_pos.trans_le large) q.cast_nonneg, h1, le, le_one, hq,
    fun s => by push_cast at loss; linarith [hW s]⟩

section
variable [NeZero q] {W : Solver n m q p}

variable (h : Setting α a W)
include h

theorem Setting.pos : 0 < a := mod_cast h.α_pos.trans_le h.le

/-- The solver for the rate `α` solves the problem for the rational rate `a`. -/
theorem Setting.solves : Solves a W := fun s => by
  have finds := (h.finds s).trans (PMF.pr_le_add_tv _ ((lweTorusAt m q p a s).bind W) {some s})
  have close := (PMF.tv_bind_left _ _ W).trans (tv_lweTorusAt_le (m := m) (p := p) (s := s) h.α_pos h.le)
  linarith

theorem Setting.large_rate : 2 * √n < a * q := h.large.trans_le (mul_le_mul_of_nonneg_right h.le q.cast_nonneg)

theorem Setting.div_le {x : ℝ} (hx : 0 ≤ x) : x / a ≤ x / α := div_le_div_of_nonneg_left hx h.α_pos h.le

end

/-- The error of the algorithm and `2^-κ` for the program are within `distance`. -/
theorem dgsErr_add_le (hε : 0 ≤ ε) (hk : k ≤ 20000 * κ) : dgsErr n m k κ ε + 1 / 2 ^ κ ≤ distance n m k κ ε := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = √ε + 1 / 2 ^ n + 1 / √2 ^ κ + exp (-k / 40000) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ 29 * (n + m + κ + 12) ^ 9 := ⟨_, rfl⟩
  have attempts : (1 : ℝ) / 2 ^ κ ≤ 1 / √2 ^ κ := by
    gcongr
    exact sqrt_le_iff.2 (by norm_num)
  have rounding : (1 : ℝ) / 2 ^ κ ≤ δ := by
    rw [hδ]
    linarith [sqrt_nonneg ε, exp_pos (-k / 40000 : ℝ), show (0 : ℝ) ≤ 1 / 2 ^ n by positivity]
  have one_le : 1 ≤ c := hc ▸ one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by num))
  calc _ ≤ c * δ + c * δ := add_le_add (hc ▸ hδ ▸ dgsErr_le hε hk)
        (rounding.trans (le_mul_of_one_le_left (le_trans (by positivity) rounding) one_le))
    _ = _ := by
        rw [distance, ← hδ, hc]
        ring

/-- For `ε > 1/10` the bound says nothing. -/
theorem le_of_distance_lt_one (small : distance n m k κ ε < 1) : ε ≤ 1 / 10 := by
  by_contra! large
  have root : 1 / 4 ≤ √ε := le_sqrt_of_sq_le (by linarith)
  refine small.not_ge ?_
  calc (1 : ℝ) ≤ 2 ^ 30 * 1 * (1 / 4 + 0 + 0 + 0) := by norm_num
    _ ≤ distance n m k κ ε := by
        rw [distance]
        gcongr
        exacts [one_le_pow₀ (by num), by positivity, by positivity, by positivity]

/-- The explicit choice `κ = 2 n`, `k = 20000 κ`. -/
theorem large_double {c : ℕ} (h : (n + m + 12) ^ c ≤ 2 ^ n) : Large n m (20000 * (2 * n)) (2 * n) c := by
  have dim : (1 : ℝ) / 2 ^ n ≤ 1 / (n + m + 12) ^ c := by
    gcongr
    exact_mod_cast h
  have tests : exp (-(20000 * (2 * n) : ℕ) / 40000) ≤ 1 / 2 ^ n :=
    calc _ = exp (-n) := by
          push_cast
          ring_nf
      _ ≤ _ := (exp_neg_le_half_pow le_rfl).trans_eq (half_pow_eq _)
  refine ⟨le_rfl, h, ?_⟩
  rw [pow_mul, sq_sqrt zero_le_two]
  linear_combination tests + 2 * dim

/-- By `(9/10)^7 ≤ 1/2`. -/
theorem nine_tenths_pow_le {x : ℝ} (hx : 0 ≤ x) (h : 1 / 2 ^ n ≤ x ^ 7) : (9 / 10) ^ n ≤ x :=
  le_of_pow_le_pow_left₀ (n := 7) (by norm_num) hx <|
    calc ((9 / 10 : ℝ) ^ n) ^ 7 = ((9 / 10) ^ 7) ^ n := pow_right_comm ..
      _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ ≤ _ := (one_div_pow ..).trans_le h

/-- The numbers are compared with `N = n + m + 12`. -/
private theorem Large.exists_size {c : ℕ} (large : Large n m k κ c) : ∃ N : ℝ, N = n + m + 12 ∧ n ≤ N ∧ 12 ≤ N ∧
    n + m + κ + 12 ≤ 3 * N ∧ N ^ c ≤ 2 ^ n ∧ 1 / √2 ^ κ + exp (-k / 40000) ≤ 2 / N ^ c :=
  ⟨_, rfl, mod_cast (by omega), mod_cast (by omega), mod_cast (by have := large.le; omega), mod_cast large.dim,
    large.reps⟩

/-- The constant of `distance` is at most a power of `N ≥ 12`. -/
private theorem constant_le {N : ℝ} (twelve : 12 ≤ N) : (2 : ℝ) ^ 30 * 3 ^ 9 ≤ N ^ 13 :=
  le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) twelve 13)

private theorem quarter_pow_le_half_pow (n : ℕ) : (1 : ℝ) / 4 ^ n ≤ 1 / 2 ^ n := by
  gcongr
  norm_num

/-- The choice `ε = (n + m + 12)^-50`. -/
theorem failure_le (large : Large n m k κ 28) :
    givpErr n (distance n m k κ (1 / (n + m + 12) ^ 50)) ≤ 1 / 3 := by
  obtain ⟨N, hN, rank, twelve, sum, dim, reps⟩ := large.exists_size
  have root : √(1 / N ^ 50) = 1 / N ^ 25 := by logs
  have half : (1 : ℝ) / 2 ^ n ≤ 1 / N ^ 28 := by gcongr
  have quarter : (1 : ℝ) / 4 ^ n ≤ 1 / N ^ 28 := (quarter_pow_le_half_pow n).trans half
  have span : (9 / 10 : ℝ) ^ n ≤ 1 / N ^ 4 :=
    nine_tenths_pow_le (by positivity) (by rwa [one_div_pow, ← pow_mul])
  have constant := constant_le twelve
  have small (k) : 1 / N ^ k ≤ 1 / 12 ^ k := by gcongr
  rw [givpErr, distance, ← hN, root, add_assoc _ (1 / √2 ^ κ), div_eq_mul_one_div (_ ^ 2)]
  calc _ ≤ N ^ 2 * (2 ^ 30 * (3 * N) ^ 9 * (1 / N ^ 25 + 1 / N ^ 28 + 2 / N ^ 28)) + N * (1 / N ^ 4) +
        N ^ 2 * (1 / N ^ 28) := by gcongr
    _ = 2 ^ 30 * 3 ^ 9 * (N ^ 11 * (1 / N ^ 25 + 3 / N ^ 28)) + 1 / N ^ 3 + 1 / N ^ 26 := by field
    _ ≤ N ^ 13 * (N ^ 11 * (1 / N ^ 25 + 3 / N ^ 28)) + 1 / N ^ 3 + 1 / N ^ 26 := by gcongr
    _ = 1 / N ^ 1 + 3 * (1 / N ^ 4) + 1 / N ^ 3 + 1 / N ^ 26 := by field_simp
    _ ≤ _ := by linarith only [small 1, small 3, small 4, small 26]

/-- Lemma 2.12 turns the bound for `GIVP` into a bound for `SIVP`. -/
theorem mul_eta_le_of_le (h : HasIndependentColumns B) (h0 : 0 < α) (hε : 0 < ε) {c : ℝ}
    (le : 2 * √2 * √(log (2 * n * (1 + 1 / ε)) / π) ≤ c) :
    2 * √2 * n / α * smoothingParameter ε (latticeOf B) ≤ c * n / α * successiveMinimum (latticeOf B) n :=
  calc _ ≤ 2 * √2 * n / α * (√(log (2 * n * (1 + 1 / ε)) / π) * successiveMinimum (latticeOf B) n) := by
        gcongr
        exact eta_le_lam h hε
    _ = 2 * √2 * √(log (2 * n * (1 + 1 / ε)) / π) * n / α * successiveMinimum (latticeOf B) n := by ring
    _ ≤ _ := by gcongr

/-- The choice `ε = (n + m + 12)^-50` in Lemma 2.12. -/
theorem mul_eta_le (h : HasIndependentColumns B) (h0 : 0 < α) :
    2 * √2 * n / α * smoothingParameter (1 / (n + m + 12) ^ 50) (latticeOf B) ≤
      factor n m α * successiveMinimum (latticeOf B) n := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = n + m + 12 := ⟨_, rfl⟩
  have hn : n ≤ N := hN ▸ mod_cast (by omega)
  have twelve : 12 ≤ N := hN ▸ mod_cast (by omega)
  have log_le : log (2 * n * (1 + 1 / (1 / N ^ 50))) ≤ 52 * log N := by
    rcases n.eq_zero_or_pos with rfl | hp
    · simpa using log_nonneg (x := N) (by linarith)
    have power : 2 * n * (1 + N ^ 50) ≤ N ^ 52 :=
      calc _ ≤ 2 * N * (N ^ 50 + N ^ 50) := by
            gcongr
            exact one_le_pow₀ (by linarith)
        _ = 4 * N ^ 51 := by ring
        _ ≤ N * N ^ 51 := by
            gcongr
            linarith
        _ = _ := by ring
    rw [one_div_one_div]
    exact (log_le_log (by positivity) power).trans_eq (by simp)
  have root_le : 2 * √2 * √(log (2 * n * (1 + 1 / (1 / N ^ 50))) / π) ≤ 12 * √(log N) :=
    calc _ ≤ 2 * √2 * √(52 * log N / π) := by gcongr
      _ = 2 * √2 * √(52 / π) * √(log N) := by
        rw [mul_div_right_comm, sqrt_mul (by positivity), mul_assoc _ _ (√(log N))]
      _ ≤ _ := by
        gcongr
        interval
  rw [factor, ← hN, mul_right_comm 12]
  exact mul_eta_le_of_le h h0 (by positivity) root_le

/-- The choice `ε = 2^-n`. -/
theorem gapFailure_le (large : Large n m k κ 64) : gapErr n (distance n m k κ (2⁻¹ ^ n)) ≤ 1 / 3 := by
  obtain ⟨N, -, rank, twelve, sum, dim, reps⟩ := large.exists_size
  have one_le : 1 ≤ N := le_trans (by norm_num) twelve
  have root : √(2⁻¹ ^ n) ≤ 1 / N ^ 32 := sqrt_le_iff.2 ⟨by positivity, by
    rw [inv_pow, one_div_pow, ← pow_mul, ← one_div]
    gcongr⟩
  have half : (1 : ℝ) / 2 ^ n ≤ 1 / N ^ 32 :=
    one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ one_le (by norm_num)).trans dim)
  have quarter : (1 : ℝ) / 4 ^ n ≤ 1 / N ^ 32 := (quarter_pow_le_half_pow n).trans half
  have constant := constant_le twelve
  have witnesses : (256 : ℝ) ≤ N ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) twelve 3)
  have small (k) : 1 / N ^ k ≤ 1 / 12 ^ k := by gcongr
  replace reps := reps.trans (div_le_div_of_nonneg_left zero_le_two (by positivity)
    (pow_le_pow_right₀ one_le (by norm_num : 32 ≤ 64)))
  rw [gapErr, distance, add_assoc _ (1 / √2 ^ κ), div_eq_mul_one_div (_ + 3)]
  calc _ ≤ N * (N ^ 3 * N ^ 4 * (2 ^ 30 * (3 * N) ^ 9 * (1 / N ^ 32 + 1 / N ^ 32 + 2 / N ^ 32)) +
        (N ^ 3 * N ^ 4 + 3) * (1 / N ^ 32)) := by gcongr
    _ = 2 ^ 30 * 3 ^ 9 * (4 / N ^ 15) + 1 / N ^ 24 + 3 * (1 / N ^ 31) := by field
    _ ≤ N ^ 13 * (4 / N ^ 15) + 1 / N ^ 24 + 3 * (1 / N ^ 31) := by gcongr
    _ = 4 * (1 / N ^ 2) + 1 / N ^ 24 + 3 * (1 / N ^ 31) := by field_simp
    _ ≤ _ := by linarith only [small 2, small 24, small 31]

/-- Theorem 3.1 for the real rate; `2^-κ` is kept for the approximation by a program. -/
theorem Setting.samplesSmooth [NeZero q] {W : Solver n m q p} (h : Setting α a W) (hk : k ≤ 20000 * κ) (hε : 0 < ε) {O}
    (law : DgsLaw k κ a W O) : SamplesSmooth α ε (distance n m k κ ε - 1 / 2 ^ κ) O := fun B w hB wide =>
  (law.samplesSmooth h.n_pos h.pos hε h.le_one h.large_rate h.solves B w hB
    ((h.div_le (mul_nonneg (sqrt_nonneg _) (Euclid.eta_nonneg ..))).trans_lt wide)).trans
      (le_sub_iff_add_le.2 (dgsErr_add_le hε.le hk))

end

/-! ## On the trusted machine -/

open Common Cryptography Real Filter
open Euclid (smoothingParameter)
open Process hiding log

section
variable {n m q p k κ : ℕ} {α ε : ℝ} {a : ℚ}

/-- The programs carry out `dgs`, `givp` and `gapSvp` with the quantum steps of Theorem 3.1. -/
abbrev Runs {M : Type 1} (R : Access M) (P₁ P₂ P₃ : M) {Z : Type} [Enc Z] (u : ℕ) (z : Z) (k κ : ℕ) (a : ℚ)
    (W : Solver n m q p) : Prop :=
  Carries R P₁ P₂ P₃ u z κ (DgsLaw k κ a W)

/-- Reg09 Theorem 3.1, the law of the samples. -/
theorem Setting.accurate [NeZero q] {W : Solver n m q p} (h : Setting α a W) (hk : k ≤ 20000 * κ) :
    Accurate κ (DgsLaw k κ a W) (· < ·) α (distance n m k κ) where
  n_pos := h.n_pos
  α_pos := h.α_pos
  le_one := h.lt.le
  of_lt := id
  le := le_of_lt
  small := le_of_distance_lt_one
  near hε law hB wide := h.samplesSmooth hk hε law _ _ hB wide

namespace Runs

variable [NeZero q] {W : Solver n m q p} {M : Type 1} {R : Access M} {P₁ P₂ P₃ : M} {Z : Type} [Enc Z]
  {u : ℕ} {z : Z} {δ r : ℝ} (run : Runs R P₁ P₂ P₃ u z k κ a W) (h : Setting α a W) (hk : k ≤ 20000 * κ)
include run h hk

/-- Reg09 Theorem 3.1 -/
theorem samples (hε : 0 < ε) (hδ : distance n m k κ ε ≤ δ) :
    R.Samples P₁ u z n (√(2 * n) * smoothingParameter ε · / α < ·) δ :=
  Carries.samples run (h.accurate hk) hε hδ

/-- Reg09 Theorem 3.1 with Lemma 3.17 -/
theorem givp (hε : 0 < ε) (hr : r ≤ 1 - givpErr n (distance n m k κ ε)) :
    R.Solves P₂ u z (GIVP n (2 * √2 * n / α) (smoothingParameter ε)) r :=
  Carries.givp run (h.accurate hk) hε (.refl _) hr

/-- Reg09 Theorem 3.1 with Lemmas 3.17 and 2.12, for `ε = (n + m + 12)^-50` -/
theorem sivp (le : Large n m k κ 28) : R.Solves P₂ u z (SIVP n (factor n m α)) (2 / 3) :=
  Carries.givp run (h.accurate hk) (by positivity) (sub_SIVP_GIVP fun _ hB => mul_eta_le hB h.α_pos)
    (by linarith only [failure_le le])

/-- Reg09 Theorem 3.1 with Lemma 3.20 -/
theorem gapSvp (hr : r ≤ 1 - gapErr n (distance n m k κ (2⁻¹ ^ n))) :
    R.Solves P₃ u z (GapSVP n (100 * √2 * n / α)) r :=
  Carries.gapSvp run (h.accurate hk) hr

end Runs

end

section
variable {Γ : Ctx} {n m q p k κ : Γ.ι → ℕ} {a : Γ.ι → ℚ} (hn : PolyU Γ n) (hm : PolyU Γ m)
  (hq : Poly Γ q) (hp : PolyU Γ p) (hk : PolyU Γ k) (hκ : PolyU Γ κ) (ha : Poly Γ a)

include hn hm hq hk hκ ha in
/-- The text of Theorem 3.1; with `𝒪`, the decoder `D` is that of Lemma 3.4 for `solver 𝒪`. -/
theorem sampler_dgs [∀ i, NeZero (q i)] {I O : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (O i)] {D}
    {solver : ∀ i, RandomFunction (I i) (fun _ => O i) → Solver (n i) (m i) (q i) (p i)}
    (law : ∀ i 𝒪 x y, HasIndependentColumns x.B → (D i x y).party.call 𝒪 =
      (decoder (m i) (q i) (p i) (k i) (κ i) (a i) x.B x.ξ y).call (solver i 𝒪)) :
    Sampler Γ n κ (fun i => 1 ≤ n i ∧ 0 < a i)
      (fun i 𝒪 B ξ y => (decoder (m i) (q i) (p i) (k i) (κ i) (a i) B ξ y).call (solver i 𝒪))
      (fun i => dgs (m i) (q i) (k i) (κ i) (a i)) D fun i => dgsText (m i) (q i) (k i) (κ i) (a i) where
  prec := hκ
  rank _ := And.left
  samples := effT_dgs hn.weaken hm.weaken hq.weaken hk.weaken hκ.weaken ha.weaken Poly.var.fst Poly.var.snd
    fun p => p.2.2.2.1
  party _ _ _ := rfl
  asks _ _ _ _ _ good pos := asks_dgs good.1 good.2 pos
  heads := (small_heads hn.weaken hq.weaken hκ.weaken ha.weaken Poly.var.fst Poly.var.snd).mono
    fun _ _ ⟨_, _, o, e⟩ => have ⟨basis, prec, _, j, lt, width⟩ := dgs_asked o
      ⟨j, lt, by rw [e, Query.head, basis, prec, width]⟩
  out _ _ _ _ good := out_dgs good.1
  decodes := law

include hn hm hq hp hk hκ ha in
/-- The decoder of Lemma 3.4 runs in polynomial time. -/
private theorem decoder_solver [∀ i, NeZero (q i)] : Decoder Γ (n := n) (fun _ => reading) (fun _ => 0)
    fun i x => decoderText (m i) (q i) (p i) (k i) (κ i) (a i) x.B x.ξ := by
  have idle := poly_zero_samples hn hm hq ((Poly.const 2).nat_pow hp)
  exact ⟨.reading (PolyDec.pi (.fin hn) (.zmod hq)).weaken .var, by size, idle, fun le hx basis hy valid =>
    effT_decoder (hn.le le) (hm.le le) (hq.le le) (hp.le le) (hk.le le) (hκ.le le) (ha.le le) basis
      (poly_parts hx).2.2.2 hy fun j => (valid j).basis⟩

end

/-- The parameters of the statement on circuits. -/
private structure Par : Type where
  (n m q p k κ : ℕ)
  a : ℚ
  pos : NeZero q

attribute [local instance] Par.pos

/-- The parameters are given; the numbers among them, but for the modulus, bound the time. -/
private abbrev Par.ctx : Ctx :=
  told (fun x : Par => x.n + x.m + x.p + x.k + x.κ) fun x => (x.n, x.m, x.q, x.p, x.k, x.κ, x.a)

private theorem Par.polys : PolyU ctx Par.n ∧ PolyU ctx Par.m ∧ Poly ctx Par.q ∧ PolyU ctx Par.p ∧ PolyU ctx Par.k ∧
    PolyU ctx Par.κ ∧ Poly ctx Par.a := by
  have given : Poly ctx fun x => (x.n, x.m, x.q, x.p, x.k, x.κ, x.a) := poly_told.2
  have modulus : Poly ctx fun x => (x.q, x.p, x.k, x.κ, x.a) := given.snd.snd
  have reps : Poly ctx fun x => (x.k, x.κ, x.a) := modulus.snd.snd
  exact ⟨polyU_told given.fst (by omega), polyU_told given.snd.fst (by omega), modulus.fst,
    polyU_told modulus.snd.fst (by omega), polyU_told reps.fst (by omega), polyU_told reps.snd.fst (by omega),
    reps.snd.snd⟩

section
variable {m : ℕ → ℕ} (hm : PolyBounded m)
include hm

/-- The printed numbers of repetitions: `k = κ = n`. -/
private theorem negligible_distance (ε : ℕ → ℝ) (hε : Crypto.Negligible ε) :
    Crypto.Negligible fun n => distance n (m n) n n (ε n) := by
  have root : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have tests : Crypto.Negligible fun n : ℕ => exp (-n / 40000) := by asymp
  negl [distance]

theorem eventually_large (c : ℕ) : ∀ᶠ n in atTop, Large n (m n) n n c := by
  have root : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have sizes : ∀ᶠ n : ℕ in atTop,
      (n + m n + 12) ^ c ≤ 2 ^ n ∧ 1 / √2 ^ n + exp (-n / 40000) ≤ 2 / (n + m n + 12) ^ c := by asymp
  exact sizes.mono fun n sizes => ⟨by omega, sizes.1, sizes.2⟩

end

section
variable {m q p : ℕ → ℕ} [∀ n, NeZero (q n)] {α : ℕ → ℝ} {a : ℕ → ℚ} {W : ∀ n, Solver n (m n) (q n) (p n)}

/-- The printed form: `n` repetitions, negligible errors. -/
private theorem reaches {M : Type 1} {R : ℕ → Access M} {Z : Type} [Enc Z] {u : ℕ → ℕ} {z : ℕ → Z} {P P' P'' : M}
    (hm : PolyBounded m) (run : ∀ n, Setting (α n) (a n) (W n) → Runs (R n) P P' P'' (u n) (z n) n n (a n) (W n)) :
    Reaches R u z (fun n => Setting (α n) (a n) (W n)) (· < ·) α (fun n => factor n (m n) (α n)) P P' P'' :=
  have reps (n : ℕ) : n ≤ 20000 * n := by omega
  Carries.reaches run (fun n h => h.accurate (reps n)) (negligible_distance hm)
    ((eventually_large hm 28).mono fun n large h => (run n h).sivp h (reps n) large)

end

/-- Reg09 Theorem 3.1 and its corollaries, by programs that follow the printed algorithms. -/
theorem exists_asPrinted (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s₁ : MadeBoxAfter) (s₂ : MadeBoxAfter) (s₃ : MadeBoxAfter), AsPrinted 𝒢.Gate s₁.prog s₂.prog s₃.prog := by
  have := fits.kitted
  obtain ⟨cnot, _⟩ := Gates.Kitted.exists_cnot (G := 𝒢.Gate)
  obtain ⟨hn, hm, hq, hp, hk, hκ, ha⟩ := Par.polys
  have given : Poly (.given fun x : Par => (x.n, x.m, x.q, x.p, x.k, x.κ, x.a)) fun x =>
      (x.n, x.m, x.q, x.p, x.k, x.κ, x.a) := .given
  obtain ⟨s₁, s₂, s₃, H⟩ := Sampler.exists_follow (G := 𝒢.Gate)
    (sampler_dgs hn hm hq hk hκ ha (solver := fun _ W => W) fun _ _ _ _ _ => rfl)
    (decoder_solver hn hm hq hp hk hκ ha) (fun _ => reads_orc) (by poly)
  have runs {n m q p} k κ [pos : NeZero q] {α a} (b : QBox 𝒢.Gate) (h : Setting α a (b.orc : Solver n m q p)) :=
    (H ⟨n, m, q, p, k, κ, a, pos⟩ ⟨h.n_pos, h.pos⟩).2 b
  refine ⟨s₁, s₂, s₃, ⟨s₁.untold, s₂.untold, s₃.untold⟩, fun n m q p k κ _ α a b h hk => ?_,
    fun m q p _ α a b bounded => reaches bounded fun n => runs n n (b n),
    cnot, inferInstance, inferInstance, fun n m q p k κ pos a hn ha => (H ⟨n, m, q, p, k, κ, a, pos⟩ ⟨hn, ha⟩).1⟩
  have run : Runs _ _ _ _ _ _ k κ a b.orc := runs k κ b h
  exact ⟨fun _ hε => run.samples h hk hε le_rfl, fun _ hε => run.givp h hk hε le_rfl, run.sivp h hk,
    run.gapSvp h hk le_rfl, fun large => run.gapSvp h hk (by linarith only [gapFailure_le large])⟩

variable {m q p : ℕ → ℕ} [∀ n, NeZero (q n)] (α : ℕ → ℝ) {a : ℕ → ℚ} {W : ∀ n, Solver n (m n) (q n) (p n)}
  (bounded : PolyBounded m)
include bounded

/-- Reg09 Theorem 3.1 for a uniform solver, whose runs are the texts `R`. -/
private theorem exists_reachedBy {runs} {R} (given : Delivers (.given (handed m q p a)) R fun y => W y.1 y.2)
    (hR : ∀ n s, runs n s (R ⟨n, s⟩)) :
    ∃ᵈ (s₁ : MadeQAfter) (s₂ : MadeQAfter) (s₃ : MadeQAfter), ReachedBy (s₁.qalg, s₂.qalg, s₃.qalg) α a W runs := by
  let Γ := told (fun n => n + m n + p n) fun n => (n, m n, q n, p n, a n)
  have numbers : Poly Γ fun n => (n, m n, q n, p n, a n) := poly_told.2
  have modulus : Poly Γ fun n => (q n, p n, a n) := numbers.snd.snd
  have hn : PolyU Γ fun n => n := polyU_told numbers.fst (by omega)
  have hm : PolyU Γ m := polyU_told numbers.snd.fst (by omega)
  have hq : Poly Γ q := modulus.fst
  have hp : PolyU Γ p := polyU_told modulus.snd.fst (by omega)
  have ha : Poly Γ a := modulus.snd.snd
  obtain ⟨s₁, s₂, s₃, H⟩ := (sampler_dgs hn hm hq hn hn ha (solver := fun _ W => W)
    fun _ _ _ _ _ => rfl).exists_running (decoder_solver hn hm hq hp hn hn ha)
    (R := fun n s => R ⟨n, s⟩) (W := W) (given.le (le_handed hn hm hq hp ha)) (polyDec_samples hn hm hq hp)
  have input := Poly.given (x := fun n => (n, m n, q n, p n, a n))
  have bound : Poly (.given fun n => (n, m n, q n, p n, a n)) fun n : ℕ => n + m n + p n :=
    (input.fst.nat_add input.snd.fst).nat_add input.snd.snd.snd.fst
  obtain ⟨s₁, s₂, s₃, H⟩ := exists_untold (n := fun n => n) (Ξ := fun n => List (Coef n))
    (R := fun n s => R ⟨n, s⟩) (I := fun n => Samples (ZMod (q n)) (ZMod (2 ^ p n)) (m n) n)
    (O := fun n => Secret n (q n)) bound s₁ s₂ s₃ fun n => H n
  exact ⟨s₁, s₂, s₃, rfl, rfl, rfl, _, hR, reaches bounded fun n setting => (H n ⟨setting.n_pos, setting.pos⟩).2,
    fun n pos pos' => (H n ⟨pos, pos'⟩).1⟩

/-- The programs for a classical solver. -/
theorem exists_reachedClassical {t : Code} (ht : t.Samples (handed m q p a) fun y => W y.1 y.2) :
    ∃ᵈ (s₁ : MadeQAfter) (s₂ : MadeQAfter) (s₃ : MadeQAfter), ReachedBy (s₁.qalg, s₂.qalg, s₃.qalg) α a W fun n s =>
      t.Draw (handed m q p a ⟨n, s⟩) :=
  have ⟨_, given, runs⟩ := ht.exists_delivers
  exists_reachedBy α bounded given fun n s => runs ⟨n, s⟩

/-- The programs for a quantum solver. -/
theorem exists_reachedQuantum {g f : Code} (h : QPTBy g f (handed m q p a) fun y => W y.1 y.2) :
    ∃ᵈ (s₁ : MadeQAfter) (s₂ : MadeQAfter) (s₃ : MadeQAfter), ReachedBy (s₁.qalg, s₂.qalg, s₃.qalg) α a W fun n s =>
      RunQ g f (handed m q p a ⟨n, s⟩) :=
  have told := (Poly.given (x := handed m q p a)).fst
  have ⟨_, given, runs⟩ :=
    h.exists_delivers .refl (PolyDec.pi (.fin (.of_unary told.fst)) (.zmod told.snd.snd.fst)).option
  exists_reachedBy α bounded given fun n s => runs ⟨n, s⟩

end QL.Reg09
