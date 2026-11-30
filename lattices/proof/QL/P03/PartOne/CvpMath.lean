/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.PartOne
import QL.Analysis.Asymp.Tactic.Rules
public import QL.Prob.Test.Planted
public import QL.Text.Party.Near
import QL.Lattice.Lwe.SIS
import QL.Num.Logs.Basic
import QL.Prob.Hash.SubsetSums

/-! # Paper 3, Section 12: the probabilities and the numbers in the proof of Corollary 12.1; Remarks 12.2, 12.3;
two claims on SIS after Corollary 5.2 -/

public section

namespace QL.P03

open QL.Common Matrix Real Filter

attribute [sign] CvpParams

variable {n m q g : ℕ}

/-! ## The probabilities -/

/-- PAPER. P03 Section 12: the advantage given `A` is at least `δ/2` with probability at least `δ/2`. -/
theorem half_le_pr_gap {α β : Type} {δ : ℝ} (μ : PMF α) (ν ν' : α → PMF β) (acc : α × β → PMF Bool)
    (h : δ ≤ Cryptography.testAdvantage acc (μ.bind fun A => (ν A).map (A, ·)) (μ.bind fun A => (ν' A).map (A, ·))) :
    δ / 2 ≤ μ.prob {A | δ / 2 ≤ Cryptography.testAdvantage (fun b => acc (A, b)) (ν A) (ν' A)} := by
  set S := {A | δ / 2 ≤ Cryptography.testAdvantage (fun b => acc (A, b)) (ν A) (ν' A)}
  rcases le_total δ 0 with nonpos | nonneg
  · linarith [μ.pr_nonneg S]
  have accept (ν : α → PMF β) : Cryptography.acceptProbability ((μ.bind fun A => (ν A).map (A, ·)).bind acc) =
      μ.expectation fun A => Cryptography.acceptProbability ((ν A).bind fun b => acc (A, b)) := by
    simp only [Cryptography.acceptProbability, PMF.bind_bind, PMF.pr_bind μ, PMF.bind_map, Function.comp_def]
  let gap (A : α) := Cryptography.testAdvantage (fun b => acc (A, b)) (ν A) (ν' A)
  have le_one (A) : gap A ≤ 1 := (Cryptography.adv_le_tv ..).trans (PMF.tv_le_one ..)
  have mean : δ ≤ μ.expectation gap := by
    rw [Cryptography.testAdvantage, Cryptography.signedAdvantage, accept, accept, ← PMF.HasEx.ex_sub] at h
    exact h.trans (PMF.abs_ex_le_ex fun _ _ => le_rfl)
  have markov : μ.expectation gap ≤ δ / 2 + μ.prob S :=
    PMF.ex_le_add_pr le_one (by positivity) fun A _ small => (not_le.1 small).le
  linarith

/-- PAPER. P03 Section 5.1: the vector `x` is a solution of the instance `Aᵀ mod q` of SIS. -/
theorem shortKernel_iff {A : Matrix (Fin m) (Fin n) ℤ} {β : ℝ} {x : Fin m → ℤ} :
    ShortKernel q A β x ↔ (SIS n m q β).IsSolution (Aᵀ.map (↑)) x := by
  have cast j : ((Aᵀ.map (↑) : Matrix _ _ (ZMod q)) *ᵥ fun j => (x j : ZMod q)) j = (Aᵀ *ᵥ x) j := by
    simp [mulVec, dotProduct]
  simp only [ShortKernel, SIS.sol_iff, funext_iff (g := (0 : Fin n → ZMod q)), cast, Pi.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum, Int.cast_pow]
  tauto

/-- PAPER. P03 Section 5.1: the bound `β = Q/α` excludes the vectors of `q ℤ^m ∖ 0` if and only if `α q > Q`. -/
theorem excludes_iff {α Q : ℝ} (hm : 1 ≤ m) (hα : 0 < α) :
    (∀ y : Fin m → ℤ, y ≠ 0 → Q / α < √(∑ i, ((q * y i : ℤ) : ℝ) ^ 2)) ↔ Q < α * q := by
  rw [mul_comm, ← div_lt_iff₀ hα]
  refine ⟨fun h => (h (Pi.single ⟨0, hm⟩ 1) (by simp)).trans_eq ?_, fun h y hy => h.trans_le ?_⟩
  · rw [Finset.sum_eq_single ⟨0, hm⟩ (fun i _ ne => by simp [ne]) (by simp)]
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    have one_le : (1 : ℝ) ≤ y i ^ 2 := mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hi)
    apply le_sqrt_of_sq_le
    calc (q : ℝ) ^ 2 ≤ ((q * y i : ℤ) : ℝ) ^ 2 := by
          push_cast
          nlinarith [sq_nonneg (q : ℝ)]
      _ ≤ _ := Finset.single_le_sum (f := fun i => ((q * y i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem ShortKernel.sis [NeZero q] {A : Matrix (Fin n) (Fin m) (ZMod q)} {r β : ℝ} {x : Fin m → ℤ}
    (h : ShortKernel q (liftT A) r x) (le : r ≤ β) : (SIS n m q β).IsSolution A x := by
  have reduced : (liftT A)ᵀ.map (↑) = A := by
    ext
    simp [liftT]
  exact reduced ▸ shortKernel_iff.1 ⟨h.1, h.2.1, h.2.2.trans le⟩

section
variable [NeZero q]

/-- Proof of Corollary 12.1 (a): `δ(𝐀) ≥ δ/2` with probability at least `δ/2`. -/
theorem half_le_pr_key [NeZero g] {α δ : ℝ} {acc : Keys n m q g → PMF Bool}
    (h : δ ≤ Cryptography.testAdvantage acc (keyLaw n m q g α) (uniformLaw _)) :
    δ / 2 ≤ (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).prob
      {A | δ / 2 ≤ Cryptography.testAdvantage (fun b => acc (A, b)) (rounded q g α (liftT A))
        (uniformLaw _)} := by
  rw [keyLaw, show uniformLaw (Keys n m q g) = _ from PMF.uniform_prod] at h
  exact half_le_pr_gap _ _ (fun _ => uniformLaw _) acc h

/-- An encryption under a uniform key is within `ε` of a uniform ciphertext, by [Reg09, Claim 5.3] for `ℤ_q^(n+1)`. -/
private theorem tv_encrypt_le (μ : Bool) : ((uniformLaw (Keys n m q 1)).bind (encrypt μ)).totalVariation
    ((uniformLaw _).bind fun k => (uniformLaw _).map (k, ·)) ≤ hashErr n m q := by
  let G := (Fin n → ZMod q) × ZMod (1 * q)
  let columns : Keys n m q 1 ≃ (Fin m → G) :=
    ⟨fun k i => (k.1.col i, k.2 i), fun g => (.of fun j i => (g i).1 j, fun i => (g i).2), fun _ => rfl, fun _ => rfl⟩
  let shift : G := (0, (μ.toNat * (q / 2) : ℕ))
  let sums (g : Fin m → G) := (uniformLaw (Fin m → Bool)).map fun r => ∑ i, (r i).toNat • g i
  have encrypt_eq (k) : encrypt μ k = ((sums (columns k)).map (· + shift)).map (k, ·) := by
    rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext (funext fun j => ?_) ?_)) <;>
      simp [viewOf, columns, shift, G, Prod.fst_sum, Prod.snd_sum, mulVec, dotProduct, mul_comm] <;> rfl
  have card : Fintype.card G = q ^ (n + 1) := by simp [G, pow_succ]
  have claim : (uniformLaw _).expectation (fun k => (sums (columns k)).totalVariation (uniformLaw G)) ≤
      hashErr n m q := by
    rw [← PMF.ex_map_eq _ columns fun g => (sums g).totalVariation (uniformLaw G),
      PMF.map_uniform_of_bijective columns.bijective]
    refine PMF.ex_tv_subsetSum_le.trans ?_
    rw [card, Fintype.card_fin, hashErr, Nat.cast_pow]
    linarith [sqrt_nonneg ((q : ℝ) ^ (n + 1) / 2 ^ m)]
  have shifted (k) : ((sums (columns k)).map (· + shift)).totalVariation (uniformLaw G) ≤
      (sums (columns k)).totalVariation (uniformLaw G) := by
    exact (congrArg _ (PMF.map_add_right_uniform shift).symm).trans_le (PMF.tv_map_le ..)
  rw [funext encrypt_eq, PMF.tv_bind_prod]
  exact (PMF.ex_le_ex fun k _ => shifted k).trans claim

/-- Proof of Corollary 12.1 (b): the test encrypts a uniform bit with its input as the key, and accepts if the given
circuit answers this bit. -/
theorem le_adv_guessing {acc : Views n m q → PMF Bool} {ν : PMF (Keys n m q 1)} {δ : ℝ}
    (h : 2 * δ + 2 * hashErr n m q ≤ Cryptography.testAdvantage acc (ν.bind (encrypt false)) (ν.bind (encrypt true))) :
    δ ≤ Cryptography.testAdvantage (Cryptography.guessing encrypt acc) ν (uniformLaw _) := by
  have keys : δ + hashErr n m q ≤ |Cryptography.acceptProbability (ν.bind (Cryptography.guessing encrypt acc)) -
      1 / 2| := by
    linarith [Cryptography.abs_acc_guessing encrypt acc ν]
  have uniform :
      |Cryptography.acceptProbability ((uniformLaw _).bind (Cryptography.guessing encrypt acc)) - 1 / 2| ≤
        hashErr n m q := by
    grw [Cryptography.abs_acc_guessing, Cryptography.adv_le_tv, PMF.tv_triangle, tv_encrypt_le false, PMF.tv_comm,
      tv_encrypt_le true, add_self_div_two]
  exact le_of_add_le_add_right (keys.trans ((abs_sub_le ..).trans (add_le_add le_rfl uniform)))

end

/-! ## The numbers; `c` is the constant of Corollary 5.2, `c'` that of Theorem 4.6 or 4.5 -/

/-- The constant of Corollary 12.1. -/
@[expose] def cvpConst (c c' : ℕ) : ℕ := 8 * (c' + 1) * (4 * c + 1) ^ 2

variable {C c c' : ℕ} {α2 δ : ℚ}

/-- `β` is at least the bound of Corollary 5.2 for `δ/2`. -/
theorem le_beta (hm : 1 ≤ m) (hα : 0 < α2) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    c * √m * log (2 * m / (δ / 2 : ℚ)) / √α2 ≤ √(betaSq c m α2 δ) := by
  have log_le : log (2 * m / (δ / 2 : ℚ)) ≤ ceilLog (4 * m / δ) := by logs [le_two_pow_ceilLog (4 * m / δ)]
  calc _ ≤ √((c ^ 2 * m * ceilLog (4 * m / δ) ^ 2 : ℕ) / α2 : ℚ) := by grw [log_le]; logs
    _ ≤ _ := sqrt_le_sqrt (Rat.cast_le_natCeil _)

namespace CvpParams

section
variable (h : CvpParams C n m q α2 δ)
include h

private theorem two_le_div : 2 ≤ (m / δ : ℝ) := by num [h.m2, h.δ0, h.δ1]

@[sign] theorem one_le_logb : 1 ≤ logb 2 (m / δ) := Real.one_le_logb h.two_le_div

private theorem sqrt_pos : (0 : ℝ) < √α2 := Real.sqrt_pos.2 (mod_cast h.α0)

private theorem clog_mem : 1 ≤ ceilLog (4 * m / δ) ∧ ceilLog (4 * m / δ) ≤ 4 * logb 2 (m / δ) := by
  logs [h.two_le_div, h.δ0, ceilLog_rat_bounds (q := 4 * m / δ) (by num [h.m2, h.δ0, h.δ1])]

/-- `1 ≤ β` -/
theorem one_le_betaSq (hc : 1 ≤ c) : 1 ≤ betaSq c m α2 δ := by
  obtain ⟨clog_pos, -⟩ := h.clog_mem
  exact Nat.ceil_pos.2 (div_pos (by num [h.m2]) h.α0)

/-- `β ≤ C' √m lg(m/δ) / α` -/
theorem sqrt_betaSq_le (hc : 1 ≤ c) : √(betaSq c m α2 δ) ≤ (4 * c + 1) * √m * logb 2 (m / δ) / √α2 := by
  have lg : 1 ≤ logb 2 (m / δ) := h.one_le_logb
  have α_le : (α2 : ℝ) ≤ m * logb 2 (m / δ) ^ 2 := by logs [h.α1]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ (((c ^ 2 * m * ceilLog (4 * m / δ) ^ 2 : ℕ) / α2 : ℚ) : ℝ) + 1 :=
        Rat.natCeil_le_cast_add_one (div_nonneg (Nat.cast_nonneg _) h.α0.le)
    _ ≤ (16 * c ^ 2 + 1) * m * logb 2 (m / δ) ^ 2 / α2 := by
      grw [Rat.cast_div, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow, h.clog_mem.2]
      logs
    _ ≤ _ := by logs [(16 * c ^ 2 + 1 : ℝ) ≤ (4 * c + 1) ^ 2]

/-- `β ≤ q/2` and `ω ≥ 3/4` -/
theorem beta_le_half (hc : 1 ≤ c) (hC : 2 * (4 * c + 1) ≤ C) :
    √(betaSq c m α2 δ) ≤ q / 2 ∧ 3 / 4 ≤ 1 - (betaSq c m α2 δ : ℝ) / q ^ 2 := by
  have half : √(betaSq c m α2 δ) ≤ q / 2 := (h.sqrt_betaSq_le hc).trans (by logs [h.wide, h.one_le_logb])
  have quarter : (betaSq c m α2 δ : ℝ) / q ^ 2 ≤ 1 / 4 := by logs
  exact ⟨half, by linarith⟩

/-- `lg(4 n m β / δ) = O(lg(n m / (α δ)))` -/
private theorem logb_mul_beta_le (hc : 1 ≤ c) : logb 2 (n * m * (betaSq c m α2 δ).sqrt / (δ / 4 : ℚ) : ℝ) ≤
    7 * (4 * c + 1) * logb 2 (n * m / (√α2 * δ)) := by
  have floor_le := nat_sqrt_le_real_sqrt.trans (h.sqrt_betaSq_le hc)
  have lg_le : logb 2 (m / δ) ≤ m / δ := logb_le_self (by positivity)
  have arg_le : (n * m * (betaSq c m α2 δ).sqrt / (δ / 4 : ℚ) : ℝ) ≤ 4 * (4 * c + 1) * (n * m / (√α2 * δ)) ^ 3 := by
    logs [h.α1, h.δ1, h.one_le_logb]
  have two_le : (2 : ℝ) ≤ n * m / (√α2 * δ) := by logs [h.α1, h.δ1]
  have floor_pos : 0 < (betaSq c m α2 δ).sqrt := Nat.sqrt_pos.2 (h.one_le_betaSq hc)
  generalize (n * m / (√α2 * δ) : ℝ) = y at *
  grw [logb_two_le_logb (by num [h.n2, h.m2]) arg_le]
  logs [logb_le_self (x := 4 * (4 * c + 1)) (by positivity), 1 ≤ logb 2 y]

end

variable (h : CvpParams (cvpConst c c') n m q α2 δ) (hc : 1 ≤ c)
include h hc

private theorem mul_le {X Y : ℝ} (hX : X ≤ (8 * (4 * c + 1)) ^ 2 * (n * Y)) :
    c' * √(betaSq c m α2 δ) * √X ≤ cvpConst c c' * √(n * m * Y) * logb 2 (m / δ) / √α2 := by
  have root_le : √X ≤ 8 * (4 * c + 1) * √(n * Y) := by
    grw [hX, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  grw [root_le, h.sqrt_betaSq_le hc, mul_comm (n : ℝ) m, mul_assoc (m : ℝ), sqrt_mul m.cast_nonneg]
  logs [h.one_le_logb, cvpConst]

/-- The approximation factor of Theorem 4.6 is as stated in Corollary 12.1. -/
theorem factor_le : c' * √(betaSq c m α2 δ) * √(n * logb 2 (n * m * (betaSq c m α2 δ).sqrt / (δ / 4 : ℚ)) /
    (1 - (betaSq c m α2 δ : ℝ) / q ^ 2)) ≤ cvpFactor (cvpConst c c') n m √α2 δ := by
  have omega_ge : 3 / 4 ≤ 1 - (betaSq c m α2 δ : ℝ) / q ^ 2 :=
    (h.beta_le_half hc (by unfold cvpConst; nlinarith)).2
  have lg : 0 ≤ logb 2 (n * m / (√α2 * δ)) := by logs [h.α1, h.δ1]
  refine h.mul_le hc ((div_le_iff₀ (by linarith)).2 ?_)
  grw [h.logb_mul_beta_le hc, ← omega_ge]
  logs

/-- For Remark 12.2: the hypothesis of Theorem 4.5 on `q`, and the factor. -/
theorem wide_le (hw : cvpConst c c' * √(n * m * logb 2 n) * logb 2 (m / δ) ≤ √α2 * q) :
    c' * √(betaSq c m α2 δ) * √(n * logb 2 n) ≤ q ∧
      c' * √(betaSq c m α2 δ) * √(n * logb 2 (n * m / (δ / 4 : ℚ))) ≤ wideFactor (cvpConst c c') n m √α2 δ := by
  have lg : 1 ≤ logb 2 (n * m / δ : ℝ) := by logs [h.δ1]
  refine ⟨(h.mul_le hc (Y := logb 2 n) (by logs)).trans ((div_le_iff₀' h.sqrt_pos).2 hw), h.mul_le hc ?_⟩
  logs [logb 2 (n * m / (δ / 4 : ℚ)) ≤ 3 * logb 2 (n * m / δ : ℝ)]

end CvpParams

/-! ## Regev's parameters -/

theorem sqrt_regevAlphaSq (n : ℕ) : √(regevAlphaSq n) = 1 / (√n * Nat.clog 2 n ^ 2) := by
  rw [sqrt_eq_iff_mul_self_eq (by unfold regevAlphaSq; positivity) (by positivity), regevAlphaSq, div_mul_div_comm,
    mul_mul_mul_comm, mul_self_sqrt n.cast_nonneg]
  push_cast
  ring

variable {t : ℝ} {k : ℕ}

/-- `ε ≤ q^(-t n / 2)` if `m ≥ (1 + t)(n + 1) lg q`. -/
theorem hashErr_le (ht : 0 < t) (hq : 1 ≤ q) (hm : (1 + t) * (n + 1) * logb 2 q ≤ m) :
    hashErr n m q ≤ q ^ (-t * n / 2) := by
  have power : (q : ℝ) ^ ((1 + t) * (n + 1)) ≤ 2 ^ m := by logs
  calc hashErr n m q ≤ √(q ^ (n + 1) / q ^ ((1 + t) * (n + 1))) := by unfold hashErr; gcongr
    _ = q ^ (-t * (n + 1) / 2) := by logs
    _ ≤ _ := by logs

/-- `α q` is of the order of `n^(3/2) / lg² n`. -/
private theorem alpha_mul_mem (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) (hq' : q ≤ 2 * n ^ 2) :
    n ^ (3 / 2 : ℝ) / logb 2 n ^ 2 / 4 ≤ √(regevAlphaSq n) * q ∧
    √(regevAlphaSq n) * q ≤ 2 * n ^ (3 / 2 : ℝ) / logb 2 n ^ 2 := by
  rw [sqrt_regevAlphaSq]
  logs [(Real.clog_bounds 2 n).1, clog_le_two_mul_logb hn, one_le_logb_natCast hn]

/-- The number of samples is largest for `q = 2 n²`. -/
theorem regevM_le (hq : 0 < q) (hq' : q ≤ 2 * n ^ 2) (ht : 0 < t) : regevM t n q ≤ regevM t n (2 * n ^ 2) :=
  Nat.ceil_mono (by gcongr; exact one_lt_two)

/-- PAPER. P03 Remark 12.3, second sentence, for `1/δ ≤ n^k` and every `q`, prime or not; the hypothesis of Corollary
12.1 on `α q` is the field `wide` of `CvpParams`. -/
theorem regev_params (C k : ℕ) (ht : 0 < t) : ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, n ^ 2 ≤ q → q ≤ 2 * n ^ 2 →
    (n ^ (3 / 2 : ℝ) / logb 2 n ^ 2 / 4 ≤ √(regevAlphaSq n) * q ∧
      √(regevAlphaSq n) * q ≤ 2 * n ^ (3 / 2 : ℝ) / logb 2 n ^ 2) ∧
    hashErr n (regevM t n q) q ≤ q ^ (-t * n / 2) ∧ ∀ δ : ℚ, 1 / n ^ k ≤ δ → δ ≤ 1 →
      CvpParams C n (regevM t n q) q (regevAlphaSq n) δ ∧
        cvpFactor C n (regevM t n q) √(regevAlphaSq n) δ ≤ C' * n ^ (3 / 2 : ℝ) * log n ^ 4 := by
  let M n := regevM t n (2 * n ^ 2)
  have factor : ∀ᶠ C' : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      cvpFactor C n (M n) √(regevAlphaSq n) (1 / n ^ k) ≤ C' * n ^ (3 / 2 : ℝ) * log n ^ 4 := by
    asymp [M, regevM, regevAlphaSq, cvpFactor]
  have wide : ∀ᶠ n : ℕ in atTop,
      C * √(M n) * logb 2 (M n / (1 / n ^ k)) * 4 * logb 2 n ^ 2 ≤ n ^ (3 / 2 : ℝ) := by asymp [M, regevM]
  have ranges : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, n ^ 2 ≤ q →
      2 ≤ regevM t n q ∧ 2 ≤ q ∧ 0 < regevAlphaSq n ∧ regevAlphaSq n < 1 := by asymp [regevM, regevAlphaSq]
  refine factor.exists.imp fun C' factor => ?_
  filter_upwards [eventually_ge_atTop 2, factor, wide, ranges] with n hn factor wide ranges q hq hq'
  obtain ⟨hm, two_le, α_pos, α_lt⟩ := ranges q hq
  have order := alpha_mul_mem hn hq hq'
  rw [← le_div_iff₀ (pow_pos (logb_pos one_lt_two (mod_cast hn)) 2), ← le_div_iff₀ four_pos] at wide
  refine ⟨order, hashErr_le ht (by omega) (Nat.le_ceil _), fun δ hδ hδ' => ?_⟩
  have m_le : regevM t n q ≤ M n := regevM_le (by omega) hq' ht
  have δ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have δ_ge : 1 / (n : ℝ) ^ k ≤ δ := by simpa using (Rat.cast_le (K := ℝ)).2 hδ
  have lg_nonneg : 0 ≤ logb 2 (regevM t n q / δ : ℝ) := logb_nonneg one_lt_two
    ((one_le_div (mod_cast δ_pos)).2 (mod_cast hδ'.trans (mod_cast one_le_two.trans hm)))
  have lg_le : logb 2 (regevM t n q / δ : ℝ) ≤ logb 2 (M n / (1 / n ^ k)) := by gcongr; exact one_lt_two
  refine ⟨⟨hn, hm, two_le, α_pos, α_lt, δ_pos, hδ', le_trans ?_ (wide.trans order.1)⟩, le_trans ?_ factor⟩
  · gcongr _ * √?_ * ?_
    exact_mod_cast m_le
  · have inner_le : logb 2 (n * regevM t n q / (√(regevAlphaSq n) * δ)) ≤
        logb 2 (n * M n / (√(regevAlphaSq n) * (1 / n ^ k))) := by gcongr; exact one_lt_two
    have inner_nonneg : 0 ≤ logb 2 (n * regevM t n q / (√(regevAlphaSq n) * δ)) :=
      logb_nonneg one_lt_two (by logs [α_lt])
    unfold cvpFactor
    gcongr _ * √(_ * ?_ * ?_) * ?_ / _
    exact_mod_cast m_le

/-- For Remark 12.3, third sentence: `ε ≤ n^(-c)` for large `n`. -/
theorem rpow_le_one_div_pow (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) (hc : c ≤ t * n) :
    (q : ℝ) ^ (-t * n / 2) ≤ 1 / n ^ c := by logs

/-- For Remark 12.3, third sentence: the running time is polynomial in `n`. -/
theorem cvpTime_regev_le (hn : 2 ≤ n) (ht : 1 + t ≤ n) (hq' : q ≤ 2 * n ^ 2) (hδ : 1 / n ^ c ≤ δ) :
    cvpTime (regevM t n q) (regevAlphaSq n) δ ≤ n ^ (c + 8) := by
  have lg_le : logb 2 q ≤ 2 * n ^ 2 := (logb_le_self q.cast_nonneg).trans (mod_cast hq')
  have samples : regevM t n q ≤ n ^ 6 := Nat.ceil_le.2 (by grw [ht, lg_le]; logs)
  have width : ⌈1 / regevAlphaSq n⌉₊ ≤ n ^ 5 := Nat.ceil_le.2 (by logs [Nat.clog_le_self 2 n, regevAlphaSq])
  have advantage : ⌈1 / δ⌉₊ ≤ n ^ c := Nat.ceil_le.2 <| by
    simpa using one_div_le_one_div_of_le (by positivity) hδ
  logs [cvpTime]

theorem inv_pow_add_two_le (hn : 2 ≤ n) (c : ℕ) : (1 / n ^ (c + 2) : ℚ) ≤ 1 / (4 * n ^ c) := by logs

/-- For Remark 12.3: with `δ = n^(-c) / 4` the hypothesis of Corollary 12.1 (b) on the circuit holds, and the time is
polynomial in `n`. -/
theorem eventually_breaksRegev (G : Type) [Gates G] [Gates.Matrices G] (c : ℕ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], n ^ 2 ≤ q → q ≤ 2 * n ^ 2 →
    cvpTime (regevM t n q) (regevAlphaSq n) (1 / (4 * n ^ c)) ≤ n ^ (c + 10) ∧
    ∀ α (D : QuantumCircuit G), BreaksRegev n (regevM t n q) q α (1 / n ^ c) D →
      BreaksRegev n (regevM t n q) q α (2 * (1 / (4 * n ^ c) : ℚ) + 2 * hashErr n (regevM t n q) q) D := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈1 + t⌉₊, eventually_ge_atTop ⌈(c + 2) / t⌉₊]
    with n hn ht' hc q _ hq hq'
  have inv_le := inv_pow_add_two_le hn c
  have small : hashErr n (regevM t n q) q ≤ 1 / (4 * n ^ c) :=
    calc _ ≤ (q : ℝ) ^ (-t * n / 2) := hashErr_le ht NeZero.one_le (Nat.le_ceil _)
      _ ≤ 1 / n ^ (c + 2) := rpow_le_one_div_pow hn hq (by exact_mod_cast (div_le_iff₀' ht).1 (Nat.ceil_le.1 hc))
      _ ≤ _ := by simpa using (Rat.cast_le (K := ℝ)).2 inv_le
  refine ⟨cvpTime_regev_le hn (Nat.ceil_le.1 ht') hq' inv_le, fun α D ⟨hD, acc, tests, adv⟩ => ?_⟩
  refine ⟨hD, acc, tests, le_trans ?_ adv⟩
  push_cast
  linarith [show (1 / n ^ c : ℝ) = 4 * (1 / (4 * n ^ c)) by field_simp]

/-- One natural number bounds the exponent of the time and the constant of the factor in Remark 12.3. -/
theorem exists_regevConst (c : ℕ) (C' : ℝ) : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → n ^ c ≤ n ^ C ∧
    C' * n ^ (3 / 2 : ℝ) * log n ^ 4 ≤ C * n ^ (3 / 2 : ℝ) * log n ^ 4 := by
  refine ⟨max ⌈C'⌉₊ c, fun n hn => ⟨Nat.pow_le_pow_right hn (le_max_right ..), ?_⟩⟩
  gcongr
  exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left ..))

/-- Regev's parameters satisfy the hypotheses of Corollary 12.1 (b); time and factor are as in Remark 12.3. -/
theorem eventually_regev (G : Type) [Gates G] [Gates.Matrices G] (C c : ℕ) (ht : 0 < t) :
    ∃ C' : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (D : QuantumCircuit G),
    let m := regevM t n q
    let α2 := regevAlphaSq n
    let δ : ℚ := 1 / (4 * n ^ c)
    n ^ 2 ≤ q → q ≤ 2 * n ^ 2 → BreaksRegev n m q √α2 (1 / n ^ c) D → cvpTime m α2 δ ≤ n ^ C' ∧
      CvpParams C n m q α2 δ ∧ BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D ∧
      cvpFactor C n m √α2 δ ≤ C' * n ^ (3 / 2 : ℝ) * log n ^ 4 := by
  obtain ⟨factor, regev⟩ := regev_params C (c + 2) ht
  obtain ⟨C', larger⟩ := exists_regevConst (c + 10) factor
  refine ⟨C', ?_⟩
  filter_upwards [regev, eventually_breaksRegev G c ht, eventually_ge_atTop 2] with n regev large hn q _ D
  intro _ _ _ hq hq' hD
  obtain ⟨params, factor_le⟩ := (regev q hq hq').2.2 _ (inv_pow_add_two_le hn c)
    ((div_le_one (by positivity)).2 (by num [Nat.one_le_pow c n (by omega)]))
  obtain ⟨time, breaks⟩ := large q hq hq'
  obtain ⟨power, constant⟩ := larger n (one_le_two.trans hn)
  exact ⟨time.trans power, params, breaks _ D hD, factor_le.trans constant⟩

end QL.P03
