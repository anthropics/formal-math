/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Pairs
import QL.P03.Transfer.Overlattice
public import QLStatement.P03.Lemmas.Two
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Euclid.Flag.Basic
public import QL.P03.Decoding.Quantum

/-! # Paper 3, Theorem 16.3: the algorithm over calls to Theorem A and Corollary 2.7; the parameters -/

public section

namespace QL.P03

open P02 Euclid Real

/-- The constant `C` of Theorem 16.3. -/
@[expose] def cLv : ℕ := 10 ^ 17

variable {n : ℕ}

noncomputable instance : Lv.Apx :=
  ⟨fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance, fun _ _ => inferInstance,
    fun _ => inferInstance⟩

namespace Lv

variable (P : Lv) (B : QMat n) (T : ℚ) (p : ℕ)

/-- `ℓ_δ` -/
@[expose] noncomputable def ell : ℝ := log ((P.nb * P.m / P.δ : ℚ) : ℝ)

/-- The factor `g`. -/
@[expose] noncomputable def g : ℝ := cLv * P.nb * √P.ell / P.α

/-- The factor `g'`. -/
@[expose] noncomputable def g' : ℝ := cLv * √(P.nb * P.ell)

/-- The ranges of the numbers. -/
@[sign] structure Valid : Prop where
  m : 1 ≤ P.m
  nb : nLv ≤ P.nb
  α_pos : 0 < P.α
  α_lt : P.α < 1
  δ_pos : 0 < P.δ
  δ_le : P.δ ≤ 1

/-- The input is a basis of a rank between `1` and `n̄` and a positive number. -/
@[sign] structure Ok : Prop extends P.Valid where
  rank : 1 ≤ n ∧ n ≤ P.nb
  det : IsUnit B.det
  pos : 0 < T

/-- The pairs `(x, χ)` on which `Find` is run. -/
@[expose] def EmbAsk (q : QVec n × ℚ) : Prop := (∃ c, q.1 = P.rep B T c) ∧ q.2 ∈ P.chis p

/-- `Find` returns `⊥` or a vector that has passed the test. -/
@[expose] def Tested (ans : AllowedAnswers (embSig n)) : Prop :=
  ∀ x χ, P.EmbAsk B T p (x, χ) → ∀ v, ans (x, χ) (some v) → P.IsFound B T x χ v

/-- The pairs `(ū, χ)` of case (ii). -/
@[expose] def TorAsk (q : QVec n × ℚ) : Prop := P02.normSq q.1 ≤ 1 ∧ q.2 ∈ P.chis p

/-- What is used of the size of `p` outside the circuits. -/
structure Fine : Prop where
  large : 20 ≤ p
  step : √P.m * (2⁻¹ : ℝ) ^ p ≤ P.δ * 2⁻¹ ^ 20

/-! ## The parameters -/

variable {P B T p} {k q : ℕ}

private theorem ϱ_mem : (P.ϱ : ℝ) - cA * √(2 * (P.nb + 1)) * log (8 * (P.nb + 1) * P.m / P.δ) ∈ Set.Icc (0 : ℝ) 2 := by
  have near := abs_le.1 ((Apx.bound P).spec 0)
  rw [ϱ, Rat.cast_add, Rat.cast_one, cA, QL.app]
  generalize (Apx.bound P).seq 0 = y at *
  push_cast at near ⊢
  constructor <;> linarith [near.1, near.2]

private theorem ratio_mem (j : ℕ) :
    (P.ratio p j : ℝ) - exp (j * (P.δ / 16 / √P.m)) / √2 ∈ Set.Icc (0 : ℝ) (2⁻¹ ^ p / 2) := by
  have near := abs_le.1 (app_spec (exp ((j * P.δ / 16 : ℚ) * √((1 / P.m : ℚ) : ℝ)) * √((1 / 2 : ℚ) : ℝ)) (p + 2))
  rw [ratio]
  generalize QL.app (exp ((j * P.δ / 16 : ℚ) * √((1 / P.m : ℚ) : ℝ)) * √((1 / 2 : ℚ) : ℝ)) (p + 2) = y at *
  push_cast at near ⊢
  rw [one_div, one_div, sqrt_inv, sqrt_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_assoc, mul_div_assoc] at near
  rw [pow_add] at near ⊢
  constructor <;> linarith [near.1, near.2]

theorem Fine.half_pow_le (hp : P.Fine p) {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (2⁻¹ : K) ^ p ≤ 2⁻¹ ^ 20 :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hp.large

private theorem mem_filter_chis {a2 : ℚ} {j : ℕ} (hj : j ≤ P.steps)
    (le : min (P.α : ℝ) (P.α * P.ratio p j) ^ 2 + a2 ≤ P.α ^ 2) :
    min P.α (P.α * P.ratio p j) ∈ (P.chis p).filter fun χ => χ ^ 2 + a2 ≤ P.α ^ 2 :=
  List.mem_filter.2 ⟨List.mem_dedup.2 <| List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hj)),
    decide_eq_true (mod_cast le)⟩

theorem normSq_scaled (χ : ℚ) (u : QVec n) : P02.normSq ((P.σ T / χ) • u) = P.σ T ^ 2 * P02.normSq u / χ ^ 2 := by
  simp only [P02.normSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

namespace Valid

variable (h : P.Valid)
include h

private theorem le_nb : 1000 ≤ P.nb := h.nb

private theorem le_arg : (1000 : ℝ) ≤ P.nb * P.m / P.δ := by logs [h.le_nb, h.δ_le]

private theorem log_le {x : ℝ} (h0 : 0 < x) (le : x ≤ 1000 * (P.nb * P.m / P.δ)) : log x ≤ 2 * P.ell := by
  logs [ell, h.le_arg]

@[sign] theorem one_le_ell : 1 ≤ P.ell := by logs [ell, h.le_arg]

/-- `σ ∈ [1, 2] · C √ℓ_δ 2^t` for `C = 2`. -/
theorem σ_mem (hT : 0 < T) : (P.σ T : ℝ) ∈ Set.Icc (2 * √P.ell * T) (4 * √P.ell * T) := by
  have near := abs_le.1 (app_spec (2 * √(log ((P.nb * P.m / P.δ : ℚ) : ℝ))) 0)
  have one : 1 ≤ √P.ell := one_le_sqrt.2 h.one_le_ell
  rw [σ, Rat.cast_mul, Rat.cast_add, Rat.cast_one]
  rw [ell] at *
  constructor <;> gcongr <;> linarith [near.1, near.2]

@[sign] theorem σ_pos (hT : 0 < T) : 0 < P.σ T := by
  exact_mod_cast (show (0 : ℝ) < 2 * √P.ell * T by positivity).trans_le (h.σ_mem hT).1

theorem s2_pos (hT : 0 < T) : 0 < P.s2 T := by
  have nb0 : 0 < P.nb := lt_of_lt_of_le (by decide) h.nb
  unfold s2
  positivity

/-- `s = 3 d / (2 √n̄)` for `d = α / (√2 σ)`. -/
theorem sqrt_s2 (hT : 0 < T) : √(P.s2 T) = 3 * (P.α / (√2 * P.σ T)) / (2 * √P.nb) := by
  logs [s2, h.le_nb, h.σ_pos hT]

private theorem log_gain_nonneg (hn : 1 ≤ n) : 0 ≤ log (2 * n / P.gain) := by logs [gain, h.δ_le]

private theorem log_gain_le (hn : 1 ≤ n ∧ n ≤ P.nb + 1) : log (2 * n / P.gain) ≤ log (8 * (P.nb + 1) * P.m / P.δ) := by
  logs [gain]

/-- The logarithm in `ϱ₀`. -/
private theorem log_ϱ_mem : log (8 * (P.nb + 1) * P.m / P.δ) ∈ Set.Icc 0 (2 * P.ell) :=
  ⟨by logs [h.δ_le], by logs [ell, h.le_nb, h.δ_le]⟩

/-! ### The set `ℬ` -/

private theorem le_ratio (j : ℕ) : 1 / √2 ≤ P.ratio p j := by
  grw [← sub_nonneg.1 (ratio_mem j).1, ← one_le_exp (by positivity)]

private theorem ratio_succ_le (j : ℕ) : P.ratio p (j + 1) ≤ exp (P.δ / 16 / √P.m + 2⁻¹ ^ p) * P.ratio p j := by
  have upper := (ratio_mem (P := P) (p := p) (j + 1)).2
  rw [Nat.cast_succ, add_mul, one_mul, exp_add, mul_div_right_comm] at upper
  have half : 1 / 2 ≤ exp (j * (P.δ / 16 / √P.m)) / √2 := by logs
  have one : 1 ≤ exp (P.δ / 16 / √P.m) := one_le_exp (by positivity)
  have η0 : (0 : ℝ) ≤ 2⁻¹ ^ p := by positivity
  grw [← sub_nonneg.1 (ratio_mem j).1, exp_add, ← add_one_le_exp (2⁻¹ ^ p)]
  nlinarith [mul_nonneg (sub_nonneg.2 one) η0]

/-- P03 Appendix B.2: the last of the numbers `2^(-1/2) α exp (j δ₁)` exceeds `α`. -/
theorem lt_last : (P.α : ℝ) < P.α / √2 * exp (P.steps * (P.δ / 16 / √P.m)) := by logs [steps]

private theorem one_le_ratio_steps : (1 : ℝ) ≤ P.ratio p P.steps := by
  have last := h.lt_last
  rw [div_mul_eq_mul_div, mul_div_assoc, lt_mul_iff_one_lt_right (by positivity)] at last
  linarith [(ratio_mem (P := P) (p := p) P.steps).1]

theorem mem_chis {χ : ℚ} (hχ : χ ∈ P.chis p) : P.α / √2 ≤ χ ∧ χ ≤ P.α := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hχ)
  refine ⟨?_, min_le_left ..⟩
  push_cast
  refine le_min (by logs) ?_
  grw [← h.le_ratio j, mul_one_div]

theorem chi_pos {χ : ℚ} (hχ : χ ∈ P.chis p) : 0 < χ := by
  exact_mod_cast (show (0 : ℝ) < P.α / √2 by positivity).trans_le (h.mem_chis hχ).1

theorem half_le_chi_sq {χ : ℚ} (hχ : χ ∈ P.chis p) : P.α ^ 2 / 2 ≤ χ ^ 2 := by logs [(h.mem_chis hχ).1]

/-- In case (ii), `‖ū‖ ≤ 1`, as `σ² ‖u‖² ≤ α² - χ² ≤ χ²`. -/
theorem torAsk {u : QVec n} {χ : ℚ} (max : P.largest T p u = some χ) : P.TorAsk p ((P.σ T / χ) • u, χ) := by
  obtain ⟨mem, fits⟩ := List.mem_filter.1 (List.max?_eq_some_iff.1 max).1
  refine ⟨normSq_scaled χ u ▸ div_le_one_of_le₀ ?_ (sq_nonneg _), mem⟩
  linarith [h.half_le_chi_sq mem, of_decide_eq_true fits]

/-- By (16.1), an advantage below `δ/(4m)` bounds the difference `d` of the acceptance probabilities. -/
theorem lt_of_lt_gain {adv d : ℝ} (close : |adv - d / P.m| ≤ 5 * P.eps) (lt : adv < P.gain) : d < 0.3 * P.δ := by
  have sum : (P.gain + 5 * P.eps : ℝ) = 0.3 * P.δ / P.m := by logs [gain, eps]
  rw [← div_lt_div_iff_of_pos_right (c := (P.m : ℝ)) (by positivity), ← sum]
  linarith [neg_le_of_abs_le close]

/-- P03 Appendix B.2: `(δ - δ/15 - 0.3 δ)/m - 5 ε₁ ≥ δ/(4m)`. -/
theorem gain_le : (P.gain : ℝ) ≤ (P.δ - P.δ / 15 - 0.3 * P.δ) / P.m - 5 * P.eps := by logs [gain, eps]

/-- P03 Appendix B.2: in case (ii) the advantage of `𝒟'_(ū,χ)` is still at least `δ/(4m)`. Here `a`, `aς`, `aα`, `aTop`
stand for `a(ū, χ)`, `a_𝒯(ς)`, `a_𝒯(α)`, `a_𝒯(∞)`. -/
theorem gain_le_adv {adv a aς aα aTop : ℝ} (gap : P.δ ≤ |aα - aTop|) (small : |a - aTop| ≤ 0.3 * P.δ)
    (rate : |aς - aα| ≤ P.δ / 15) (close : |adv - |a - aς| / P.m| ≤ 5 * P.eps) : P.gain ≤ adv := by
  have triangle : |aα - aTop| ≤ |aς - aα| + (|a - aς| + |a - aTop|) := by
    grw [abs_sub_le _ aς, abs_sub_le aς a, abs_sub_comm _ aς, abs_sub_comm aς a]
  have far : P.δ - P.δ / 15 - 0.3 * P.δ ≤ |a - aς| := by linarith
  grw [h.gain_le, far]
  linarith [neg_le_of_abs_le close]

section
variable {a2 : ℚ} (hp : P.Fine p)
include hp

/-- The least member of `ℬ` satisfies `χ² + a² ≤ α²`. -/
private theorem first_fits (ha : a2 ≤ (1 - 4 * 2⁻¹ ^ p) ^ 2 * (P.α ^ 2 / 2)) :
    min (P.α : ℝ) (P.α * P.ratio p 0) ^ 2 + a2 ≤ P.α ^ 2 := by
  have upper := (ratio_mem (P := P) (p := p) 0).2
  have pos : (0 : ℝ) ≤ P.ratio p 0 := le_trans (by positivity) (h.le_ratio 0)
  have η1 := hp.half_pow_le (K := ℝ)
  have η0 : 0 < (2⁻¹ : ℝ) ^ p := by positivity
  replace ha := (Rat.cast_le (K := ℝ)).2 ha
  push_cast at ha
  rw [Nat.cast_zero, zero_mul, exp_zero, sub_le_iff_le_add'] at upper
  generalize (2⁻¹ : ℝ) ^ p = η at *
  have sq : (1 / √2 + η / 2) ^ 2 ≤ 1 / 2 + η := by
    have root : 1 / √2 ≤ 0.75 := by logs
    rw [add_sq, div_pow, sq_sqrt zero_le_two]
    nlinarith
  grw [min_le_right, mul_pow, upper, sq, ha, show (1 - 4 * η) ^ 2 ≤ 1 - 2 * η by nlinarith]
  exact le_of_eq (by ring)

/-- The next member of `ℬ` does not satisfy `χ² + a² ≤ α²`. -/
private theorem sq_le_of_max (h0 : 0 ≤ a2) (ha : a2 ≤ (1 - 4 * 2⁻¹ ^ p) ^ 2 * (P.α ^ 2 / 2)) {χ : ℚ}
    (top : ∀ χ' ∈ (P.chis p).filter fun χ => χ ^ 2 + a2 ≤ P.α ^ 2, χ' ≤ χ) :
    (P.α : ℝ) ^ 2 ≤ exp (P.δ / 16 / √P.m + 2⁻¹ ^ p) ^ 2 * (χ ^ 2 + a2) := by
  have α0 : (0 : ℝ) < P.α := by positivity
  have h0' : (0 : ℝ) ≤ a2 := mod_cast h0
  have one : 1 ≤ exp (P.δ / 16 / √P.m + 2⁻¹ ^ p) := one_le_exp (by positivity)
  by_contra! lt
  have all (j) (hj : j ≤ P.steps) : min (P.α : ℝ) (P.α * P.ratio p j) ≤ χ := by
    induction j with
    | zero => exact_mod_cast top _ (mem_filter_chis hj (h.first_fits hp ha))
    | succ j ih =>
      have step : min (P.α : ℝ) (P.α * P.ratio p (j + 1)) ≤ exp (P.δ / 16 / √P.m + 2⁻¹ ^ p) * χ := by
        grw [← ih (by omega), mul_min_of_nonneg _ _ (by positivity), h.ratio_succ_le, mul_left_comm]
        exact min_le_min_right _ (le_mul_of_one_le_left α0.le one)
      have pos : (0 : ℝ) ≤ P.ratio p (j + 1) := le_trans (by positivity) (h.le_ratio _)
      refine mod_cast top _ (mem_filter_chis hj (le_trans ?_ lt.le))
      grw [step, mul_pow, mul_add, ← le_mul_of_one_le_left h0' (one_le_pow₀ one)]
  have last := all _ le_rfl
  rw [min_eq_left (le_mul_of_one_le_right α0.le h.one_le_ratio_steps)] at last
  nlinarith [le_mul_of_one_le_left (show (0 : ℝ) ≤ χ ^ 2 + a2 by positivity) (one_le_pow₀ (n := 2) one)]

/-- P03 Appendix B.2: for the largest `χ ∈ ℬ` with `χ² + a² ≤ α²` we have `|ln (ς/α)| ≤ δ₁ + C 2^(-p)`, and `δ/15`
replaces `δ/16`. -/
theorem exists_max_chis (h0 : 0 ≤ a2) (ha : a2 ≤ (1 - 4 * 2⁻¹ ^ p) ^ 2 * (P.α ^ 2 / 2)) :
    ∃ χ, ((P.chis p).filter fun χ => χ ^ 2 + a2 ≤ P.α ^ 2).max? = some χ ∧ χ ∈ P.chis p ∧
      √P.m * |log (√(χ ^ 2 + a2) / P.α)| ≤ P.δ / 15 := by
  obtain ⟨χ, hχ⟩ := Option.isSome_iff_exists.1
    (List.isSome_max?_of_mem (mem_filter_chis (Nat.zero_le _) (h.first_fits hp ha)))
  obtain ⟨mem, top⟩ := List.max?_eq_some_iff.1 hχ
  obtain ⟨mem, fits⟩ := List.mem_filter.1 mem
  have fits : (χ : ℝ) ^ 2 + a2 ≤ P.α ^ 2 := mod_cast of_decide_eq_true fits
  have χ0 := h.chi_pos mem
  have up : log (√((χ : ℝ) ^ 2 + a2) / P.α) ≤ 0 := by logs
  have down : -(P.δ / 16 / √P.m + 2⁻¹ ^ p) ≤ log (√((χ : ℝ) ^ 2 + a2) / P.α) := by logs [h.sq_le_of_max hp h0 ha top]
  have near : |log (√((χ : ℝ) ^ 2 + a2) / P.α)| ≤ P.δ / 16 / √P.m + 2⁻¹ ^ p := by rwa [abs_of_nonpos up, neg_le]
  have fine : √P.m * (2⁻¹ : ℝ) ^ p ≤ P.δ / 240 := hp.step.trans (by linarith [show (0 : ℝ) < P.δ by positivity])
  refine ⟨χ, hχ, mem, ?_⟩
  grw [near, mul_add, fine, mul_div_cancel₀ _ (by positivity)]
  exact le_of_eq (by ring)

end

/-! ### The norm bounds -/

theorem range_gain (hn : 0 < n) : Range n P.gain := by
  have m1 : (1 : ℚ) ≤ P.m := mod_cast h.m
  exact ⟨hn, div_pos h.δ_pos (by positivity), div_le_one_of_le₀ (by linarith [h.δ_le]) (by positivity)⟩

@[sign] theorem ϱ_nonneg : (0 : ℝ) ≤ P.ϱ :=
  le_trans (mul_nonneg (by positivity) h.log_ϱ_mem.1) (sub_nonneg.1 ϱ_mem.1)

theorem normSq_le_iff (hT : 0 < T) {d : QVec n} :
    P02.normSq d ≤ 2 * P.ϱ ^ 2 / P.σ T ^ 2 ↔ ‖toSpace d‖ ≤ √2 * P.ϱ / P.σ T := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_vecR_sq, div_pow, mul_pow, sq_sqrt zero_le_two]
  norm_cast

/-- `ϱ₀` is at least the norm bound of Theorem A in dimensions up to `n̄ + 1`, for the width `1/√2`. -/
theorem normA_le_ϱ (hn : 1 ≤ n ∧ n ≤ P.nb) : normA cA (n + 1) (1 / 2) P.gain ≤ P.ϱ := by
  have log_nonneg := h.log_gain_nonneg (n := n + 1) (by omega)
  refine le_trans ?_ (sub_nonneg.1 ϱ_mem.1)
  grw [normA, h.log_gain_le (n := n + 1) (by omega)]
  logs [cA, h.log_ϱ_mem.1, n + 1 ≤ P.nb + 1]

/-- For the width `σ/2` the norm bound is at most `√2 ϱ₀/σ`. -/
theorem normA_le (hn : 1 ≤ n ∧ n ≤ P.nb) (hT : 0 < T) : normA cA n (P.σ T ^ 2 / 4) P.gain ≤ √2 * P.ϱ / P.σ T := by
  have log_nonneg := h.log_gain_nonneg hn.1
  grw [normA, ← sub_nonneg.1 ϱ_mem.1, h.log_gain_le (n := n) (by omega)]
  logs [cA, h.log_ϱ_mem.1, h.σ_pos hT, n ≤ P.nb + 1]

/-- `ϱ₀ ≤ C √n̄ ℓ_δ` -/
private theorem ϱ_le : (P.ϱ : ℝ) ≤ 10 ^ 17 * √P.nb * P.ell := by
  have upper := sub_le_iff_le_add'.1 (ϱ_mem (P := P)).2
  obtain ⟨log_nonneg, log_le⟩ := h.log_ϱ_mem
  logs [cA, h.le_nb, h.one_le_ell]

/-- `√2 ϱ₀/σ ≤ g' 2^(-t)` -/
theorem ϱ_div_le (hT : 0 < T) : √2 * P.ϱ / P.σ T ≤ P.g' / T :=
  calc √2 * P.ϱ / P.σ T ≤ √2 * (10 ^ 17 * √P.nb * P.ell) / (2 * √P.ell * T) := by
        gcongr
        exacts [h.ϱ_le, (h.σ_mem hT).1]
    _ ≤ P.g' / T := by logs [g', cLv, h.one_le_ell, h.le_nb]

/-- `√(2 n̄)/s = (4/3) n̄ σ/α ≤ g 2^t` -/
theorem short_le (hT : 0 < T) : √(2 * P.nb) / √(P.s2 T) ≤ P.g * T := by
  have σ_pos := h.σ_pos hT
  have nb := h.le_nb
  calc √(2 * P.nb) / √(P.s2 T) = 4 / 3 * P.nb * P.σ T / P.α := by logs [h.sqrt_s2 hT, h.s2_pos hT]
    _ ≤ P.g * T := by logs [g, cLv, (h.σ_mem hT).2, h.one_le_ell]

theorem eps_pos : 0 < P.eps := div_pos h.δ_pos (by have := h.m; positivity)

private theorem sqrt_log_le {x : ℝ} (h0 : 0 ≤ x) (le : x ≤ 1000 * (P.nb * P.m / P.δ)) : √(log x / π) ≤ √P.ell := by
  have bound : log x ≤ 2 * P.ell := h0.eq_or_lt.elim (fun e => by simp [← e]; positivity) (h.log_le · le)
  exact sqrt_le_sqrt (by logs [h.one_le_ell])

/-! ### The numbers of calls, in terms of `n̄ m ⌈1/δ⌉` -/

private theorem one_le_mul_ceil : 1 ≤ P.m * ⌈1 / P.δ⌉₊ := Nat.mul_pos h.m (Nat.ceil_pos.2 (one_div_pos.2 h.δ_pos))

private theorem nb_le : P.nb ≤ P.nb * P.m * ⌈1 / P.δ⌉₊ :=
  mul_assoc P.nb .. ▸ Nat.le_mul_of_pos_right _ h.one_le_mul_ceil

private theorem mul_ceil_le : P.m * ⌈1 / P.δ⌉₊ ≤ P.nb * P.m * ⌈1 / P.δ⌉₊ :=
  mul_assoc P.nb .. ▸ Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) h.nb)

theorem steps_le : P.steps ≤ 6 * (P.m * ⌈1 / P.δ⌉₊) := Nat.ceil_le.2 (by logs [Nat.le_ceil (1 / P.δ)])

private theorem steps_lt : P.steps + 1 ≤ 7 * (P.m * ⌈1 / P.δ⌉₊) := by linarith [h.steps_le, h.one_le_mul_ceil]

theorem callsA_le (hn : 1 ≤ n ∧ n ≤ P.nb + 1) : callsA cA n P.gain ≤ (P.nb * P.m * ⌈1 / P.δ⌉₊) ^ 18 := by
  have ceil : (1 / P.δ : ℝ) ≤ ⌈1 / P.δ⌉₊ := mod_cast Nat.le_ceil (1 / P.δ)
  have log_nonneg := h.log_gain_nonneg hn.1
  have gain_pos := (h.range_gain hn.1).pos
  have le_gain : (P.δ / (4 * P.m) : ℝ) ≤ P.gain := by simp [gain]
  rw [← Nat.cast_le (α := ℝ), callsA]
  exact (Nat.floor_le (by positivity)).trans (by logs [cA, h.le_nb, h.δ_le, n ≤ 2 * P.nb])

/-- The calls add up. -/
theorem calls_le (hn : n ≤ P.nb) : let c := (P.nb * P.m * ⌈1 / P.δ⌉₊) ^ 18
    nZero * ((P.steps + 1) * (nZero * c)) + (54 * (n + 5) * (2 * (2 * ((P.steps + 1) * (nZero * c)))) + nZero * c) ≤
      (P.nb * P.m * ⌈1 / P.δ⌉₊) ^ 60 := by
  have nb_le := h.nb_le
  have large : 1000 ≤ P.nb * P.m * ⌈1 / P.δ⌉₊ := le_trans h.nb nb_le
  have length := h.steps_lt.trans (Nat.mul_le_mul_left 7 h.mul_ceil_le)
  generalize P.nb * P.m * ⌈1 / P.δ⌉₊ = M at *
  dsimp only
  grw [length, show n + 5 ≤ 2 * M by omega, nZero]
  logs

end Valid

theorem Ok.indep (h : P.Ok B T) : Indep (cols B) := indep_cols_iff.2 h.det.ne_zero

theorem Ok.gridOk (h : P.Ok B T) : GridOk (cols B) P.nb (P.s2 T) where
  indep := h.indep
  ne := List.ne_nil_of_length_pos (h.rank.1.trans_eq (length_cols B).symm)
  length_le := (length_cols B).trans_le h.rank.2
  large := le_trans (by decide) h.nb
  pos := h.s2_pos h.pos

variable (h : P.Ok B T) {k' : ℕ} {Y : List (QVec n)} {lab : QVec n → Fin k' → ZMod q}
  (hc : Covers (latM (matR B)) k q Y lab T)
include h hc

/-- Fact 1.5 (d) provides samples from `D_(Y,σ)` and from the distributions of `z̄`. -/
theorem Ok.wide : Wide Y (P.σ T) := by
  obtain ⟨O, -, e, -⟩ := hc.over
  refine ⟨hc.indep, ?_, h.σ_pos h.pos, ?_⟩
  · rw [← hc.indep.finrank_spanL, ← sp_latL, ← e,
      (spans_over O (isFullRankLattice_latM (Matrix.isUnit_det_map (Rat.castHom ℝ) h.det).ne_zero)).top,
      finrank_top,
      finrank_euclideanSpace_fin]
  · have rank : 2 * n + 4 ≤ 1000 * (P.nb * P.m / P.δ : ℝ) := by logs [h.rank, h.δ_le, h.δ_pos, h.m]
    grw [hc.gsMax_le, h.sqrt_log_le (by positivity) rank, ← (h.σ_mem h.pos).1,
      le_div_iff₀ (by positivity), show √2 ≤ 2 from sqrt_le_iff.2 (by norm_num)]
    exact le_of_eq (by ring)

/-- The step «Parameters»; GPV08, Lemma 3.1. -/
theorem Ok.exists_overBy : ∃ O : Over (latM (matR B)) k q, ∀ χ ∈ P.chis p, OverBy B O Y lab (P.σ T) χ P.eps := by
  obtain ⟨O, e, hY, hlab⟩ := hc.over
  have len : Y.length ≤ P.nb := hc.indep.length_le.trans h.rank.2
  have eps : (P.eps : ℝ) = P.δ / (100 * P.m) := by simp [Lv.eps]
  have ε0 : (0 : ℝ) < P.eps := mod_cast h.eps_pos
  refine ⟨O, fun χ hχ => ⟨h.det, h.wide hc, hY, e, hlab, h.chi_pos hχ, (h.mem_chis hχ).2.trans h.α_lt.le, ε0,
    by logs [h.δ_le, h.m], ?_⟩⟩
  have gpv : smoothingParameter P.eps (latL Y) ≤
      maxGramSchmidtNorm (fam Y) * √(log (2 * Y.length * (1 + 1 / P.eps)) / π) :=
    eta_le_maxGramSchmidtNorm (b := fam Y) hc.indep.isLat hc.indep.rk_latL
    (fun i => fam_mem_latL (List.getElem_mem i.2)) hc.indep ε0
  rw [hY]
  grw [gpv, h.sqrt_log_le (by positivity), hc.gsMax_le, ← (h.σ_mem h.pos).1]
  exacts [le_of_eq (by ring), by logs [h.δ_le, h.δ_pos, h.m, h.le_nb]]

end Lv

end QL.P03
