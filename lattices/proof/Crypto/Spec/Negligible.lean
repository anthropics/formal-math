/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Notions
import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay

/-! # Negligible functions -/

namespace Crypto

open Filter Asymptotics

public theorem negligible_iff {f : ℕ → ℝ} : Negligible f ↔ SuperpolynomialDecay atTop Nat.cast f := by
  have key (c : ℕ) : (∀ᶠ n : ℕ in atTop, |f n| < 1 / (n : ℝ) ^ c) ↔ ∀ᶠ n : ℕ in atTop, |(n : ℝ) ^ c * f n| < 1 :=
    eventually_congr ((eventually_gt_atTop 0).mono fun n hn => by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n ^ c), lt_div_iff₀' (by positivity)])
  simp only [Negligible, ← eventually_atTop, key]
  exact ⟨fun h => (superpolynomialDecay_iff_abs_isBoundedUnder f tendsto_natCast_atTop_atTop).2 fun c =>
    ⟨1, (h c).mono fun _ => le_of_lt⟩,
    fun h c => by simpa using (h c).abs.eventually_lt_const (by simp : |(0 : ℝ)| < 1)⟩

public theorem Negligible.of_abs_le {f g : ℕ → ℝ} (hg : Negligible g) (h : ∀ n, |f n| ≤ |g n|) : Negligible f :=
  fun c => (hg c).imp fun _ hN n hn => (h n).trans_lt (hN n hn)

public theorem Negligible.add {f g : ℕ → ℝ} (hf : Negligible f) (hg : Negligible g) :
    Negligible fun n => f n + g n :=
  negligible_iff.2 ((negligible_iff.1 hf).add (negligible_iff.1 hg))

public theorem Negligible.inv_two_pow : Negligible fun n => 1 / (2 : ℝ) ^ n :=
  negligible_iff.2 fun c => by simpa only [mul_one_div] using tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two

public theorem not_negligible_of_le {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {N : ℕ} (h : ∀ n ≥ N, c ≤ f n) :
    ¬ Negligible f := fun hf =>
  hc.not_ge (ge_of_tendsto (by simpa using negligible_iff.1 hf 0) (eventually_atTop.2 ⟨N, h⟩))

end Crypto
