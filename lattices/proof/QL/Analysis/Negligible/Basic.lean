/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Spec.Negligible
public import QL.Analysis.Negligible.PolyGrowth
import QL.Num.Logs.Basic
public import Mathlib.Data.Real.Basic

/-! # Negligible functions; the tactic `negl` -/

public section

open Filter

/-! ## Decay faster than every power of a parameter `k`, along a filter -/

namespace Asymptotics

variable {ι : Type*} {l : Filter ι} {k : ι → ℕ} {f p : ι → ℝ}

theorem superpolynomialDecay_iff_eventually_le (hk : Tendsto k l atTop) :
    SuperpolynomialDecay l (fun a => (k a : ℝ)) f ↔ ∀ d : ℕ, ∀ᶠ a in l, |f a| ≤ 1 / (k a : ℝ) ^ d := by
  have scaled (d : ℕ) : (∀ᶠ a in l, |f a| ≤ 1 / (k a : ℝ) ^ d) ↔ ∀ᶠ a in l, |(k a : ℝ) ^ d * f a| ≤ 1 := by
    refine eventually_congr ((hk.eventually_gt_atTop 0).mono fun a k_pos => ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k a ^ d), le_div_iff₀' (by positivity)]
  simp only [scaled]
  constructor
  · exact fun h d => (h d).abs.eventually_le_const (by simp)
  · exact fun h => (superpolynomialDecay_iff_abs_isBoundedUnder f (tendsto_natCast_atTop_atTop.comp hk)).2 fun d =>
      ⟨1, h d⟩

/-- The factor `p` is at most a power of the parameter. -/
theorem SuperpolynomialDecay.mul_of_le (h : SuperpolynomialDecay l (fun a => (k a : ℝ)) f) {e : ℕ}
    (hp : ∀ᶠ a in l, |p a| ≤ k a ^ e) : SuperpolynomialDecay l (fun a => (k a : ℝ)) fun a => p a * f a := by
  refine (h.param_pow_mul e).trans_eventually_abs_le (hp.mono fun a le => ?_)
  simp only [Function.comp, Pi.mul_apply, Pi.pow_apply, abs_mul, abs_pow, Nat.abs_cast]
  gcongr

theorem SuperpolynomialDecay.sqrt (hk : Tendsto k l atTop) (h : SuperpolynomialDecay l (fun a => (k a : ℝ)) f) :
    SuperpolynomialDecay l (fun a => (k a : ℝ)) fun a => √(f a) := by asymp

end Asymptotics

namespace QL.Cryptography

open Crypto Asymptotics

variable {ε : ℕ → ℝ}

theorem negligible_iff_eventually : Negligible ε ↔ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, |ε n| ≤ 1 / (n : ℝ) ^ c :=
  negligible_iff.trans (superpolynomialDecay_iff_eventually_le tendsto_id)

@[asymp_goal] theorem negligible_of_decay (h : SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ)) ε) : Negligible ε :=
  negligible_iff.2 h

@[asymp_elim] theorem decay_of_negligible (h : Negligible ε) : SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ)) ε :=
  negligible_iff.1 h

end QL.Cryptography

namespace Crypto.Negligible

open QL.Cryptography

variable {m : ℕ → ℕ} {p ε δ : ℕ → ℝ}

attribute [fun_prop] Negligible add

/-! ## Closure -/

theorem of_eventually_le (h : Negligible δ) (e : ∀ᶠ n in atTop, |ε n| ≤ δ n) : Negligible ε := by asymp

@[fun_prop] theorem abs (h : Negligible ε) : Negligible fun n => |ε n| := h.of_abs_le fun _ => (abs_abs _).le

@[fun_prop] theorem max (h : Negligible ε) (h' : Negligible δ) : Negligible fun n => max (ε n) (δ n) :=
  (h.abs.add h'.abs).of_eventually_le (.of_forall fun _ => abs_max_le_max_abs_abs.trans
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)))

@[fun_prop] theorem growth_mul (hp : PolyGrowth p) (h : Negligible ε) : Negligible fun n => p n * ε n :=
  have ⟨_, le⟩ := hp.exists_le
  negligible_iff.2 ((negligible_iff.1 h).mul_of_le le)

@[fun_prop] theorem sqrt (h : Negligible ε) : Negligible fun n => √(ε n) :=
  negligible_iff.2 ((negligible_iff.1 h).sqrt tendsto_id)

/-- A change of the security parameter: `n` is polynomially bounded in `m n`. -/
theorem comp (h : Negligible ε) {m : ℕ → ℕ} {c : ℕ} (hm : ∀ᶠ n in atTop, n ≤ m n ^ c) :
    Negligible fun n => ε (m n) := by
  have ht : Tendsto m atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [hm, eventually_gt_atTop (b ^ c)] with n h hn
    exact (lt_of_pow_lt_pow_left₀ c (Nat.zero_le _) (hn.trans_le h)).le
  refine negligible_iff_eventually.2 fun d => ?_
  filter_upwards [hm, ht.eventually (negligible_iff_eventually.1 h (c * d)), eventually_gt_atTop 0] with n hn h h0
  refine h.trans ?_
  rw [pow_mul]
  gcongr
  exact_mod_cast hn

/-! ## Examples -/

/-- `r^n` for `0 ≤ r < 1`. -/
theorem const_pow {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) : Negligible fun n => r ^ n :=
  negligible_iff.2 fun c => tendsto_pow_const_mul_const_pow_of_abs_lt_one c (by rwa [abs_of_nonneg h₀])

/-- `r^(m n)` for `0 ≤ r < 1` and `n ≤ m n`. -/
@[fun_prop] theorem const_pow_of_le {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) (hm : ∀ᶠ n in atTop, n ≤ m n) :
    Negligible fun n => r ^ m n :=
  (const_pow h₀ h₁).comp (c := 1) (by simpa using hm)

/-- `p n / r^(m n)` for `1 < r` and `n ≤ m n`. -/
@[fun_prop] theorem div_const_pow (hp : PolyGrowth p) {r : ℝ} (hr : 1 < r) (hm : ∀ᶠ n in atTop, n ≤ m n) :
    Negligible fun n => p n / r ^ m n := by asymp

/-- `exp (-p n)` for `n ≤ p n`. -/
@[fun_prop] theorem exp_neg_of_le (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ p n) :
    Negligible fun n => Real.exp (-p n) := by asymp

/-! ## Consequences -/

theorem eventually_lt_const (h : Negligible ε) {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop, |ε n| < c := by asymp

end Crypto.Negligible

/-- The side conditions of the rules that `negl` uses. -/
syntax "negl_side" : tactic

macro_rules
  | `(tactic| negl_side) => `(tactic| first
    | assumption
    | positivity
    | (norm_num; done)
    | (refine Filter.Eventually.of_forall fun _ => ?_; first | omega | linarith))

/-- `negl [f, g]` proves that a sum of negligible terms with factors of polynomial growth is negligible, from the
hypotheses; `f` and `g` are unfolded. -/
syntax "negl" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| negl) => `(tactic| negl [])
  | `(tactic| negl [$fs,*]) => `(tactic| (
    try simp only [QL.Cryptography.polyBounded_iff] at *
    fun_prop (disch := negl_side) [$fs,*]))
