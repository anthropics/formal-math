/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Asymp.Tactic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
public import QL.Num.Round.Floor

/-! # The tactic `asymp`: its normal form, the facts on rounding, and the common notions of growth

It compares leading terms on every scale; the tactic `growth` knows the scale `2^(c E)` only. -/

public section

namespace QL.Asymp

open Real

open Lean Mathlib Terms Numbers in
/-- The rules for a comparison of a product, a quotient or a logarithm with zero, each with the place of the premise
that is a sign. -/
meta def factorRules (c : Comparison) : List (Name × Option Nat) :=
  let below := c.rhs.nat? == some 0
  let e := if below then c.lhs else c.rhs
  let op := (view e).map (·.1)
  if c.isNe then [(``LT.lt.ne', none)]
  else if c.negated || !below && c.lhs.nat? != some 0 then []
  else if e.isAppOf ``Real.log then match c.rel, below with
    | .lt, true => [(``log_neg, some 0)] | .lt, false => [(``log_pos, none)]
    | .le, true => [(``log_nonpos, some 0)] | .le, false => [(``log_nonneg, none)]
    | _, _ => []
  else match op, c.rel, below with
    | some .mul, .lt, true => [(``mul_neg_of_pos_of_neg, some 0), (``mul_neg_of_neg_of_pos, some 1)]
    | some .mul, .lt, false => [(``mul_pos, some 0), (``mul_pos, some 1)]
    | some .mul, .le, true => [(``mul_nonpos_of_nonneg_of_nonpos, some 0), (``mul_nonpos_of_nonpos_of_nonneg, some 1)]
    | some .mul, .le, false => [(``mul_nonneg, some 0), (``mul_nonneg, some 1)]
    | some .div, .lt, true => [(``div_neg_of_neg_of_pos, some 1)]
    | some .div, .lt, false => [(``div_pos, some 1)]
    | some .div, .le, true => [(``div_nonpos_of_nonpos_of_nonneg, some 1)]
    | some .div, .le, false => [(``div_nonneg, some 1)]
    | _, _, _ => []

open Lean Meta Elab Tactic Terms Numbers in
/-- Applies the first rule for the goal whose premise on a sign holds. -/
elab "asymp_peel" : tactic => withMainContext do
  let g ← getMainGoal
  let rules := ((comparison? (← instantiateMVars (← g.getType))).map factorRules).getD []
  let rest ← rules.firstM fun (rule, sign) => do
    let goals ← withReducibleAndInstances (g.apply (← mkConstWithFreshMVarLevels rule))
    let some k := sign | return goals
    closeBy goals[k]! (← `(tactic| num_sign))
    return goals.eraseIdx k
  replaceMainGoal rest

/-- The sign of a product with positive factors. -/
syntax "asymp_factor" : tactic

macro_rules
  | `(tactic| asymp_factor) => `(tactic| first | linarith [log_two_gt_d9, log_two_lt_d9] | (asymp_peel; asymp_factor))

macro_rules
  | `(tactic| asymp_const) => `(tactic| first
    | ring1 | num_sign
    | (simp only [Left.neg_neg_iff, Left.neg_nonpos_iff, neg_ne_zero]; first | num_sign | asymp_factor)
    | asymp_factor | (refine LT.lt.ne ?_; asymp_factor)
    | (field_simp; first | done | ring1 | asymp_factor))

macro_rules | `(tactic| asymp_point) => `(tactic| first | assumption | num_sign | assumption_mod_cast | omega)

/-! ## The normal form -/

@[asymp_norm] theorem tendsto_nat {ι : Type*} (k : ι → ℕ) (l : Filter ι) :
    Filter.Tendsto k l .atTop = Filter.Tendsto (fun x => (k x : ℝ)) l .atTop := propext tendsto_natCast_atTop_iff.symm

@[asymp_norm] theorem cast_sub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total a b with h | h <;> simp [h]

@[asymp_norm] theorem cast_div (a b : ℕ) : ((a / b : ℕ) : ℝ) = ⌊(a / b : ℝ)⌋₊ := by rw [Nat.floor_div_eq_div]
@[asymp_norm] theorem cast_clog (b n : ℕ) : (Nat.clog b n : ℝ) = ⌈log n / log b⌉₊ :=
  congrArg _ (natCeil_logb_natCast b n).symm

attribute [asymp_norm] Real.logb
  ge_iff_le gt_iff_lt Function.comp_def id_eq Pi.add_def Pi.sub_def Pi.mul_def Pi.div_def Pi.inv_def Pi.neg_def
  Pi.pow_def Pi.one_def Pi.zero_def zero_mul norm_eq_abs Set.mem_Icc Set.mem_Ico Set.mem_Ioc Set.mem_Ioo

attribute [asymp_arith] one_rpow exp_zero log_one sqrt_one sqrt_zero mul_one one_mul mul_zero zero_mul add_zero
  zero_add one_pow div_one inv_one inv_inv neg_zero zero_div abs_one abs_zero max_self min_self neg_mul mul_neg
  neg_neg sub_zero neg_div

section
variable {a b : ℝ}
open Asymptotics Filter Topology

@[asymp_norm] theorem div_log_le : a / log 2 ≤ b ↔ a ≤ b * log 2 := div_le_iff₀ (log_pos one_lt_two)
@[asymp_norm] theorem le_div_log : a ≤ b / log 2 ↔ a * log 2 ≤ b := le_div_iff₀ (log_pos one_lt_two)

end

/-! ## Facts that are used at each term of their form -/

@[asymp_fact] theorem max_zero {x : ℝ} (h : 0 ≤ x) : max x 0 = x := max_eq_left h

attribute [asymp_fact] abs_floor_sub_le Nat.abs_ceil_sub_le Nat.abs_floor_sub_le
  Nat.le_ceil Nat.floor_le Int.le_ceil Int.floor_le le_max_left le_max_right min_le_left min_le_right
  le_add_of_nonneg_right le_add_of_nonneg_left abs_of_nonneg log_mul log_div log_pow log_rpow log_exp log_sqrt log_inv
  log_zpow

/-! ## Notions of growth -/

open Filter Asymptotics Topology

variable {ι : Type*} {l : Filter ι} {f g k : ι → ℝ}

@[asymp_goal] theorem eventually_le_mul (h : f =O[l] g) (h0 : ∀ᶠ x in l, 0 ≤ g x) :
    ∀ᶠ C in atTop, ∀ᶠ x in l, f x ≤ C * g x :=
  (isBigO_iff_eventually.1 h).mono fun _ h => h.mp (h0.mono fun _ h0 h =>
    (le_abs_self _).trans (h.trans_eq (by rw [norm_of_nonneg h0])))

@[asymp_goal] theorem eventually_le_mul_mul (h : f =O[l] fun x => g x * k x) (h0 : ∀ᶠ x in l, 0 ≤ g x * k x) :
    ∀ᶠ C in atTop, ∀ᶠ x in l, f x ≤ C * g x * k x := by simpa only [mul_assoc] using eventually_le_mul h h0

@[asymp_goal] theorem exists_le_mul (h : f =O[l] g) (h0 : ∀ᶠ x in l, 0 ≤ g x) : ∃ C, ∀ᶠ x in l, f x ≤ C * g x :=
  (eventually_le_mul h h0).exists

theorem ExpCap.eventually_le_rpow (h : ExpCap l f fun x => log (k x)) (pos : ∀ᶠ x in l, 0 < k x) :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ x in l, |f x| ≤ k x ^ c :=
  h.mono fun _ h => h.mp (pos.mono fun _ pos h => by rwa [rpow_def_of_pos pos, mul_comm])

@[asymp_goal] theorem ExpCap.exists_abs_le_pow (h : ExpCap l f fun x => log (k x)) (pos : ∀ᶠ x in l, 0 < k x) :
    ∃ c : ℕ, ∀ᶠ x in l, |f x| ≤ k x ^ c := by
  simpa only [rpow_natCast] using (tendsto_natCast_atTop_atTop.eventually (h.eventually_le_rpow pos)).exists

@[asymp_goal] theorem superpolynomialDecay (h : ∀ c : ℕ, Tendsto (fun x => k x ^ c * f x) l (𝓝 0)) :
    SuperpolynomialDecay l k f := h

/-- If `k^c ≤ f` for every `c`, then `f ≥ k^ω` with `ω → ∞`. -/
theorem exists_atTop_le (hk : Tendsto k l atTop) (h : ∀ c : ℕ, ∀ᶠ x in l, k x ^ c ≤ f x) :
    ∃ ω : ι → ℝ, Tendsto ω l atTop ∧ ∀ᶠ x in l, exp (ω x * log (k x)) ≤ f x := by
  have large := hk.eventually_gt_atTop 1
  refine ⟨fun x => log (f x) / log (k x), tendsto_atTop.2 fun c => ?_, ?_⟩
  · filter_upwards [h ⌈c⌉₊, large] with x le large
    rw [le_div_iff₀ (log_pos large)]
    calc c * log (k x) ≤ ⌈c⌉₊ * log (k x) := mul_le_mul_of_nonneg_right (Nat.le_ceil c) (log_pos large).le
      _ ≤ log (f x) := log_pow .. ▸ log_le_log (by positivity) le
  · filter_upwards [h 0, large] with x le large
    rw [div_mul_cancel₀ _ (log_pos large).ne', exp_log (lt_of_lt_of_le (by positivity) le)]

@[asymp_elim] theorem exists_abs_le_of_decay (hk : Tendsto k l atTop) (h : SuperpolynomialDecay l k f) :
    ∃ ω : ι → ℝ, Tendsto ω l atTop ∧ ∀ᶠ x in l, |f x| ≤ exp (-(ω x * log (k x))) := by
  have tail : SuperpolynomialDecay l k fun x => exp (-k x) := superpolynomialDecay (by asymp)
  have small (c : ℕ) := ((h c).abs.add (tail c)).eventually_le_const (by simp : |(0 : ℝ)| + 0 < 1)
  obtain ⟨ω, top, le⟩ := exists_atTop_le (f := fun x => (|f x| + exp (-k x))⁻¹) hk fun c => by
    filter_upwards [small c, hk.eventually_gt_atTop 0] with x small pos
    rwa [abs_mul, abs_of_pos (by positivity), ← mul_add, ← le_div_iff₀ (by positivity), one_div] at small
  refine ⟨ω, top, le.mono fun x le => (le_add_of_nonneg_right (exp_pos (-k x)).le).trans ?_⟩
  rwa [exp_neg (_ * _), le_inv_comm₀ (by positivity) (exp_pos _)]

end QL.Asymp
