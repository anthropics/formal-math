/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Asymp.Lead
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Bounds by multiples of `exp L` along a filter -/

public section

namespace QL.Asymp

open Filter Real Topology Asymptotics

variable {ι : Type*} {l : Filter ι} {f g L M N : ι → ℝ} {a b c : ℝ}

/-- `f = O(exp L)` -/
@[expose] def Up (l : Filter ι) (f L : ι → ℝ) : Prop := f =O[l] fun x => exp (L x)

/-- `f ≥ c exp L` for some `c > 0` -/
@[expose] def Low (l : Filter ι) (f L : ι → ℝ) : Prop := ∃ c > 0, ∀ᶠ x in l, c * exp (L x) ≤ f x

/-- `f ≤ (c + o(1)) exp L` -/
@[expose] def Above (l : Filter ι) (f : ι → ℝ) (c : ℝ) (L : ι → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x in l, f x ≤ (c + ε) * exp (L x)

/-- `f ≤ C exp L` for some `C` -/
@[expose] def Cap (l : Filter ι) (f L : ι → ℝ) : Prop := ∃ C, ∀ᶠ x in l, f x ≤ C * exp (L x)

/-- `exp L = o(exp M)` -/
abbrev Less (l : Filter ι) (L M : ι → ℝ) : Prop := Tendsto (fun x => L x - M x) l atBot

/-- `exp L = O(exp M)` -/
abbrev Within (l : Filter ι) (L M : ι → ℝ) : Prop := Cap l (fun x => L x - M x) fun _ => 0

theorem eventually_of_cases (P : ι → ℝ → Prop) {m : ι → ℝ} (hm : ∀ x, m x = f x ∨ m x = g x)
    (hf : ∀ᶠ x in l, P x (f x)) (hg : ∀ᶠ x in l, P x (g x)) : ∀ᶠ x in l, P x (m x) :=
  hg.mp (hf.mono fun x hf hg => by rcases hm x with e | e <;> rwa [e])

namespace Lead

theorem above (h : Lead l f c L) : Above l f c L := fun _ hε =>
  (h.eventually_le_const (lt_add_of_pos_right c hε)).mono fun _ => (div_le_iff₀ (exp_pos _)).1

theorem up (h : Lead l f c L) : Up l f L := isBigO_of_div_tendsto_nhds (by simp) c h

theorem low (h : Lead l f c L) (hc : 0 < c) : Low l f L :=
  ⟨c / 2, half_pos hc, (h.eventually_const_le (half_lt_self hc)).mono fun _ => (le_div_iff₀ (exp_pos _)).1⟩

/-- `log (1 + u) ∼ u` for `u → 0` -/
theorem log_of_sub_one (h : Lead l (fun x => f x - 1) c M) (hM : Tendsto M l atBot) :
    Lead l (fun x => log (f x)) c M := by
  have small : Tendsto (fun x => f x - 1) l (𝓝 0) := h.up.trans_tendsto (tendsto_exp_atBot.comp hM)
  have near := (hasDerivAt_log one_ne_zero).isLittleO.comp_tendsto (tendsto_sub_nhds_zero_iff.1 small)
  exact h.of_isEquivalent (by simpa [IsEquivalent, Function.comp_def, Pi.sub_def] using near)

end Lead

theorem Low.pos (h : Low l f L) : ∀ᶠ x in l, 0 < f x :=
  have ⟨_, _, h⟩ := h
  h.mono fun _ => lt_of_lt_of_le (by positivity)

theorem Low.of_le (h : Low l g L) (le : ∀ᶠ x in l, g x ≤ f x) : Low l f L :=
  h.imp fun _ h => ⟨h.1, le.mp (h.2.mono fun _ => le_trans)⟩

theorem Low.of_isBigO (h : g =O[l] f) (h0 : ∀ᶠ x in l, 0 ≤ f x) (hg : Lead l g c L) (hc : c ≠ 0) : Low l f L := by
  obtain ⟨C, pos, le⟩ := ((hg.isBigO_symm hc).trans h).exists_pos
  refine ⟨C⁻¹, inv_pos.2 pos, ?_⟩
  filter_upwards [le.bound, h0] with x le h0
  rwa [norm_of_nonneg (exp_pos _).le, norm_of_nonneg h0, ← inv_mul_le_iff₀ pos] at le

theorem Low.atTop (h : Low l f L) (hL : Tendsto L l atTop) : Tendsto f l atTop :=
  have ⟨_, pos, h⟩ := h
  tendsto_atTop_mono' l h ((tendsto_exp_atTop.comp hL).const_mul_atTop pos)

namespace Cap

theorem exists_pos (h : Cap l f L) : ∃ C > 0, ∀ᶠ x in l, f x ≤ C * exp (L x) :=
  have ⟨C, h⟩ := h
  ⟨|C| + 1, by positivity, h.mono fun _ h => h.trans (by gcongr; linarith [le_abs_self C])⟩

theorem add (hf : Cap l f L) (hg : Cap l g L) : Cap l (fun x => f x + g x) L :=
  have ⟨A, hf⟩ := hf
  have ⟨B, hg⟩ := hg
  ⟨A + B, hg.mp (hf.mono fun _ _ _ => by linarith)⟩

theorem of_nonpos (h : ∀ᶠ x in l, f x ≤ 0) (L : ι → ℝ) : Cap l f L := ⟨0, by simpa⟩

theorem const_mul (h : Cap l f L) (ha : 0 ≤ a) : Cap l (fun x => a * f x) L :=
  have ⟨C, h⟩ := h
  ⟨a * C, h.mono fun _ h => (mul_le_mul_of_nonneg_left h ha).trans_eq (mul_assoc ..).symm⟩

theorem nonpos_mul (h : Cap l (fun x => -f x) L) (ha : a ≤ 0) : Cap l (fun x => a * f x) L := by
  simpa using h.const_mul (neg_nonneg.2 ha)

theorem isBigO (h : Within l L M) : (fun x => exp (L x)) =O[l] fun x => exp (M x) :=
  have ⟨C, h⟩ := h
  .of_bound (exp C) (h.mono fun x h => by simpa [← exp_add, sub_le_iff_le_add] using h)

theorem mono (h : Cap l f L) (le : Within l L M) : Cap l f M := by
  obtain ⟨A, _, hf⟩ := h.exists_pos
  obtain ⟨B, hB⟩ := le.isBigO.bound
  refine ⟨A * B, hB.mp (hf.mono fun x hf hB => hf.trans ?_)⟩
  rw [mul_assoc]
  gcongr
  simpa using hB

theorem above (h : Cap l f L) (lt : Less l L M) : Above l f 0 M := fun ε hε => by
  obtain ⟨A, _, hf⟩ := h.exists_pos
  filter_upwards [hf, (tendsto_exp_atBot.comp lt).eventually_le_const (show 0 < ε / A by positivity)] with x hf small
  rw [Function.comp, exp_sub, div_le_div_iff₀ (by positivity) (by positivity)] at small
  linarith

theorem atBot_add (hf : Tendsto f l atBot) (hg : Cap l g fun _ => 0) : Tendsto (fun x => f x + g x) l atBot :=
  have ⟨C, hg⟩ := hg
  tendsto_atBot_add_right_of_ge' l C hf (by simpa using hg)

theorem of_cases (F : ι → ℝ → ℝ) {m : ι → ℝ} (hm : ∀ x, m x = f x ∨ m x = g x) (hf : Cap l (fun x => F x (f x)) L)
    (hg : Cap l (fun x => F x (g x)) L) : Cap l (fun x => F x (m x)) L := by
  obtain ⟨⟨A, hf⟩, B, hg⟩ := And.intro hf hg
  exact ⟨max A B, eventually_of_cases (fun x y => F x y ≤ _) hm
    (hf.mono fun _ h => h.trans (by gcongr; exact le_max_left ..))
    (hg.mono fun _ h => h.trans (by gcongr; exact le_max_right ..))⟩

/-- `f ≤ C g` for all large constants `C`. -/
theorem eventually_le_mul (hf : Cap l f L) (hg : Low l g L) : ∀ᶠ C in atTop, ∀ᶠ x in l, f x ≤ C * g x := by
  obtain ⟨A, _, hf⟩ := hf.exists_pos
  obtain ⟨c, _, hg⟩ := hg
  filter_upwards [eventually_ge_atTop (A / c)] with C hC
  filter_upwards [hf, hg] with x hf hg
  calc f x ≤ A / c * (c * exp (L x)) := hf.trans_eq (by field)
    _ ≤ C * g x := by gcongr; exact le_trans (by positivity) hC

end Cap

namespace Up

theorem cap (h : Up l f L) : Cap l f L :=
  h.bound.imp fun _ h => h.mono fun _ h => (le_abs_self _).trans (by simpa using h)

theorem mono (h : Up l f L) (le : Within l L M) : Up l f M := h.trans le.isBigO

theorem lead (h : Up l f L) (lt : Less l L M) : Lead l f 0 M :=
  Lead.zero_iff.2 (h.trans_isLittleO (isLittleO_exp_comp_exp_comp.2 (by
    simpa only [neg_sub, Function.comp_def, Pi.sub_def] using tendsto_neg_atBot_atTop.comp lt)))

theorem isBigO (hf : Up l f L) (hg : Lead l g c L) (hc : c ≠ 0) : f =O[l] g := hf.trans (hg.isBigO_symm hc)

theorem of_isBigO (h : f =O[l] g) (hg : Up l g L) : Up l f L := h.trans hg

theorem of_isLittleO (h : f =o[l] g) (hg : Up l g L) : Lead l f 0 L := Lead.zero_iff.2 (h.trans_isBigO hg)

theorem of_abs_le (h : ∀ᶠ x in l, |f x| ≤ g x) (hg : Up l g L) : Up l f L := of_isBigO (.of_norm_eventuallyLE h) hg

theorem of_le (h : ∀ᶠ x in l, f x ≤ g x) (h0 : ∀ᶠ x in l, 0 ≤ f x) (hg : Up l g L) : Up l f L :=
  hg.of_abs_le (h.mp (h0.mono fun _ h0 => (abs_of_nonneg h0).trans_le))

theorem mul (hf : Up l f L) (hg : Up l g M) : Up l (fun x => f x * g x) fun x => L x + M x := by
  simpa only [Up, exp_add] using IsBigO.mul hf hg

theorem div (hf : Up l f L) (hg : Lead l g c M) (hc : c ≠ 0) : Up l (fun x => f x / g x) fun x => L x - M x := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hf.mul (hg.inv hc).up

theorem const_mul (h : Up l f L) (a : ℝ) : Up l (fun x => a * f x) L := h.const_mul_left a

theorem neg (h : Up l f L) : Up l (fun x => -f x) L := h.neg_left

theorem abs (h : Up l f L) : Up l (fun x => |f x|) L := h.abs_left

theorem pow (h : Up l f L) (k : ℕ) : Up l (fun x => f x ^ k) fun x => k * L x := by
  simpa only [Up, exp_nat_mul] using IsBigO.pow h k

theorem rpow (h : Up l f L) (ha : 0 ≤ a) : Up l (fun x => f x ^ a) fun x => a * L x := by
  simpa only [Up, ← exp_mul, mul_comm] using IsBigO.rpow ha (.of_forall fun _ => (exp_pos _).le) h

theorem sqrt (h : Up l f L) : Up l (fun x => √(f x)) fun x => L x / 2 := by
  simpa only [Up, exp_half] using IsBigO.sqrt h (.of_forall fun _ => (exp_pos _).le)

theorem add (hf : Up l f L) (hg : Up l g M) : Up l (fun x => f x + g x) fun x => max (L x) (M x) :=
  IsBigO.add (hf.mono (.of_nonpos (by simp) _)) (hg.mono (.of_nonpos (by simp) _))

theorem sub (hf : Up l f L) (hg : Up l g M) : Up l (fun x => f x - g x) fun x => max (L x) (M x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem max (hf : Up l f L) (hg : Up l g M) : Up l (fun x => max (f x) (g x)) fun x => max (L x) (M x) :=
  (hf.abs.add hg.abs).of_abs_le (.of_forall fun _ =>
    abs_max_le_max_abs_abs.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)))

theorem min (hf : Up l f L) (hg : Up l g M) : Up l (fun x => min (f x) (g x)) fun x => Max.max (L x) (M x) :=
  (hf.abs.add hg.abs).of_abs_le (.of_forall fun _ =>
    abs_min_le_max_abs_abs.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)))

theorem log_sub (h : Up l f L) (pos : ∀ᶠ x in l, 0 < f x) : Within l (fun x => log (f x)) L := by
  obtain ⟨C, _, h⟩ := h.cap.exists_pos
  refine ⟨log C, pos.mp (h.mono fun x h pos => ?_)⟩
  simpa [log_mul, sub_le_iff_le_add, ‹0 < C›.ne'] using log_le_log pos h

theorem log_sub_max (h : Up l f L) : Within l (fun x => log (f x)) fun x => Max.max (L x) 0 := by
  have larger : Up l (fun x => |f x| + 1) fun x => Max.max (L x) 0 := h.abs.add (Lead.const 1).up
  refine (larger.log_sub (.of_forall fun _ => by positivity)).imp fun C h => h.mono fun x => le_trans ?_
  rcases eq_or_ne (f x) 0 with zero | ne
  · simp [zero]
  · simp only [← log_abs (f x)]
    gcongr
    exact (lt_add_one _).le

theorem log (h : Up l f L) (h0 : ∀ᶠ x in l, 0 ≤ log (f x)) (hL : Up l L M) :
    Up l (fun x => log (f x)) fun x => Max.max (M x) 0 := by
  obtain ⟨C, h⟩ := h.log_sub_max
  refine (hL.abs.add (Lead.const C).up).of_le (h.mono fun x h => ?_) h0
  simp only [exp_zero, mul_one] at h
  linarith [max_le (le_abs_self (L x)) (abs_nonneg _)]

end Up

theorem Lead.zero_mono (h : Lead l f c L) (hc : c = 0) (le : Within l L M) : Lead l f 0 M :=
  Up.of_isLittleO (Lead.zero_iff.1 (h.cast hc)) le.isBigO

theorem Lead.sub_log_atTop (h : Lead l f c L) (hc : c = 0) (pos : ∀ᶠ x in l, 0 < f x) :
    Tendsto (fun x => L x - log (f x)) l atTop := by
  have ratio : Tendsto (fun x => f x / rexp (L x)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.cast hc, pos.mono fun _ pos => div_pos pos (exp_pos _)⟩
  refine (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp ratio)).congr' (pos.mono fun x pos => ?_)
  simp [log_div pos.ne' (exp_ne_zero _)]

theorem Low.log_sub (h : Low l f L) : Cap l (fun x => -(log (f x) - L x)) fun _ => 0 := by
  obtain ⟨c, pos, h⟩ := h
  refine ⟨-log c, h.mono fun x h => ?_⟩
  simpa [log_mul, pos.ne', le_sub_iff_add_le, add_comm] using log_le_log (by positivity) h

theorem Up.log_near (h : Up l f L) (h' : Low l f L) : Up l (fun x => Real.log (f x) - L x) fun _ => 0 := by
  obtain ⟨⟨A, upper⟩, B, lower⟩ := And.intro (h.log_sub h'.pos) h'.log_sub
  refine (Lead.const (|A| + |B|)).up.of_abs_le (upper.mp (lower.mono fun x lower upper => abs_le.2 ?_))
  simp only [exp_zero, mul_one] at lower upper
  constructor <;> linarith [le_abs_self A, le_abs_self B, abs_nonneg A, abs_nonneg B]

theorem Low.mono (h : Low l f L) (le : Within l M L) : Low l f M := by
  obtain ⟨c, _, hf⟩ := h
  obtain ⟨B, _, hB⟩ := le.isBigO.exists_pos
  refine ⟨c / B, by positivity, hB.bound.mp (hf.mono fun x hf hB => le_trans ?_ hf)⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  simpa [div_le_iff₀', *] using hB

namespace Above

theorem add (hf : Above l f a L) (hg : Above l g b L) : Above l (fun x => f x + g x) (a + b) L :=
  fun _ hε => (hf _ (half_pos hε)).mp ((hg _ (half_pos hε)).mono fun _ _ _ => by linarith)

theorem of_nonpos (h : ∀ᶠ x in l, f x ≤ 0) (L : ι → ℝ) : Above l f 0 L :=
  fun _ _ => h.mono fun _ h => h.trans (by positivity)

theorem low (h : Above l f c L) (hc : c < 0) : Low l (fun x => -f x) L :=
  ⟨-c / 2, by linarith, (h (-c / 2) (by linarith)).mono fun _ _ => by linarith⟩

end Above

theorem Low.neg (h : Low l (fun x => -f x) L) : ∀ᶠ x in l, f x < 0 := h.pos.mono fun _ => neg_pos.1

theorem Low.atBot (h : Low l (fun x => -f x) L) (hL : Tendsto L l Filter.atTop) : Tendsto f l atBot :=
  tendsto_neg_atTop_iff.1 (h.atTop hL)

theorem Low.of_cases (F : ι → ℝ → ℝ) {m : ι → ℝ} (hm : ∀ x, m x = f x ∨ m x = g x)
    (hf : Low l (fun x => -F x (f x)) L) (hg : Low l (fun x => -F x (g x)) L) :
    Low l (fun x => -F x (m x)) L := by
  obtain ⟨a, _, hf⟩ := hf
  obtain ⟨b, _, hg⟩ := hg
  exact ⟨min a b, by positivity, eventually_of_cases (fun x y => _ ≤ -F x y) hm
    (hf.mono fun _ => le_trans (by gcongr; exact min_le_left ..))
    (hg.mono fun _ => le_trans (by gcongr; exact min_le_right ..))⟩

theorem less_log (h : Tendsto L l atTop) : Less l (fun x => log (L x)) L := by
  refine tendsto_atBot_mono' l ?_ (tendsto_neg_atTop_atBot.comp (h.atTop_div_const two_pos))
  filter_upwards [(isLittleO_log_id_atTop.comp_tendsto h).bound one_half_pos, h.eventually_ge_atTop 0] with x le h0
  simp only [Function.comp, id, norm_eq_abs, abs_of_nonneg h0] at le ⊢
  linarith [le_abs_self (log (L x))]

theorem Less.trans (h : Less l L M) (h' : Less l M N) : Less l L N := by simpa using h.atBot_add_atBot h'

end QL.Asymp
