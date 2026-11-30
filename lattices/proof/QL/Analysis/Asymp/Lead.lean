/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import QL.Analysis.Asymp.Slope

/-! # Leading terms along a filter

A function is compared with `exp L`; products of functions add the exponents `L`. -/

public section

namespace QL.Asymp

open Filter Real Topology Asymptotics

variable {ι : Type*} {l : Filter ι} {f g L M N : ι → ℝ} {a b c : ℝ}

/-- `f = (c + o(1)) exp L` -/
@[expose] def Lead (l : Filter ι) (f : ι → ℝ) (c : ℝ) (L : ι → ℝ) : Prop := Slope l (fun x => exp (L x)) f c

namespace Lead

theorem cast (h : Lead l f a L) (e : a = b) : Lead l f b L := e ▸ h

theorem congr' (h : Lead l f c L) (e : ∀ᶠ x in l, g x = f x) : Lead l g c L := Slope.congr' h e

theorem congr_scale (h : Lead l f c L) (e : ∀ x, L x = M x) : Lead l f c M := funext e ▸ h

theorem tendsto (h : Lead l f c fun _ => 0) : Tendsto f l (𝓝 c) := by simpa [Lead, Slope] using h

theorem of_tendsto (h : Tendsto f l (𝓝 c)) : Lead l f c fun _ => 0 := by simpa [Lead, Slope] using h

theorem const (c : ℝ) : Lead l (fun _ => c) c fun _ => 0 := of_tendsto tendsto_const_nhds

theorem of_eq_exp (e : ∀ᶠ x in l, f x = exp (L x)) : Lead l f 1 L :=
  tendsto_const_nhds.congr' (e.mono fun _ e => by simp [e])

theorem self (h : ∀ᶠ x in l, 0 < f x) : Lead l f 1 fun x => log (f x) := of_eq_exp (h.mono fun _ h => (exp_log h).symm)

theorem exp (g : ι → ℝ) : Lead l (fun x => exp (g x)) 1 g := of_eq_exp (.of_forall fun _ => rfl)

theorem rpow_var (h : ∀ᶠ x in l, 0 < f x) (g : ι → ℝ) : Lead l (fun x => f x ^ g x) 1 fun x => g x * log (f x) :=
  of_eq_exp (h.mono fun _ h => by rw [rpow_def_of_pos h, mul_comm])

theorem pow_var (h : ∀ᶠ x in l, 0 < f x) (k : ι → ℕ) : Lead l (fun x => f x ^ k x) 1 fun x => k x * log (f x) := by
  simpa only [rpow_natCast] using rpow_var h fun x => k x

theorem zpow_var (h : ∀ᶠ x in l, 0 < f x) (k : ι → ℤ) : Lead l (fun x => f x ^ k x) 1 fun x => k x * log (f x) := by
  simpa only [rpow_intCast] using rpow_var h fun x => k x

theorem pos (h : Lead l f c L) (hc : 0 < c) : ∀ᶠ x in l, 0 < f x :=
  (h.eventually_const_lt hc).mono fun _ h => (div_pos_iff_of_pos_right (exp_pos _)).1 h

theorem ne (h : Lead l f c L) (hc : c ≠ 0) : ∀ᶠ x in l, f x ≠ 0 :=
  (h.eventually_ne hc).mono fun _ h e => h (by simp [e])

theorem mul (hf : Lead l f a L) (hg : Lead l g b M) : Lead l (fun x => f x * g x) (a * b) fun x => L x + M x := by
  simpa only [Lead, Slope, exp_add, mul_div_mul_comm] using Tendsto.mul hf hg

theorem inv (h : Lead l f c L) (hc : c ≠ 0) : Lead l (fun x => (f x)⁻¹) c⁻¹ fun x => -L x := by
  simpa only [Lead, Slope, exp_neg, inv_div, inv_div_inv] using Tendsto.inv₀ h hc

theorem div (hf : Lead l f a L) (hg : Lead l g b M) (hb : b ≠ 0) :
    Lead l (fun x => f x / g x) (a / b) fun x => L x - M x := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hf.mul (hg.inv hb)

theorem const_mul (h : Lead l f c L) (a : ℝ) : Lead l (fun x => a * f x) (a * c) L := Slope.const_mul h a

theorem neg (h : Lead l f c L) : Lead l (fun x => -f x) (-c) L := Slope.neg h

theorem add (hf : Lead l f a L) (hg : Lead l g b L) : Lead l (fun x => f x + g x) (a + b) L := Slope.add hf hg

theorem max (hf : Lead l f a L) (hg : Lead l g b L) : Lead l (fun x => max (f x) (g x)) (max a b) L := by
  simpa only [Lead, Slope, max_div_div_right (exp_pos _).le] using Tendsto.max hf hg

theorem min (hf : Lead l f a L) (hg : Lead l g b L) : Lead l (fun x => min (f x) (g x)) (min a b) L := by
  simpa only [Lead, Slope, min_div_div_right (exp_pos _).le] using Tendsto.min hf hg

theorem abs (h : Lead l f c L) : Lead l (fun x => |f x|) |c| L := by
  simpa only [Lead, Slope, abs_div, abs_exp] using Tendsto.abs h

theorem pow (h : Lead l f c L) (k : ℕ) : Lead l (fun x => f x ^ k) (c ^ k) fun x => k * L x := by
  simpa only [Lead, Slope, div_pow, exp_nat_mul] using Tendsto.pow h k

theorem rpow (h : Lead l f c L) (hc : 0 < c) (a : ℝ) : Lead l (fun x => f x ^ a) (c ^ a) fun x => a * L x :=
  (h.rpow_const (.inl hc.ne')).congr' ((h.pos hc).mono fun _ pos => by
    simp only [div_rpow pos.le (exp_pos _).le, ← exp_mul, mul_comm])

theorem sqrt (h : Lead l f c L) : Lead l (fun x => √(f x)) √c fun x => L x / 2 := by
  simpa only [Lead, Slope, sqrt_div' _ (exp_pos _).le, exp_half] using Tendsto.sqrt h

theorem rescale (h : Lead l f c L) (h' : Lead l (fun x => L x - M x) a fun _ => 0) : Lead l f (c * rexp a) M :=
  (Tendsto.mul h h'.tendsto.rexp).congr fun _ => by rw [exp_sub, div_mul_div_cancel₀ (exp_ne_zero _)]

theorem of_eq_zero (h : ∀ᶠ x in l, f x = 0) (M : ι → ℝ) : Lead l f 0 M :=
  tendsto_const_nhds.congr' (h.mono fun _ e => by simp [e])

theorem zero_mul (h : a = 0) (f M : ι → ℝ) : Lead l (fun x => a * f x) 0 M := of_eq_zero (by simp [h]) M

theorem of_div (h : Tendsto (fun x => f x / g x) l (𝓝 a)) (hg : Lead l g b M) (hb : b ≠ 0) : Lead l f (a * b) M :=
  (((of_tendsto h).mul hg).congr' ((hg.ne hb).mono fun _ ne => (div_mul_cancel₀ _ ne).symm)).congr_scale
    fun _ => zero_add _

theorem of_div_atTop (h : Tendsto (fun x => f x / g x) l atTop) (hg : Lead l g b M) (hb : b ≠ 0) :
    Lead l f b fun x => log (f x / g x) + M x :=
  (((self (h.eventually_gt_atTop 0)).mul hg).congr' ((hg.ne hb).mono fun _ ne => (div_mul_cancel₀ _ ne).symm)).cast
    (one_mul b)

theorem of_isEquivalent (h : f ~[l] g) (hg : Lead l g c M) : Lead l f c M := (h.div .refl).symm.tendsto_nhds hg

theorem log_sub (h : Lead l f c L) (hc : 0 < c) : Lead l (fun x => log (f x) - (L x + log c)) 0 fun _ => 0 := by
  refine of_tendsto (sub_self (log c) ▸ ((h.log hc.ne').sub_const (log c)).congr' ((h.pos hc).mono fun x pos => ?_))
  simp only [log_div pos.ne' (exp_ne_zero _), log_exp, sub_sub]

theorem log_sub_one (h : Lead l f 1 L) : Lead l (fun x => log (f x) - L x) 0 fun _ => 0 := by
  simpa using h.log_sub one_pos

theorem isBigO_symm (h : Lead l f c L) (hc : c ≠ 0) : (fun x => rexp (L x)) =O[l] f :=
  isBigO_of_div_tendsto_nhds ((h.ne hc).mono fun _ ne e => (ne e).elim) c⁻¹
    ((Tendsto.inv₀ h hc).congr fun _ => inv_div ..)

theorem zero_iff : Lead l f 0 L ↔ f =o[l] fun x => rexp (L x) := (isLittleO_iff_tendsto (by simp)).symm

theorem isLittleO (hf : Lead l f 0 L) (hg : Lead l g c L) (hc : c ≠ 0) : f =o[l] g :=
  (zero_iff.1 hf).trans_isBigO (hg.isBigO_symm hc)

theorem isEquivalent (hf : Lead l f c L) (hg : Lead l g c L) (hc : c ≠ 0) : f ~[l] g :=
  (isEquivalent_iff_tendsto_one (hg.ne hc)).2 (div_self hc ▸ by simpa [Lead, Slope, Pi.div_def] using hf.div hg hc)

end Lead

end QL.Asymp
