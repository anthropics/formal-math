/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Asymp.Bounds

/-! # The tactic `asymp`: cases and limits, goals with a constant in the exponent, refined filters -/

public section

namespace QL.Asymp

open Filter Real Topology Asymptotics

variable {ι : Type*} {l : Filter ι} {f g L M : ι → ℝ} {a c : ℝ}

/-! ## Cases and limits -/

theorem atBot_of_cases (F : ι → ℝ → ℝ) {m : ι → ℝ} (hm : ∀ x, m x = f x ∨ m x = g x)
    (hf : Tendsto (fun x => F x (f x)) l atBot) (hg : Tendsto (fun x => F x (g x)) l atBot) :
    Tendsto (fun x => F x (m x)) l atBot :=
  fun _ hs => eventually_of_cases (fun x y => F x y ∈ _) hm (hf hs) (hg hs)

theorem pos_of_atTop (h : Tendsto f l atTop) : ∀ᶠ x in l, 0 < f x := h.eventually_gt_atTop 0

theorem atBot_mul (ha : a < 0) (h : Tendsto f l atTop) : Tendsto (fun x => a * f x) l atBot :=
  h.const_mul_atTop_of_neg ha

theorem log_atTop (h : Tendsto f l atTop) : Tendsto (fun x => log (f x)) l atTop := tendsto_log_atTop.comp h

theorem atTop_of_neg (h : Tendsto (fun x => -f x) l atBot) : Tendsto f l atTop := tendsto_neg_atBot_iff.1 h

theorem natCast_atTop {k : ι → ℕ} (h : Tendsto k l atTop) : Tendsto (fun x => (k x : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp h

theorem atTop_of_natCast {k : ι → ℕ} (h : Tendsto (fun x => (k x : ℝ)) l atTop) : Tendsto k l atTop :=
  tendsto_natCast_atTop_iff.1 h

theorem Lead.atTop_of_isLittleO (h : f =o[l] g) (h0 : ∀ᶠ x in l, 0 ≤ g x) (hf : Lead l f c L) (hc : c ≠ 0) :
    Tendsto (fun x => log (g x) - L x) l atTop := by
  have small := (hf.isBigO_symm hc).trans_isLittleO h
  have pos := (Low.of_isBigO h.isBigO h0 hf hc).pos
  have ratio : Lead l (fun x => rexp (L x)) 0 fun x => log (g x) :=
    Lead.zero_iff.2 (small.congr' .rfl (pos.mono fun _ pos => (exp_log pos).symm))
  simpa using ratio.sub_log_atTop rfl (.of_forall fun _ => exp_pos _)

/-! ## Bounds with a constant in the exponent -/

/-- `f = exp O(E)` -/
@[expose] def ExpCap (l : Filter ι) (f E : ι → ℝ) : Prop := ∀ᶠ C in atTop, ∀ᶠ x in l, |f x| ≤ exp (C * E x)

/-- `f = exp (-Ω(E))` -/
@[expose] def ExpDecay (l : Filter ι) (f E : ι → ℝ) : Prop := ∃ c > 0, ∀ᶠ x in l, |f x| ≤ exp (-(c * E x))

private theorem Up.abs_le_exp (hf : Up l f L) (top : Tendsto g l atTop) : ∀ᶠ x in l, |f x| ≤ exp (L x + g x) :=
  (Lead.zero_iff.1 (hf.lead (M := fun x => L x + g x) (by simpa [Less] using top))).eventuallyLE.mono
    fun _ h => by simpa using h

theorem Up.expCap {E : ι → ℝ} (hf : Up l f L) (hL : Cap l L M) (hE : Low l E M) (top : Tendsto E l atTop) :
    ExpCap l f E := by
  filter_upwards [(tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually (hL.eventually_le_mul hE)] with C hC
  filter_upwards [hf.abs_le_exp top, hC] with x le hC
  exact le.trans (exp_le_exp.2 (by simp only [id] at hC; linarith))

theorem Up.expDecay {E : ι → ℝ} (hf : Up l f L) (hL : Low l (fun x => -L x) M) (hE : Up l E M)
    (top : Tendsto E l atTop) : ExpDecay l f E := by
  obtain ⟨C, pos, hC⟩ := ((eventually_gt_atTop 0).and (hE.cap.eventually_le_mul hL)).exists
  refine ⟨C⁻¹ / 2, by positivity, ?_⟩
  filter_upwards [hf.abs_le_exp (top.const_mul_atTop (show 0 < C⁻¹ / 2 by positivity)), hC] with x le hC
  rw [← inv_mul_le_iff₀ pos] at hC
  exact le.trans (exp_le_exp.2 (by linarith))

/-! ## Variables and hypotheses under `∀ᶠ` refine the filter -/

theorem tendsto_along {κ γ : Type*} {l₀ : Filter κ} {φ : ι → κ} {w : κ → γ} {F : Filter γ} (hφ : Tendsto φ l l₀)
    (h : Tendsto w l₀ F) : Tendsto (fun x => w (φ x)) l F := h.comp hφ

theorem tendsto_of_le {l₀ : Filter ι} (h : l ≤ l₀) : Tendsto (fun x => x) l l₀ := tendsto_id'.2 h

theorem eventually_forall {β : ι → Type*} {P : ∀ x, β x → Prop}
    (h : ∀ᶠ p : Sigma β in l.comap Sigma.fst, P p.1 p.2) : ∀ᶠ x in l, ∀ y, P x y :=
  (eventually_comap.1 h).mono fun x h y => h ⟨x, y⟩ rfl

theorem eventually_imp {H : ι → Prop} {P : ∀ x, H x → Prop}
    (h : ∀ᶠ p : Subtype H in l.comap Subtype.val, P p.1 p.2) : ∀ᶠ x in l, ∀ y, P x y :=
  (eventually_comap.1 h).mono fun x h y => h ⟨x, y⟩ rfl

end QL.Asymp
