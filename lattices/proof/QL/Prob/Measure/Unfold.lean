/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import QL.Tactic.Small

/-! # Integration along the fibers of a map

A density is carried along the map by integrating it over the fibers, and the normalized measures on the fibers are the
conditional laws. The fibers are those of a product, of a map between countable sets, or the orbits of a countable
group. -/

public section

namespace MeasureTheory

open Measure Set
open scoped ENNReal

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- `m` is the integral over `n` of measures `κ b` on the fibers `π⁻¹ b`. -/
structure Unfolds (m : Measure α) (π : α → β) (n : Measure β) (κ : β → Measure α) : Prop where
  proj : Measurable π
  kernel : Measurable κ
  lintegral_mul {w : α → ℝ≥0∞} {φ : β → ℝ≥0∞} (hw : Measurable w) (hφ : Measurable φ) :
    ∫⁻ a, w a * φ (π a) ∂m = ∫⁻ b, (∫⁻ a, w a ∂κ b) * φ b ∂n

namespace Unfolds

variable {m : Measure α} {π : α → β} {n : Measure β} {κ : β → Measure α} {w : α → ℝ≥0∞} (h : Unfolds m π n κ)
include h

theorem lintegral (hw : Measurable w) : ∫⁻ a, w a ∂m = ∫⁻ b, ∫⁻ a, w a ∂κ b ∂n := by
  simpa using h.lintegral_mul hw measurable_one

theorem bind_eq : n.bind κ = m := ext_of_lintegral _ fun _ hf =>
  (lintegral_bind h.kernel.aemeasurable hf.aemeasurable).trans (h.lintegral hf).symm

theorem measurable_fiber (hw : Measurable w) : Measurable fun b => ∫⁻ a, w a ∂κ b :=
  (measurable_lintegral hw).comp h.kernel

/-- The density of the image is the integral of the density over the fiber. -/
theorem map_withDensity (hw : Measurable w) : (m.withDensity w).map π = n.withDensity fun b => ∫⁻ a, w a ∂κ b :=
  ext_of_lintegral _ fun φ hφ => by
    rw [lintegral_map hφ h.proj, lintegral_withDensity_eq_lintegral_mul _ hw (hφ.fun_comp h.proj),
      lintegral_withDensity_eq_lintegral_mul _ (h.measurable_fiber hw) hφ]
    exact h.lintegral_mul hw hφ

theorem withDensity (hw : Measurable w) : Unfolds (m.withDensity w) π n fun b => (κ b).withDensity w where
  proj := h.proj
  kernel := measurable_of_measurable_coe _ fun s hs => by
    simpa only [withDensity_apply _ hs, ← lintegral_indicator hs] using h.measurable_fiber (hw.indicator hs)
  lintegral_mul hv hφ := by
    simp only [lintegral_withDensity_eq_lintegral_mul _ hw hv,
      lintegral_withDensity_eq_lintegral_mul _ hw (hv.fun_mul (hφ.fun_comp h.proj)), Pi.mul_apply, ← mul_assoc]
    exact h.lintegral_mul (hw.mul hv) hφ

/-- A factor passes from the fibers to the base. -/
theorem rescale {c : β → ℝ≥0∞} (hc : Measurable c) (h0 : ∀ b, c b ≠ 0) (ht : ∀ b, c b ≠ ∞) :
    Unfolds m π (n.withDensity c) fun b => (c b)⁻¹ • κ b where
  proj := h.proj
  kernel := measurable_of_measurable_coe _ fun s hs => hc.inv.mul ((measurable_coe hs).comp h.kernel)
  lintegral_mul hv hφ := by
    simp only [lintegral_smul_measure, smul_eq_mul]
    rw [h.lintegral_mul hv hφ,
      lintegral_withDensity_eq_lintegral_mul _ hc ((hc.fun_inv.fun_mul (h.measurable_fiber hv)).fun_mul hφ)]
    simp only [Pi.mul_apply, mul_assoc, ENNReal.mul_inv_cancel_left (h0 _) (ht _)]

/-- A further coordinate is kept. -/
theorem prod_right [Countable β] [MeasurableSingletonClass β] [SFinite m] [SFinite n] [∀ b, SFinite (κ b)]
    (ν : Measure γ) [SFinite ν] : Unfolds (m.prod ν) (Prod.map π id) (n.prod ν) fun p => (κ p.1).map (·, p.2) := by
  have kernel : Measurable fun p : β × γ => (κ p.1).map (·, p.2) :=
    measurable_from_prod_countable_right fun b => .map_prodMk_right (μ := κ b)
  have proj := h.proj.prodMap (measurable_id (α := γ))
  refine ⟨proj, kernel, fun hv hφ => ?_⟩
  rw [lintegral_prod_symm' _ (hv.fun_mul (hφ.fun_comp proj)),
    lintegral_prod_symm' _ (((measurable_lintegral hv).fun_comp kernel).fun_mul hφ)]
  simp only [lintegral_map hv measurable_prodMk_right]
  exact lintegral_congr fun _ => h.lintegral_mul (hv.comp measurable_prodMk_right) (hφ.comp measurable_prodMk_right)

omit h

/-! ## Products, countable sets, orbits -/

theorem fst (μ : Measure α) (ν : Measure β) [SFinite ν] : Unfolds (μ.prod ν) Prod.fst μ fun a => ν.map (Prod.mk a) where
  proj := measurable_fst
  kernel := .map_prodMk_left
  lintegral_mul hv hφ := by
    rw [lintegral_prod _ (hv.fun_mul (hφ.fun_comp measurable_fst)).aemeasurable]
    simp only [lintegral_map hv measurable_prodMk_left]
    exact lintegral_congr fun _ => lintegral_mul_const _ (hv.comp measurable_prodMk_left)

theorem count [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] (π : α → β) :
    Unfolds count π count fun b => count.restrict (π ⁻¹' {b}) where
  proj := .of_discrete
  kernel := .of_discrete
  lintegral_mul _ _ := by
    simp only [← lintegral_indicator .of_discrete, lintegral_count, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun a => ((tsum_eq_single (π a) fun b ne => by simp [ne.symm]).trans (by simp)).symm

end Unfolds

/-- The fibers are the orbits of a countable group, and `β` carries the σ-algebra of the quotient. -/
@[to_additive /-- The fibers are the orbits of a countable group, and `β` carries the σ-algebra of the quotient. -/]
theorem IsFundamentalDomain.unfolds {G : Type*} [Group G] [Countable G] [MulAction G α] [MeasurableConstSMul G α]
    {m : Measure α} [SMulInvariantMeasure G α m] {F : Set α} (hF : IsFundamentalDomain G F m) {π : α → β}
    (hπ : Measurable π) (quot : ∀ {f : β → ℝ≥0∞}, Measurable (f ∘ π) → Measurable f)
    (inv : ∀ (g : G) a, π (g • a) = π a) {out : β → α} (orbit : ∀ a, ∃ g : G, out (π a) = g • a) :
    Unfolds m π ((m.restrict F).map π) fun b => .sum fun g : G => .dirac (g • out b) := by
  have fiber {w : α → ℝ≥0∞} (hw : Measurable w) (a) :
      ∫⁻ x, w x ∂(.sum fun g : G => .dirac (g • out (π a))) = ∑' g : G, w (g • a) := by
    obtain ⟨g, e⟩ := orbit a
    simp only [lintegral_sum_measure, lintegral_dirac' _ hw, e, smul_smul]
    exact (Equiv.mulRight g).tsum_eq fun g => w (g • a)
  have meas {w : α → ℝ≥0∞} (hw : Measurable w) :
      Measurable fun b => ∫⁻ x, w x ∂(.sum fun g : G => .dirac (g • out b)) :=
    quot (by simpa only [Function.comp_def, fiber hw] using .tsum fun g => hw.comp (measurable_const_smul g))
  refine ⟨hπ, measurable_of_measurable_coe _ fun s hs => ?_, fun hv hφ => ?_⟩
  · simpa only [lintegral_indicator_one hs] using meas (measurable_one.indicator hs)
  · rw [lintegral_map ((meas hv).fun_mul hφ) hπ, hF.lintegral_eq_tsum'', ← lintegral_tsum fun g =>
      ((hv.fun_mul (hφ.fun_comp hπ)).fun_comp (measurable_const_smul g)).aemeasurable]
    simp only [fiber hv, inv, ENNReal.tsum_mul_right]

end MeasureTheory
