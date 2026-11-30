/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Proportional

/-! # Maps whose fibers are cosets

The sum of a weight over a fiber is its sum over a coset. -/

public section

namespace QL

open MeasureTheory
open scoped ENNReal NNReal

variable {A B F : Type*} [AddCommGroup F] {K L : Submodule ℤ F} {p : A → F} {f : A → B} {μ : PMF A} {w : F → ℝ≥0∞}
  {κ κ' : ℝ≥0}

/-- The map `p` sends the fibers of `f` onto cosets of `K`. -/
structure Fibers (p : A → F) (f : A → B) (K : Submodule ℤ F) : Prop where
  inj : p.Injective
  eq_iff : ∀ x y, f x = f y ↔ p x - p y ∈ K
  onto : ∀ x, ∀ k ∈ K, k + p x ∈ Set.range p

namespace Fibers

/-- The map `f` names the cosets of the sublattice `K` in `L`. -/
theorem of_le {f : L → B} (le : K ≤ L) (hf : ∀ x y : L, f x = f y ↔ (x : F) - y ∈ K) : Fibers (↑) f K :=
  ⟨Subtype.val_injective, hf, fun x k hk => ⟨⟨k, le hk⟩ + x, rfl⟩⟩

theorem le {f : L → B} (h : Fibers (↑) f K) : K ≤ L := fun k hk => by simpa using h.onto 0 k hk

variable (h : Fibers p f K)
include h

theorem tsum_fiber {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (w : F → M) (x₀ : A) :
    ∑' x : f ⁻¹' {f x₀}, w (p x) = ∑' k : K, w (k + p x₀) := by
  let difference (x : f ⁻¹' {f x₀}) : K := ⟨p x - p x₀, (h.eq_iff ..).1 x.2⟩
  have bijective : difference.Bijective := by
    refine ⟨fun x y e => Subtype.ext (h.inj (sub_left_injective (congrArg Subtype.val e))), fun k => ?_⟩
    obtain ⟨x, e⟩ := h.onto x₀ k k.2
    exact ⟨⟨x, (h.eq_iff ..).2 (by simp [e])⟩, Subtype.ext (by simp [difference, e])⟩
  rw [← (Equiv.ofBijective _ bijective).tsum_eq]
  simp [difference]

theorem tsum_eq [DecidableEq B] (w : F → ℝ≥0∞) (x₀ : A) :
    ∑' x, (if f x₀ = f x then w (p x) else 0) = ∑' k : K, w (k + p x₀) := by
  rw [← h.tsum_fiber, tsum_subtype _ fun x => w (p x)]
  simp [Set.indicator, eq_comm]

/-- The integral over a fiber in `Unfolds.count`. -/
theorem lintegral_count [MeasurableSpace A] [DiscreteMeasurableSpace A] (w : F → ℝ≥0∞) {x₀ : A} {b : B}
    (hb : f x₀ = b) : ∫⁻ x in f ⁻¹' {b}, w (p x) ∂.count = ∑' k : K, w (k + p x₀) := by
  rw [← hb, ← lintegral_indicator .of_discrete, MeasureTheory.lintegral_count, ← tsum_subtype, h.tsum_fiber]

/-- The sums over the cosets add up to the whole sum; `σ` chooses a point in each fiber. -/
theorem hasSum {w : F → ℝ} {a : ℝ} (total : HasSum (fun x => w (p x)) a) {σ : B → A} (hσ : ∀ b, f (σ b) = b) :
    HasSum (fun b => ∑' k : K, w (k + p (σ b))) a := by
  convert total.tsum_fiberwise f using 2 with b
  rw [← h.tsum_fiber, hσ]

/-- The probability of a value of `f` is proportional to the weight of a coset. -/
theorem proportional_map_apply (hμ : Proportional κ μ fun x => w (p x)) :
    Proportional κ (fun x => μ.map f (f x)) fun x => ∑' k : K, w (k + p x) := by
  classical
  exact ((hμ.comp Prod.snd).mul_left fun z : A × A => if f z.1 = f z.2 then 1 else 0).tsum.congr
    (fun x => by simp [PMF.map_apply]) fun x => by simp [← h.tsum_eq]

/-- The law of `f x`, if the weight of the coset of `p x` is proportional to `g (f x)`. -/
theorem proportional_map (hμ : Proportional κ μ fun x => w (p x)) {g : B → ℝ≥0∞}
    (hg : Proportional κ' (fun x => ∑' k : K, w (k + p x)) fun x => g (f x)) (zero : ∀ y ∉ Set.range f, g y = 0) :
    Proportional (κ * κ') (μ.map f) g :=
  ((h.proportional_map_apply hμ).trans hg).of_map_apply zero

end Fibers

end QL
