/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Weight.Basic
import QL.Num.Field.Inequality

/-! # Functions that every Gaussian makes summable -/

public section

namespace QL

open Real Filter Topology
open scoped InnerProductSpace

variable {F E : Type*} [NormedAddCommGroup F] [NormedAddCommGroup E] {s s' : ℝ}

/-- `f` grows more slowly than every `exp (δ ‖x‖²)`. -/
@[expose, fun_prop] def Mild (f : F → E) : Prop := ∀ δ > 0, ∃ C, ∀ x, ‖f x‖ ≤ C * exp (δ * ‖x‖ ^ 2)

/-- The functions `f x` are of mild growth in `v a`, uniformly along `l`. -/
@[expose] def MildNear {X Ω : Type*} (l : Filter X) (v : Ω → F) (f : X → Ω → E) : Prop :=
  ∀ δ > 0, ∃ C, ∀ᶠ x in l, ∀ a, ‖f x a‖ ≤ C * exp (δ * ‖v a‖ ^ 2)

namespace Mild

variable {E' : Type*} [NormedAddCommGroup E'] {f g : F → E}

theorem of_le {g : F → E'} (h : Mild g) (hle : ∀ x, ‖f x‖ ≤ ‖g x‖) : Mild f := fun δ hδ =>
  (h δ hδ).imp fun _ h x => (hle x).trans (h x)

@[fun_prop] theorem const (c : E) : Mild fun _ : F => c := fun δ hδ =>
  ⟨‖c‖, fun x => le_mul_of_one_le_right (norm_nonneg _) (one_le_exp (by positivity))⟩

theorem of_bound {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c) : Mild f := (const c).of_le fun x => (h x).trans (le_abs_self _)

@[fun_prop] theorem add (hf : Mild f) (hg : Mild g) : Mild fun x => f x + g x := fun δ hδ =>
  have ⟨C, hC⟩ := hf δ hδ; have ⟨D, hD⟩ := hg δ hδ
  ⟨C + D, fun x => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hC x) (hD x))⟩

@[fun_prop] theorem norm (hf : Mild f) : Mild fun x => ‖f x‖ := hf.of_le fun _ => (norm_norm _).le

@[fun_prop] theorem neg (hf : Mild f) : Mild fun x => -f x := hf.of_le fun _ => (norm_neg _).le

@[fun_prop] theorem sub (hf : Mild f) (hg : Mild g) : Mild fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[fun_prop] theorem sum {ι : Type*} {t : Finset ι} {f : ι → F → E} (h : ∀ i ∈ t, Mild (f i)) :
    Mild fun x => ∑ i ∈ t, f i x := by
  simpa only [← Finset.sum_apply] using t.sum_induction f Mild (fun _ _ => add) (const 0) h

@[fun_prop] theorem mul {f g : F → ℝ} (hf : Mild f) (hg : Mild g) : Mild fun x => f x * g x := fun δ hδ => by
  obtain ⟨C, hC⟩ := hf (δ / 2) (by positivity)
  obtain ⟨D, hD⟩ := hg (δ / 2) (by positivity)
  refine ⟨C * D, fun x => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add]
  congr 2
  ring

@[fun_prop] theorem pow {f : F → ℝ} (hf : Mild f) : ∀ n : ℕ, Mild fun x => f x ^ n
  | 0 => by simpa using const 1
  | n + 1 => by simpa only [pow_succ] using (pow hf n).mul hf

@[fun_prop] theorem abs {f : F → ℝ} (hf : Mild f) : Mild fun x => |f x| := hf.norm

@[fun_prop] theorem cos (f : F → ℝ) : Mild fun x => cos (f x) := of_bound fun _ => abs_cos_le_one _

theorem exp_mul_norm (c : ℝ) : Mild fun x : F => exp (c * ‖x‖) := fun δ hδ =>
  ⟨exp (c ^ 2 / (4 * δ)), fun x => by
    rw [norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp, add_comm]
    exact mul_le_mul_sq_add hδ c _⟩

@[fun_prop] theorem id : Mild fun x : F => x := (exp_mul_norm 1).of_le fun x => by
  rw [norm_of_nonneg (exp_pos _).le, one_mul]
  linarith [add_one_le_exp ‖x‖]

@[fun_prop] theorem smul [NormedSpace ℝ E] {f : F → ℝ} (hf : Mild f) (hg : Mild g) : Mild fun x => f x • g x :=
  (hf.norm.mul hg.norm).of_le fun _ => (norm_smul ..).trans_le (le_abs_self _)

@[fun_prop] theorem inner [InnerProductSpace ℝ E] (hf : Mild f) (hg : Mild g) : Mild fun x => ⟪f x, g x⟫_ℝ :=
  (hf.norm.mul hg.norm).of_le fun _ => (abs_real_inner_le_norm ..).trans (le_abs_self _)

@[fun_prop] theorem clm [NormedSpace ℝ E] [NormedSpace ℝ E'] (A : E →L[ℝ] E') (hf : Mild f) : Mild fun x => A (f x) :=
  ((const ‖A‖).mul hf.norm).of_le fun _ => (A.le_opNorm _).trans (le_abs_self _)

@[fun_prop] theorem coord {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] {f : F → PiLp 2 β}
    (hf : Mild f) (i : ι) :
    Mild fun x => (f x).ofLp i := hf.of_le fun x => PiLp.norm_apply_le (f x) i

theorem exp_inner [InnerProductSpace ℝ F] (v : F) : Mild fun x => exp ⟪x, v⟫_ℝ :=
  (exp_mul_norm ‖v‖).of_le fun x => by
    rw [norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le, mul_comm]
    exact exp_le_exp.2 (real_inner_le_norm x v)

section
variable [NormedSpace ℝ F] [NormedSpace ℝ E']

/-- A function of mild growth, at a point that moves with the parameter, is bounded uniformly. -/
theorem eventually_le {X : Type*} [TopologicalSpace X] {x₀ : X} {g : E' → E} (hg : Mild g) {A : X → F →L[ℝ] E'}
    (hA : ContinuousAt A x₀) : MildNear (𝓝 x₀) (fun y => y) fun x y => g (A x y) := fun δ hδ => by
  obtain ⟨C, hC⟩ := hg (δ / (‖A x₀‖ + 1) ^ 2) (by positivity)
  refine ⟨|C|, (hA.norm.eventually_le_const (lt_add_one _)).mono fun x hx y => (hC _).trans ?_⟩
  grw [le_abs_self C, (A x).le_of_opNorm_le hx y, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

end

/-- A Gaussian times a mild function is bounded by a wider Gaussian. -/
theorem gaussianWeight_mul_norm_le (hf : Mild f) (hs : 0 < s) (lt : s < s') :
    ∃ C, 0 ≤ C ∧ ∀ x, gaussianWeight s x * ‖f x‖ ≤ C * gaussianWeight s' x := by
  obtain ⟨C, hC⟩ := hf (π * ((s ^ 2)⁻¹ - (s' ^ 2)⁻¹)) (mul_pos pi_pos (sub_pos.2 (by gcongr)))
  refine ⟨C, nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0)) (exp_pos _), fun x => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hC x) (gaussianWeight_pos _ _).le).trans_eq ?_
  rw [mul_left_comm, gaussianWeight, gaussianWeight, ← exp_add]
  congr 2
  ring

end Mild

end QL
