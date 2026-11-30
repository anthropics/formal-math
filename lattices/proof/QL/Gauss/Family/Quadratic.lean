/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Weight.Mild
public import QL.Analysis.Operator.Order
import QL.Num.Field.Inequality
import QL.Analysis.Operator.Definite

/-! # Polynomials of degree two whose coefficients depend on a parameter: the exponents of Gaussian families -/

public section

namespace QL

open Real Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ContDiff

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞}
  {e k : X → V → ℝ} {x₀ : X}

/-- The coefficients of a polynomial of degree at most two on `V`: a bilinear form in `(y, 1)`. -/
@[expose] def Quadric (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type := V × ℝ →L[ℝ] V × ℝ →L[ℝ] ℝ

noncomputable instance : NormedAddCommGroup (Quadric V) := inferInstanceAs (NormedAddCommGroup (_ →L[ℝ] _))

noncomputable instance : NormedSpace ℝ (Quadric V) := inferInstanceAs (NormedSpace ℝ (_ →L[ℝ] _))

/-- The value at `y`, as a linear form in the coefficients. -/
@[expose] noncomputable def Quadric.eval (y : V) : Quadric V →L[ℝ] ℝ :=
  apply ℝ ℝ (y, (1 : ℝ)) ∘L apply ℝ (V × ℝ →L[ℝ] ℝ) (y, (1 : ℝ))

@[fun_prop] theorem Quadric.continuous_eval : Continuous (Quadric.eval : V → Quadric V →L[ℝ] ℝ) :=
  Continuous.clm_comp (by fun_prop) (by fun_prop)

theorem Quadric.norm_eval_le (y : V) : ‖Quadric.eval y‖ ≤ ‖y‖ ^ 2 + 1 := by
  have norm_le : ‖(y, (1 : ℝ))‖ ^ 2 ≤ ‖y‖ ^ 2 + 1 := by rcases le_total ‖y‖ 1 with h | h <;> simp [h]
  refine opNorm_le_bound _ (by positivity) fun q => (le_opNorm₂ q _ _).trans ?_
  rw [mul_assoc, mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_right norm_le (norm_nonneg q)

@[fun_prop] theorem Quadric.mild_eval : Mild (Quadric.eval : V → Quadric V →L[ℝ] ℝ) :=
  (by fun_prop : Mild fun y : V => ‖y‖ ^ 2 + 1).of_le fun y => (norm_eval_le y).trans (le_abs_self _)

/-- `e x` is a polynomial of degree at most two whose coefficients are `Cⁿ` at `x₀`. -/
@[expose] def IsQuadratic (n : ℕ∞) (e : X → V → ℝ) (x₀ : X) : Prop :=
  ∃ q : X → Quadric V, ContDiffAt ℝ n q x₀ ∧ ∀ x y, e x y = Quadric.eval y (q x)

/-- `g` grows at least like a multiple of `‖y‖²`. -/
@[expose] def Coercive (g : V → ℝ) : Prop := ∃ δ > 0, ∃ C, ∀ y, δ * ‖y‖ ^ 2 ≤ g y + C

/-- The same, uniformly along `l`. -/
@[expose] def CoerciveNear {X : Type*} (l : Filter X) (e : X → V → ℝ) : Prop :=
  ∃ δ > 0, ∃ C, ∀ᶠ x in l, ∀ y, δ * ‖y‖ ^ 2 ≤ e x y + C

omit [NormedSpace ℝ V] in
theorem CoerciveNear.eventually {X : Type*} {l : Filter X} {e : X → V → ℝ} (h : CoerciveNear l e) :
    ∀ᶠ x in l, Coercive (e x) :=
  have ⟨δ, hδ, C, near⟩ := h
  near.mono fun _ hx => ⟨δ, hδ, C, hx⟩

/-- The exponents of a family of Gaussian functions that is `Cⁿ` at `x₀`. -/
structure GaussFamily (n : ℕ∞) (e : X → V → ℝ) (x₀ : X) : Prop where
  quadratic : IsQuadratic n e x₀
  grows : Coercive (e x₀)

theorem IsQuadratic.smul {r : X → ℝ} (hr : ContDiffAt ℝ n r x₀) (he : IsQuadratic n e x₀) :
    IsQuadratic n (fun x y => r x * e x y) x₀ :=
  have ⟨q, hq, eq⟩ := he
  ⟨fun x => r x • q x, hr.smul hq, by simp [eq]⟩

theorem IsQuadratic.add (he : IsQuadratic n e x₀) (hk : IsQuadratic n k x₀) :
    IsQuadratic n (fun x y => e x y + k x y) x₀ :=
  have ⟨q, hq, eq⟩ := he
  have ⟨q', hq', eq'⟩ := hk
  ⟨fun x => q x + q' x, hq.add hq', by simp [eq, eq']⟩

theorem IsQuadratic.mild (he : IsQuadratic n e x₀) (x : X) : Mild (e x) := by
  obtain ⟨q, -, eq⟩ := he
  exact funext (eq x) ▸ Quadric.mild_eval.clm (apply ℝ ℝ (q x))

theorem IsQuadratic.continuous (he : IsQuadratic n e x₀) (x : X) : Continuous (e x) := by
  obtain ⟨q, -, eq⟩ := he
  exact funext (eq x) ▸ Quadric.continuous_eval.clm_apply continuous_const

theorem IsQuadratic.comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {γ : Y → X} {y₀ : Y}
    (he : IsQuadratic ⊤ e (γ y₀)) (hγ : ContDiffAt ℝ n γ y₀) : IsQuadratic n (fun y => e (γ y)) y₀ :=
  have ⟨q, hq, eq⟩ := he
  ⟨q ∘ γ, (hq.of_le (mod_cast le_top)).comp y₀ hγ, fun _ => eq _⟩

theorem GaussFamily.comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {γ : Y → X} {y₀ : Y}
    (he : GaussFamily ⊤ e (γ y₀)) (hγ : ContDiffAt ℝ n γ y₀) : GaussFamily n (fun y => e (γ y)) y₀ :=
  ⟨he.quadratic.comp hγ, he.grows⟩

/-- The derivative in the parameter is taken on the coefficients. -/
theorem Quadric.fderiv_eq {q : X → Quadric V} {D : X →L[ℝ] Quadric V} (hq : HasFDerivAt q D x₀)
    (eq : ∀ x y, e x y = eval y (q x)) {y : V} {e' : X →L[ℝ] ℝ} (he' : HasFDerivAt (e · y) e' x₀) : e' = eval y ∘L D :=
  he'.unique (by simpa only [eq] using! (eval y).hasFDerivAt.comp x₀ hq)

@[inherit_doc Quadric.fderiv_eq]
theorem Quadric.deriv_eq {e : ℝ → V → ℝ} {q : ℝ → Quadric V} {D : Quadric V} {t : ℝ} (hq : HasDerivAt q D t)
    (eq : ∀ x y, e x y = eval y (q x)) {y : V} {e' : ℝ} (he' : HasDerivAt (e · y) e' t) : e' = eval y D := by
  simpa using congr($(fderiv_eq hq.hasFDerivAt eq he'.hasFDerivAt) 1)

/-- The derivative of a polynomial in the parameter is a polynomial. -/
theorem IsQuadratic.deriv {e : ℝ → V → ℝ} {e' : V → ℝ} {t : ℝ} (he : IsQuadratic 1 e t)
    (he' : ∀ y, HasDerivAt (e · y) (e' y) t) : IsQuadratic n (fun _ => e') x₀ := by
  obtain ⟨q, hq, eq⟩ := he
  exact ⟨_, contDiffAt_const, fun _ y => Quadric.deriv_eq (hq.differentiableAt one_ne_zero).hasDerivAt eq (he' y)⟩

theorem Coercive.eventually {q : Quadric V} (hq : Coercive (Quadric.eval · q)) :
    CoerciveNear (𝓝 q) fun p y => Quadric.eval y p := by
  obtain ⟨δ, hδ, C, le⟩ := hq
  refine ⟨δ / 2, half_pos hδ, C + δ / 2, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds q (half_pos hδ)] with p hp y
  have change : ‖Quadric.eval y (p - q)‖ ≤ (‖y‖ ^ 2 + 1) * (δ / 2) :=
    le_of_opNorm_le_of_le _ (Quadric.norm_eval_le y) (mem_closedBall_iff_norm.1 hp)
  rw [map_sub] at change
  linarith [le y, (abs_le.1 change).1]

theorem GaussFamily.eventually_grows (he : GaussFamily n e x₀) : CoerciveNear (𝓝 x₀) e := by
  obtain ⟨⟨q, hq, eq⟩, grows⟩ := he
  obtain ⟨δ, hδ, C, near⟩ := Coercive.eventually (q := q x₀) (funext (eq x₀) ▸ grows)
  exact ⟨δ, hδ, C, by simpa only [eq] using hq.continuousAt.eventually near⟩

section Inner
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {A B : X → V →L[ℝ] W} {c d : X → W}

theorem IsQuadratic.inner (hA : ContDiffAt ℝ n A x₀) (hc : ContDiffAt ℝ n c x₀) (hB : ContDiffAt ℝ n B x₀)
    (hd : ContDiffAt ℝ n d x₀) : IsQuadratic n (fun x y => ⟪A x y + c x, B x y + d x⟫_ℝ) x₀ := by
  have affine {A : X → V →L[ℝ] W} {c : X → W} (hA : ContDiffAt ℝ n A x₀) (hc : ContDiffAt ℝ n c x₀) :
      ContDiffAt ℝ n (fun x => A x ∘L fst ℝ V ℝ + (snd ℝ V ℝ).smulRight (c x)) x₀ := by fun_prop
  exact ⟨_, ((compL ℝ _ W ℝ).flip.contDiff.contDiffAt.comp x₀ (affine hB hd)).clm_comp
    ((contDiffAt_const (c := innerSL ℝ)).clm_comp (affine hA hc)),
      fun x y => (by simp : _ = ⟪A x y + (1 : ℝ) • c x, B x y + (1 : ℝ) • d x⟫_ℝ)⟩

theorem IsQuadratic.const {r : X → ℝ} (hr : ContDiffAt ℝ n r x₀) : IsQuadratic n (fun x (_ : V) => r x) x₀ := by
  simpa using IsQuadratic.inner (A := fun _ => (0 : V →L[ℝ] ℝ)) (B := fun _ => 0) (c := fun _ => 1) contDiffAt_const
    contDiffAt_const contDiffAt_const hr

/-- The phase `2π ⟨y, c⟩` of a Fourier series. -/
theorem IsQuadratic.phase {c : X → W} (hc : ContDiffAt ℝ n c x₀) :
    IsQuadratic n (fun x y => 2 * π * ⟪y, c x⟫_ℝ) x₀ := by
  simpa using (IsQuadratic.inner (A := fun _ => .id ℝ W) (B := fun _ => 0) (c := fun _ => 0) contDiffAt_const
    contDiffAt_const contDiffAt_const hc).smul (r := fun _ => 2 * π) contDiffAt_const

theorem GaussFamily.inner (hA : ContDiffAt ℝ n A x₀) (hc : ContDiffAt ℝ n c x₀) (hB : ContDiffAt ℝ n B x₀)
    (hd : ContDiffAt ℝ n d x₀) {δ : ℝ} (hδ : 0 < δ) (le : ∀ y, δ * ‖y‖ ^ 2 ≤ ⟪A x₀ y, B x₀ y⟫_ℝ) :
    GaussFamily n (fun x y => ⟪A x y + c x, B x y + d x⟫_ℝ) x₀ := by
  let K := ‖A x₀‖ * ‖d x₀‖ + ‖c x₀‖ * ‖B x₀‖
  refine ⟨.inner hA hc hB hd, δ / 2, half_pos hδ, K ^ 2 / (4 * (δ / 2)) - ⟪c x₀, d x₀⟫_ℝ, fun y => ?_⟩
  have cross : |⟪A x₀ y, d x₀⟫_ℝ + ⟪c x₀, B x₀ y⟫_ℝ| ≤ K * ‖y‖ := by
    grw [abs_add_le, abs_real_inner_le_norm, abs_real_inner_le_norm, le_opNorm, le_opNorm]
    exact le_of_eq (by ring)
  simp only [inner_add_left, inner_add_right]
  linarith [le y, mul_le_mul_sq_add (half_pos hδ) K ‖y‖, neg_abs_le (⟪A x₀ y, d x₀⟫_ℝ + ⟪c x₀, B x₀ y⟫_ℝ)]

/-- The lattice and the center move: `ρ(A y + c)`. -/
theorem GaussFamily.normSq [FiniteDimensional ℝ V] (hA : ContDiffAt ℝ n A x₀) (hc : ContDiffAt ℝ n c x₀)
    (inj : Function.Injective (A x₀)) : GaussFamily n (fun x y => ‖A x y + c x‖ ^ 2) x₀ := by
  obtain ⟨K, hK, anti⟩ := (A x₀ : V →ₗ[ℝ] W).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 inj)
  simp only [← real_inner_self_eq_norm_sq]
  refine .inner hA hc hA hc (δ := ((K : ℝ) ^ 2)⁻¹) (by positivity) fun y => ?_
  rw [real_inner_self_eq_norm_sq, inv_mul_le_iff₀ (by positivity), ← mul_pow]
  gcongr
  exact ZeroHomClass.bound_of_antilipschitz _ anti y

/-- The width and the center move: `ρ_s(y + c)`. -/
theorem GaussFamily.width {s : X → ℝ} (hs : ContDiffAt ℝ n s x₀) (hc : ContDiffAt ℝ n c x₀) (ne : s x₀ ≠ 0) :
    GaussFamily n (fun x y => ‖y + c x‖ ^ 2 / s x ^ 2) x₀ := by
  have scale : ContDiffAt ℝ n (fun x => (s x ^ 2)⁻¹) x₀ := (hs.pow 2).inv (pow_ne_zero 2 ne)
  have family := GaussFamily.inner (A := fun _ => .id ℝ W) (B := fun x => (s x ^ 2)⁻¹ • .id ℝ W) contDiffAt_const hc
    (by fun_prop) (scale.smul hc) (δ := (s x₀ ^ 2)⁻¹) (by positivity) fun y => by simp [inner_smul_right]
  simpa [← smul_add, inner_smul_right, div_eq_inv_mul] using family

/-- The form and the center move: `exp (-π (y + c)ᵀ Z (y + c))`. -/
theorem GaussFamily.qf [FiniteDimensional ℝ W] {Z : X → Operator.Op W} (hZ : ContDiffAt ℝ n Z x₀)
    (hc : ContDiffAt ℝ n c x₀) (pos : Operator.IsPositiveDefinite (Z x₀)) :
    GaussFamily n (fun x y => Operator.qf (Z x) (y + c x)) x₀ := by
  obtain ⟨δ, hδ, le⟩ := pos.exists_smul_one_le
  have family := GaussFamily.inner (A := fun _ => .id ℝ W) contDiffAt_const hc hZ (hZ.clm_apply hc) hδ
    fun y => by simpa using! Operator.qf_mono le y
  simpa [← map_add] using! family

theorem Operator.IsPositiveDefinite.gaussFamily [FiniteDimensional ℝ W] {Z : Operator.Op W}
    (pos : Operator.IsPositiveDefinite Z) : GaussFamily n Operator.qf Z := by
  simpa only [add_zero] using! GaussFamily.qf (c := fun _ => 0) contDiffAt_id contDiffAt_const pos

end Inner

end QL
