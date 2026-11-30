/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Torus.Haar
import QL.Lattice.Euclid.Dual.Basic

/-! # The characters of the torus; Fourier coefficients of measures -/

public section

namespace QL.Euclid

open MeasureTheory Real Set
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {L : Submodule ℤ V}

theorem periodic_cexp {w : V} (hw : w ∈ dual L) : Periodic L fun x => Complex.exp (2 * π * Complex.I * ⟪w, x⟫_ℝ) :=
  fun v hv y => by
    obtain ⟨z, hz⟩ := (mem_dual.1 hw).2 v hv
    beta_reduce
    rw [inner_add_right, hz, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_intCast, mul_comm _ (z : ℂ),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The character `t ↦ exp(2πi ⟪w, t⟫)` of the torus. -/
noncomputable def character (w : dual L) : BoundedContinuousFunction (Torus L) ℂ :=
  .ofNormedAddCommGroup (fun t => Complex.exp (2 * π * Complex.I * ⟪(w : V), t.out⟫_ℝ))
    ((periodic_cexp w.2).continuous_out (by fun_prop)) 1 fun t => by simp [Complex.norm_exp]

theorem character_apply (w : dual L) (t : Torus L) :
    character w t = Complex.exp (2 * π * Complex.I * ⟪(w : V), t.out⟫_ℝ) := (rfl)

theorem character_pr (w : dual L) (x : V) : character w (pr L x) = Complex.exp (2 * π * Complex.I * ⟪(w : V), x⟫_ℝ) :=
  (periodic_cexp w.2).out x

@[simp] theorem norm_character (w : dual L) (t : Torus L) : ‖character w t‖ = 1 :=
  by simp [character_apply, Complex.norm_exp]

@[simp] theorem character_zero : character (0 : dual L) = 1 := by
  ext t
  simp [character_apply]

theorem character_add (w w' : dual L) : character (w + w') = character w * character w' := by
  ext t
  simp [character_apply, inner_add_left, mul_add, Complex.exp_add]

theorem character_neg (w : dual L) : character (-w) = star (character w) := by
  ext t
  simp [character_apply, ← Complex.exp_conj, Complex.conj_ofNat]

theorem character_apply_add (w : dual L) (s t : Torus L) : character w (s + t) = character w s * character w t := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp only [← QuotientAddGroup.mk_add, character_pr, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- The characters separate the points of the torus. -/
theorem eq_of_character_eq {s t : Torus L} (h : ∀ w : dual L, character w s = character w t) : s = t := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine QuotientAddGroup.eq_iff_sub_mem.2
    ((IsDiscreteLattice.dual_dual L).le (mem_dual.2 ⟨(linearSpan_full _).ge trivial, fun w hw => ?_⟩))
  have := h ⟨w, hw⟩
  rw [character_pr, character_pr, Complex.exp_eq_exp_iff_exists_int] at this
  obtain ⟨n, hn⟩ := this
  have shift : (⟪w, x⟫_ℝ : ℂ) = ⟪w, y⟫_ℝ + n := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hn]; ring)
  exact ⟨n, by rw [real_inner_comm, inner_sub_right, sub_eq_iff_eq_add']; exact_mod_cast shift⟩

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V}

theorem integral_character {w : dual L} (hw : w ≠ 0) : ∫ t, character w t ∂haar L = 0 := by
  have hn : ‖(w : V)‖ ≠ 0 := by simpa using hw
  have half : character w (pr L ((2 * ‖(w : V)‖ ^ 2)⁻¹ • (w : V))) = -1 := by
    rw [character_pr, real_inner_smul_right, real_inner_self_eq_norm_sq, ← Complex.exp_pi_mul_I,
      show (2 * ‖(w : V)‖ ^ 2)⁻¹ * ‖(w : V)‖ ^ 2 = 1 / 2 by field]
    push_cast
    ring_nf
  have h := integral_add_left_eq_self (μ := haar L) (character w) (pr L ((2 * ‖(w : V)‖ ^ 2)⁻¹ • (w : V)))
  simp only [character_apply_add, half, neg_one_mul, integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- A finite measure on the torus is determined by its Fourier coefficients. -/
theorem ext_character {ν ν' : Measure (Torus L)} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ w : dual L, ∫ t, character w t ∂ν = ∫ t, character w t ∂ν') : ν = ν' := by
  let S := Submodule.span ℂ (range (character (L := L)))
  have mem (w) : character w ∈ S := Submodule.subset_span ⟨w, rfl⟩
  have mul (x y) (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul hx hy))
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩
    exact ⟨w + w', character_add w w'⟩
  have conj {x} (hx : x ∈ S) : star x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨w, rfl⟩ := h; exact character_neg w ▸ mem (-w)
    | zero => simp
    | add _ _ _ _ a b => rw [star_add]; exact add_mem a b
    | smul _ _ _ a => rw [star_smul]; exact S.smul_mem _ a
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := { S.toSubalgebra (character_zero (L := L) ▸ mem 0) mul with star_mem' := conj }) (fun s t ne => ?_)
    fun g (hg : g ∈ S) => ?_
  · obtain ⟨w, hw⟩ := not_forall.1 (mt eq_of_character_eq ne)
    exact ⟨character w, ⟨_, ⟨_, mem w, rfl⟩, rfl⟩, hw⟩
  · induction hg using Submodule.span_induction with
    | mem _ h' => obtain ⟨w, rfl⟩ := h'; exact h w
    | zero => simp
    | add x y _ _ a b => simp [integral_add (x.integrable _) (y.integrable _), a, b]
    | smul _ _ _ a => simp [integral_const_mul, a]

/-- Uniformity modulo `L` in terms of Fourier coefficients. -/
theorem map_pr_eq_haar_iff [IsProbabilityMeasure μ] :
    μ.map (pr L) = haar L ↔ ∀ w ∈ dual L, w ≠ 0 → ∫ x, Complex.exp (2 * π * Complex.I * ⟪w, x⟫_ℝ) ∂μ = 0 := by
  have coef (w : dual L) : ∫ t, character w t ∂μ.map (pr L) = ∫ x, Complex.exp
    (2 * π * Complex.I * ⟪(w : V), x⟫_ℝ) ∂μ :=
    (periodic_cexp w.2).integral_map_pr (by fun_prop) μ
  refine ⟨fun h w hw h0 => by rw [← coef ⟨w, hw⟩, h, integral_character (by simpa using h0)],
    fun h => ext_character fun w => ?_⟩
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  · rw [coef, h w w.2 (by simpa using h0), integral_character h0]

end QL.Euclid
