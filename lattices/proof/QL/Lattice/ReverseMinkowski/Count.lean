/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Basic
import Mathlib.MeasureTheory.Function.L2Space
import QL.Gauss.Subgauss.Moments
import QL.Lattice.ReverseMinkowski.Approximation
import QL.Lattice.ReverseMinkowski.Lift
import QL.LinAlg.Euclid.Bessel

/-! # The number of short vectors of a weakly stable lattice

[LRR26, Lemma 4.3]. In `L²(μ)`, for the lift `μ`, the characters of the lattice points are orthonormal, and those of
short points are near to the space of polynomials of degree at most `d`, whose dimension is at most `(n + 1)^d`. -/

public section

namespace QL.ReverseMinkowski

open Real MeasureTheory Euclid Submodule Set Module
open scoped InnerProductSpace ENNReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} {e : ι → V} {d : ℕ} {w : V}

/-! ## Polynomials in the linear forms `⟪e i, x⟫` -/

/-- The constant `1` and the linear forms `⟪e i, x⟫`. -/
private noncomputable def factor (e : ι → V) : Option ι → V → ℂ
  | none => 1
  | some i => fun x => ⟪e i, x⟫_ℝ

/-- A product of `d` factors: a monomial of degree at most `d`. -/
private noncomputable def monomial (e : ι → V) (c : Fin d → Option ι) : V → ℂ := ∏ j, factor e (c j)

private theorem inner_mem_span (hw : w ∈ span ℝ (range e)) :
    (fun x => (⟪w, x⟫_ℝ : ℂ)) ∈ span ℂ (range (factor e)) := by
  induction hw using span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact subset_span ⟨some i, rfl⟩
  | zero => simpa only [inner_zero_left] using! zero_mem (span ℂ (range (factor e)))
  | add _ _ _ _ h h' => simpa [inner_add_left] using! add_mem h h'
  | smul a _ _ h => simpa [inner_smul_left] using! smul_mem _ (a : ℂ) h

private theorem span_factor_pow_le : span ℂ (range (factor e)) ^ d ≤ span ℂ (range (monomial (d := d) e)) := by
  rw [span_pow]
  refine span_mono fun f hf => ?_
  obtain ⟨g, rfl⟩ := Set.mem_pow.1 hf
  choose c hc using fun j => (g j).2
  exact ⟨c, by simp only [monomial, hc, List.prod_ofFn]⟩

/-- The Taylor polynomial of degree `d` at `⟪w, x⟫` is a polynomial of degree at most `d`. -/
private theorem eeTaylor_mem_span (hw : w ∈ span ℝ (range e)) :
    (fun x => eeTaylor (d + 1) ⟪w, x⟫_ℝ) ∈ span ℂ (range (monomial (d := d) e)) := by
  have power (k : ℕ) (hk : k ≤ d) : (fun x => (⟪w, x⟫_ℝ : ℂ)) ^ k ∈ span ℂ (range (factor e)) ^ d := by
    have padded := Submodule.mul_mem_mul (pow_mem_pow _ (inner_mem_span hw) k)
      (pow_mem_pow (span ℂ (range (factor e))) (subset_span ⟨none, rfl⟩) (d - k))
    rwa [← pow_add, Nat.add_sub_cancel' hk, factor, one_pow, mul_one] at padded
  have expand : (fun x => eeTaylor (d + 1) ⟪w, x⟫_ℝ) = ∑ k ∈ Finset.range (d + 1),
      ((2 * π * Complex.I) ^ k / k.factorial : ℂ) • (fun x => (⟪w, x⟫_ℝ : ℂ)) ^ k := by
    ext x
    simp only [eeTaylor, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mul_pow, div_mul_eq_mul_div]
  rw [expand]
  exact sum_mem fun k hk => smul_mem _ _ (span_factor_pow_le (power k (Finset.mem_range_succ_iff.1 hk)))

/-! ## The space `L²(μ)` -/

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A linear combination of functions in `L²(μ)` agrees almost everywhere with a combination of their classes. -/
private theorem exists_mem_span_toLp {κ : Type} {g : κ → Ω → ℂ} (hg : ∀ k, MemLp (g k) 2 μ) {f : Ω → ℂ}
    (hf : f ∈ span ℂ (range g)) : ∃ q ∈ span ℂ (range fun k => (hg k).toLp), q =ᵐ[μ] f := by
  induction hf using span_induction with
  | mem _ h => obtain ⟨k, rfl⟩ := h; exact ⟨_, subset_span ⟨k, rfl⟩, MemLp.coeFn_toLp _⟩
  | zero => exact ⟨0, zero_mem _, Lp.coeFn_zero ..⟩
  | add _ _ _ _ h h' =>
    obtain ⟨q, mem, eq⟩ := h
    obtain ⟨q', mem', eq'⟩ := h'
    exact ⟨q + q', add_mem mem mem', (Lp.coeFn_add ..).trans (eq.add eq')⟩
  | smul a _ _ h =>
    obtain ⟨q, mem, eq⟩ := h
    exact ⟨a • q, smul_mem _ a mem, (Lp.coeFn_smul ..).trans (eq.const_smul a)⟩

private theorem norm_sq_eq_integral (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  simp only [inner_self_eq_norm_sq]

end

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ] {L : Submodule ℤ V}

private theorem memLp_factor {s : ℝ} (h : Subgauss μ id s) (hs : 0 < s) (hd : 0 < d) (o : Option ι) :
    MemLp (factor e o) (2 * d : ℕ) μ := by
  obtain _ | i := o
  · exact memLp_const 1
  have moment := ((h.integral_inner_pow_two_mul_le aemeasurable_id hs (e i) hd).1.div_const ((2 * π) ^ (2 * d))).norm
  refine (integrable_norm_rpow_iff (by unfold factor; fun_prop)
    (by simpa using hd.ne') (ENNReal.natCast_ne_top _)).1 ?_
  simpa [factor, ← div_pow, mul_div_cancel_left₀ _ two_pi_pos.ne', real_inner_comm, -Nat.cast_mul] using moment

/-- Hölder's inequality for the `d` factors. -/
private theorem memLp_monomial {s : ℝ} (h : Subgauss μ id s) (hs : 0 < s) (hd : 0 < d) (c : Fin d → Option ι) :
    MemLp (monomial e c) 2 μ := by
  have exponent : (∑ _j : Fin d, ((2 * d : ℕ) : ℝ≥0∞)⁻¹)⁻¹ = 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul,
      ENNReal.mul_inv (a := (2 : ℕ)) (by simp) (by simp), mul_left_comm,
      ENNReal.mul_inv_cancel (by simpa using hd.ne') (by simp), mul_one, inv_inv, Nat.cast_ofNat]
  exact exponent ▸ MemLp.prod fun j _ => memLp_factor h hs hd (c j)

/-- The character `χ_w` as a member of `L²(μ)`. -/
private noncomputable def character (μ : Measure V) [IsProbabilityMeasure μ] (w : V) : Lp ℂ 2 μ :=
  MemLp.toLp (fun x => ee ⟪w, x⟫_ℝ)
    (.of_bound (by simp only [ee_eq_exp]; fun_prop) 1 (.of_forall fun _ => (norm_ee _).le))

private theorem coeFn_character (w : V) : character μ w =ᵐ[μ] fun x => ee ⟪w, x⟫_ℝ := MemLp.coeFn_toLp _

private theorem inner_character (v w : V) : ⟪character μ v, character μ w⟫_ℂ = ∫ x, ee ⟪w - v, x⟫_ℝ ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_character (μ := μ) v, coeFn_character (μ := μ) w] with x hv hw
  rw [hv, hw, RCLike.inner_apply, conj_ee, inner_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul]

/-- The first claim in the proof of [LRR26, Lemma 4.3]. -/
private theorem IsLift.orthonormal (h : IsLift L μ) : Orthonormal ℂ fun w : L => character μ w := by
  classical
  refine orthonormal_iff_ite.2 fun v w => ?_
  rw [inner_character]
  split_ifs with same
  · simp [same]
  · exact h.integral_ee _ (sub_mem w.2 v.2) (sub_ne_zero.2 fun eq => same (Subtype.ext eq.symm))

/-! ## The count -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- [LRR26, Lemma 4.3] in the form `|S| ≤ 2 (n + 1)^d` that its proof gives, with `d = ⌊100 r²⌋` and the rank `n`. -/
theorem card_le [FiniteDimensional ℝ V] (h : IsDiscreteLattice L) (stable : ∀ W ≤ L, 1 ≤ covolume W) {r : ℝ}
    (hr : 1 ≤ r) (S : Finset L) (short : ∀ w ∈ S, ‖(w : V)‖ ≤ r) :
    S.card ≤ 2 * (latticeRank L + 1) ^ ⌊100 * r ^ 2⌋₊ := by
  borelize V
  obtain ⟨μ, lift⟩ := exists_isLift h stable
  have := lift.prob
  obtain ⟨b, hb⟩ := exists_isBasis h
  set d := ⌊100 * r ^ 2⌋₊
  have degree_pos : 0 < d := Nat.floor_pos.2 (by nlinarith)
  have degree_large : 100 * r ^ 2 ≤ (d + 1 : ℕ) := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have memLp (c : Fin d → _) : MemLp (monomial b c) 2 μ := memLp_monomial lift.subgauss (by positivity) degree_pos c
  let P := span ℂ (range fun c => (memLp c).toLp)
  have : FiniteDimensional ℂ P := .span_of_finite ℂ (finite_range _)
  have near (w : S) : ∃ q ∈ P, ‖character μ w - q‖ ^ 2 ≤ 1 / 2 := by
    obtain ⟨q, mem, eq⟩ := exists_mem_span_toLp memLp
      (eeTaylor_mem_span (span_subset_span ℤ ℝ _ (hb.spannedLattice_eq.ge w.1.2)))
    refine ⟨q, mem, le_of_eq_of_le ?_
      (integral_norm_sub_eeTaylor_sq_le lift.subgauss hr (short w w.2) degree_large)⟩
    refine (norm_sq_eq_integral _).trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (character μ w) q, coeFn_character (μ := μ) w, eq] with x sub left right
    rw [sub, Pi.sub_apply, left, right]
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ 2 * finrank ℂ P := (lift.orthonormal.comp _ Subtype.val_injective).card_le_two_mul_finrank P near
    _ ≤ 2 * (latticeRank L + 1) ^ d := by simpa using! finrank_range_le_card (R := ℂ) fun c => (memLp c).toLp

end QL.ReverseMinkowski
