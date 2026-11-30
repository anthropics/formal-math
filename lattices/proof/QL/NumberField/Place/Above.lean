/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Place.Mean

/-! # The places above a place; traces and norms as sums and products over the places -/

public section

namespace QL

open NumberField Module

variable {E E' 𝕜 : Type} [Field E] [Field E'] [Algebra E' E] [RCLike 𝕜]

@[simp] theorem Place.below_apply (v : Place E 𝕜) (a : E') : v.below E' a = v (algebraMap E' E a) := rfl

variable [NumberField E]

open scoped Classical in
/-- The places of `E` above a place of `E'`. -/
@[expose] noncomputable def Place.above (E : Type) [Field E] [NumberField E] [Algebra E' E] (v' : Place E' 𝕜) :
    Finset (Place E 𝕜) := {v | v.below E' = v'}

@[simp] theorem Place.mem_above {v' : Place E' 𝕜} {v : Place E 𝕜} : v ∈ v'.above E ↔ v.below E' = v' := by
  simp [Place.above]

/-- A sum over the places of `E`, grouped by the places below. -/
theorem Place.sum_sum_above [NumberField E'] (x : Place E 𝕜 → ℝ) :
    ∑ v' : Place E' 𝕜, ∑ v ∈ v'.above E, x v = ∑ v, x v := by
  classical
  simpa [Place.above] using Finset.sum_fiberwise Finset.univ (Place.below E') x

variable [AllPlaces E 𝕜]

variable (E 𝕜) in
private theorem exists_bijective : ∃ f : 𝕜 →+* ℂ, Function.Bijective (f.comp : Place E 𝕜 → Place E ℂ) := by
  obtain ⟨f⟩ : Nonempty (𝕜 →+* ℂ) := RCLike.I_eq_zero_or_im_I_eq_one.elim
    (fun h => ⟨Complex.ofRealHom.comp (RCLike.realRingEquiv h)⟩) fun h => ⟨(RCLike.complexRingEquiv h).toRingHom⟩
  exact ⟨f, (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun _ _ e => RingHom.ext fun x => f.injective congr($e x), card_place.trans card_place.symm⟩⟩

section
variable [NumberField E']

/-- The values at the places above `v'` add up to the value at `v'` of the relative trace. -/
theorem Place.sum_above (v' : Place E' 𝕜) (x : E) : ∑ v ∈ v'.above E, v x = v' (Algebra.trace E' E x) := by
  obtain ⟨f, hf⟩ := exists_bijective E 𝕜
  let _ : Algebra E' ℂ := (f.comp v').toAlgebra
  have : FiniteDimensional E' E := FiniteDimensional.right ℚ E' E
  apply f.injective
  rw [map_sum]
  refine .trans ?_ (trace_eq_sum_embeddings ℂ (K := E') (x := x)).symm
  refine Finset.sum_bij (fun v hv => ⟨f.comp v, fun a => congr(f ($(Place.mem_above.1 hv) a))⟩) (by simp)
    (fun _ _ _ _ e => hf.1 (congrArg AlgHom.toRingHom e)) (fun σ _ => ?_) fun _ _ => rfl
  obtain ⟨v, hv⟩ := hf.2 σ.toRingHom
  exact ⟨v, Place.mem_above.2 (RingHom.ext fun a => f.injective (congr($hv _).trans (σ.commutes a))),
    AlgHom.coe_ringHom_injective hv⟩

theorem Place.card_above (v' : Place E' 𝕜) : (v'.above E).card = finrank E' E := by
  have h := v'.sum_above (E := E) 1
  rw [← map_one (algebraMap E' E), Algebra.trace_algebraMap, nsmul_one, map_natCast] at h
  simpa using h

theorem sum_below (x : Place E' 𝕜 → ℝ) : ∑ v : Place E 𝕜, x (v.below E') = finrank E' E * ∑ v', x v' := by
  rw [← Place.sum_sum_above (E' := E'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Finset.sum_congr rfl fun v hv => congrArg x (Place.mem_above.1 hv), Finset.sum_const, Place.card_above,
    nsmul_eq_mul]

theorem mean_below (x : Place E' 𝕜 → ℝ) : mean (fun v : Place E 𝕜 => x (v.below E')) = mean x := by
  have : FiniteDimensional E' E := FiniteDimensional.right ℚ E' E
  rw [mean, mean, sum_below, ← finrank_mul_finrank ℚ E' E, Nat.cast_mul, mul_comm (finrank ℚ E' : ℝ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]

end

theorem trace_eq_sum (a : E) : (Algebra.trace ℚ E a : 𝕜) = ∑ v : Place E 𝕜, v a := by
  rw [← Rat.coe_castHom, ← Place.sum_above (Rat.castHom 𝕜) a]
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => (hv (Place.mem_above.2 (Subsingleton.elim ..))).elim

theorem norm_eq_prod (a : E) : (Algebra.norm ℚ a : 𝕜) = ∏ v : Place E 𝕜, v a := by
  obtain ⟨f, hf⟩ := exists_bijective E 𝕜
  apply f.injective
  rw [map_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings, map_prod]
  exact (((RingHom.equivRatAlgHom E ℂ).bijective.comp hf).prod_comp fun σ => σ a).symm

/-- PAPER. P01 (10.1), the equation. -/
theorem mean_log_abs {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] {x : E} (hx : x ≠ 0) :
    mean (fun v : Place E 𝕜 => Real.log ‖v x‖) = Real.log |(Algebra.norm ℚ x : ℝ)| / finrank ℚ E := by
  rw [← RCLike.norm_ofReal (K := 𝕜), RCLike.ofReal_ratCast, norm_eq_prod, norm_prod,
    Real.log_prod fun v _ => by simpa, mean]

end QL
