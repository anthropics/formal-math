/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Archimedean
public import QLStatement.Base.Number.Quotients
public import QL.NumberField.Place.Mean
import QL.LinAlg.Span.Image

/-! # The rank of a submodule of `E^ι` over the ring of integers -/

public section

namespace QL

open NumberField Module
open scoped nonZeroDivisors

variable {E : Type} [Field E] {ι : Type} {X Y : Submodule (𝓞 E) (ι → E)}

@[simp] theorem moduleRank_bot : moduleRank (⊥ : Submodule (𝓞 E) (ι → E)) = 0 := by simp [moduleRank]

theorem moduleRank_mono [Fintype ι] (h : X ≤ Y) : moduleRank X ≤ moduleRank Y :=
  Submodule.finrank_mono (Submodule.span_mono h)

theorem moduleRank_le_card [Fintype ι] (X : Submodule (𝓞 E) (ι → E)) : moduleRank X ≤ Fintype.card ι :=
  (Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card E)

theorem moduleRank_eq_zero_iff [Fintype ι] : moduleRank X = 0 ↔ X = ⊥ := by
  rw [moduleRank, Submodule.finrank_eq_zero, Submodule.span_eq_bot, Submodule.eq_bot_iff]; rfl

theorem moduleRank_ideal_smul [Fintype ι] {𝔞 : Ideal (𝓞 E)} (h𝔞 : 𝔞 ≠ ⊥) : moduleRank (𝔞 • X) = moduleRank X := by
  refine le_antisymm (moduleRank_mono Submodule.smul_le_right)
    (Submodule.finrank_mono (Submodule.span_le.2 fun x hx => ?_))
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
  exact mem_linearSpan_of_smul_mem (RingOfIntegers.coe_ne_zero_iff.2 h0) (Submodule.smul_mem_smul ha hx)

variable [NumberField E]

/-- Every vector of `X_E` has a nonzero integer multiple in `X`. -/
theorem exists_nsmul_mem {x : ι → E} (hx : x ∈ Submodule.span E (X : Set (ι → E))) :
    ∃ d : ℕ, d ≠ 0 ∧ (d : E) • x ∈ X := by
  have := isLocalizedModule_id (Algebra.algebraMapSubmonoid (𝓞 E) ℤ⁰) (ι → E) E
  rw [← Set.image_id (X : Set (ι → E)), ← LinearMap.id_coe (R := 𝓞 E),
    ← Submodule.localized'_eq_span E (Algebra.algebraMapSubmonoid (𝓞 E) ℤ⁰)] at hx
  obtain ⟨y, hy, s, rfl⟩ := hx
  obtain ⟨d, hd, hs⟩ := s.2
  refine ⟨d.natAbs, Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero hd), ?_⟩
  rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul, Int.natCast_natAbs]
  have : d • IsLocalizedModule.mk' (LinearMap.id : (ι → E) →ₗ[𝓞 E] ι → E) y s ∈ X := by
    rwa [← algebraMap_smul (𝓞 E) d, hs, ← Submonoid.smul_def, IsLocalizedModule.mk'_cancel']
  rcases abs_choice d with e | e <;> simpa [e] using this

theorem finite_int_of_fg (hX : X.FG) : Module.Finite ℤ X :=
  have := Module.Finite.iff_fg.2 hX
  Module.Finite.trans (𝓞 E) X

/-- The rank over `ℤ`. -/
theorem finrank_int_eq_moduleRank_mul : finrank ℤ X = moduleRank X * finrank ℚ E := by
  let f : X →ₗ[ℤ] Submodule.span E (X : Set (ι → E)) :=
    ⟨⟨fun x => ⟨x, Submodule.subset_span x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : IsLocalizedModule ℤ⁰ f :=
    { map_units := (isLocalizedModule_id ℤ⁰ _ ℚ).map_units
      surj y := by
        obtain ⟨d, hd, hm⟩ := exists_nsmul_mem y.2
        exact ⟨(⟨_, hm⟩, ⟨d, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hd)⟩),
          Subtype.ext (by simp [f, Nat.cast_smul_eq_nsmul])⟩
      exists_of_eq e := ⟨1, congrArg _ (Subtype.ext congr(($e).1))⟩ }
  rw [← IsLocalizedModule.finrank_eq ℤ⁰ f le_rfl, moduleRank, mul_comm, finrank_mul_finrank,
    IsLocalization.finrank_eq ℚ ℤ⁰ le_rfl]

theorem span_inf_eq (X Y : Submodule (𝓞 E) (ι → E)) :
    Submodule.span E
      ((X ⊓ Y : Submodule (𝓞 E) (ι → E)) : Set (ι → E)) =
      Submodule.span E (X : Set (ι → E)) ⊓ Submodule.span E (Y : Set (ι → E)) := by
  refine le_antisymm (le_inf (Submodule.span_mono inf_le_left) (Submodule.span_mono inf_le_right)) fun x hx => ?_
  obtain ⟨d, hd, h₁⟩ := exists_nsmul_mem hx.1
  obtain ⟨c, hc, h₂⟩ := exists_nsmul_mem hx.2
  rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hd : (d : E) ≠ 0),
    ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hc : (c : E) ≠ 0)]
  simp only [Nat.cast_smul_eq_nsmul] at *
  exact Submodule.subset_span ⟨nsmul_mem h₁ c, smul_comm c d x ▸ nsmul_mem h₂ d⟩

theorem moduleRank_inf_add_sup [Fintype ι] (X Y : Submodule (𝓞 E) (ι → E)) :
    moduleRank (X ⊓ Y) + moduleRank (X ⊔ Y) = moduleRank X + moduleRank Y := by
  have e : Submodule.span E ((X ⊔ Y : Submodule (𝓞 E) (ι → E)) : Set (ι → E)) =
      Submodule.span E (X : Set (ι → E)) ⊔ Submodule.span E (Y : Set (ι → E)) :=
    le_antisymm (Submodule.span_le.2 fun _ hx => by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      exact Submodule.add_mem_sup (Submodule.subset_span hy) (Submodule.subset_span hz))
      (sup_le (Submodule.span_mono (le_sup_left : X ≤ X ⊔ Y)) (Submodule.span_mono (le_sup_right : Y ≤ X ⊔ Y)))
  rw [moduleRank, moduleRank, span_inf_eq, e, add_comm, Submodule.finrank_sup_add_finrank_inf_eq, moduleRank,
    moduleRank]

end QL
