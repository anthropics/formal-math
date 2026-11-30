/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Order.Reduced
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
public import QL.Tactic.Small

/-! # The ring homomorphisms of a reduced order `A` to `ℂ` are those of the algebra `ℚ ⊗ A` -/

public section

namespace QL

open Module
open scoped TensorProduct

variable {A : Type} [CommRing A] [Module.Finite ℤ A]

/-- The kernel of a homomorphism to a domain of characteristic zero is a minimal prime ideal. -/
theorem ker_mem_minimalPrimes {B : Type} [CommRing B] [IsDomain B] [CharZero B] (ψ : A →+* B) :
    RingHom.ker ψ ∈ minimalPrimes A := by
  have := RingHom.ker_isPrime ψ
  have under : (RingHom.ker ψ).under ℤ = ⊥ := by
    rw [Ideal.under, RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
    exact RingHom.injective_int _
  simpa [under] using Ideal.IsIntegral.mem_minimalPrimes_map_under (R := ℤ) (RingHom.ker ψ)

variable [Module.Free ℤ A] [IsReduced A]

instance : IsReduced (ℚ ⊗[ℤ] A) := ⟨fun x nil => by
  let b := finBasis ℤ A
  obtain ⟨⟨d, hd⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) ((b.baseChange ℚ).repr x)
  choose z hz using integral
  have multiple : 1 ⊗ₜ b.equivFun.symm z = d • x := (b.baseChange ℚ).ext_elem fun i => by
    rw [Basis.baseChange_repr_tmul, Basis.equivFun_symm_apply, Basis.repr_sum_self, map_zsmul]
    simpa using hz i
  have zero := ((IsNilpotent.map_iff (f := (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] ℚ ⊗[ℤ] A))
    (Algebra.TensorProduct.includeRight_injective Int.cast_injective)).1 (multiple ▸ nil.smul d :)).eq_zero
  rw [zero, TensorProduct.tmul_zero, ← Int.cast_smul_eq_zsmul ℚ, eq_comm, smul_eq_zero] at multiple
  exact multiple.resolve_left (mod_cast nonZeroDivisors.ne_zero hd)⟩

omit [Module.Free ℤ A] [Module.Finite ℤ A] [IsReduced A] in
private theorem bijective_restrict :
    Function.Bijective fun ψ : ℚ ⊗[ℤ] A →+* ℂ =>
      ψ.comp (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] ℚ ⊗[ℤ] A).toRingHom := by
  refine ⟨fun f g e => ?_, fun ψ => ⟨(Algebra.TensorProduct.lift (Algebra.ofId ℚ ℂ) ψ.toIntAlgHom
    fun _ _ => .all ..).toRingHom, RingHom.ext fun a => by simp⟩⟩
  have : f.toRatAlgHom = g.toRatAlgHom :=
    Algebra.TensorProduct.ext (Subsingleton.elim ..) (AlgHom.ext (RingHom.congr_fun e))
  exact congrArg AlgHom.toRingHom this

omit [IsReduced A] in
instance : Finite (A →+* ℂ) := .of_surjective _ bijective_restrict.2

theorem ext_hom_int {x y : A} (h : ∀ ψ : A →+* ℂ, ψ x = ψ y) : x = y :=
  Algebra.TensorProduct.includeRight_injective (A := ℚ) Int.cast_injective (ext_hom fun ψ => h (ψ.comp _))

omit [IsReduced A] in
private theorem trace_tmul (y : A) : Algebra.trace ℚ (ℚ ⊗[ℤ] A) (1 ⊗ₜ y) = Algebra.trace ℤ A y := by
  rw [Algebra.trace_apply, show Algebra.lmul ℚ (ℚ ⊗[ℤ] A) (1 ⊗ₜ y) = (Algebra.lmul ℤ A y).baseChange ℚ by ext; simp,
    LinearMap.trace_baseChange]
  rfl

theorem discr_ne_zero_of_isReduced {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) :
    Algebra.discr ℤ b ≠ 0 := by
  have cast : Algebra.traceMatrix ℚ (b.baseChange ℚ) = (Algebra.traceMatrix ℤ b).map Int.cast := by
    ext i j
    simp [trace_tmul]
  simpa [cast, ← Int.cast_det, Algebra.discr_def] using (isUnit_det_traceMatrix (b.baseChange ℚ)).ne_zero

variable [Fintype (A →+* ℂ)]

theorem card_ringHom_int : Fintype.card (A →+* ℂ) = finrank ℤ A := by
  have := Fintype.ofFinite (ℚ ⊗[ℤ] A →+* ℂ)
  rw [← Fintype.card_of_bijective bijective_restrict, card_ringHom, finrank_baseChange]

theorem trace_int_eq_sum_hom (y : A) : (Algebra.trace ℤ A y : ℂ) = ∑ ψ : A →+* ℂ, ψ y := by
  have := Fintype.ofFinite (ℚ ⊗[ℤ] A →+* ℂ)
  rw [← bijective_restrict.sum_comp, ← Rat.cast_intCast, ← trace_tmul, trace_eq_sum_hom]
  rfl

end QL
