/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Negacyclic.Basic

/-! # The reduction `R → R_q` -/

public section

namespace QL.Negacyclic

section
variable {N q : ℕ} [NeZero N]

/-- The representative in `R` with coefficients in `(-q/2, q/2]`. -/
@[expose] noncomputable def lift (a : NegacyclicMod N q) : Negacyclic ℤ N := ofCoefficients fun j => (a.coefficients j).valMinAbs

end

open Matrix

variable {ι κ : Type} {N q : ℕ}

@[simp] theorem natCast_self : (q : NegacyclicMod N q) = 0 := by
  rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]

variable [NeZero N]

theorem coefficients_reduce (a : Negacyclic ℤ N) (j : Fin N) :
    coefficients (reduceCoefficients q a) j = coefficients a j :=
  coefficients_map ..

@[simp] theorem coefficients_lift (a : NegacyclicMod N q) (j : Fin N) :
    coefficients (lift a) j = (coefficients a j).valMinAbs := by simp [lift]

@[simp] theorem reduce_lift (a : NegacyclicMod N q) : reduceCoefficients q (lift a) = a := by ext j; simp

theorem reduce_surjective : Function.Surjective (reduceCoefficients q : Negacyclic ℤ N → _) :=
  fun a => ⟨_, reduce_lift a⟩

theorem reduce_eq_zero_iff (a : Negacyclic ℤ N) : reduceCoefficients q a = 0 ↔ ∀ j, (q : ℤ) ∣ coefficients a j := by
  simp [← coefficients_eq_zero, funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem ker_reduce : RingHom.ker (reduceCoefficients q : Negacyclic ℤ N →+* _) = Ideal.span {(q : Negacyclic ℤ N)} := by
  ext a
  rw [RingHom.mem_ker, reduce_eq_zero_iff, Ideal.mem_span_singleton]
  refine ⟨fun h => ?_, by rintro ⟨r, rfl⟩ j; exact ⟨_, coefficients_natCast_mul q r j⟩⟩
  choose w hw using h
  exact ⟨ofCoefficients w, ext fun j => by rw [coefficients_natCast_mul, coefficients_ofCoefficients, hw]⟩

theorem reduce_eq_reduce_iff {a b : Negacyclic ℤ N} :
    reduceCoefficients q a = reduceCoefficients q b ↔ a - b ∈ Ideal.span {(q : Negacyclic ℤ N)} := by
  rw [← ker_reduce, RingHom.mem_ker, map_sub, sub_eq_zero]

theorem reduce_mem_map {I : Ideal (Negacyclic ℤ N)} (h : Ideal.span {(q : Negacyclic ℤ N)} ≤ I) {a : Negacyclic ℤ N} :
    reduceCoefficients q a ∈ I.map (reduceCoefficients q) ↔ a ∈ I := by
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ reduce_surjective, ← RingHom.ker_eq_comap_bot, ker_reduce,
    sup_eq_left.2 h]

/-- `R/qR` is `ℤ_q[X]/(X^N + 1)`. -/
@[expose] noncomputable def quotEquiv (N q : ℕ) [NeZero N] :
    (Negacyclic ℤ N ⧸ Ideal.span {(q : Negacyclic ℤ N)}) ≃+* NegacyclicMod N q :=
  (Ideal.quotEquivOfEq ker_reduce.symm).trans (RingHom.quotientKerEquivOfSurjective reduce_surjective)

theorem card_mod : Nat.card (NegacyclicMod N q) = q ^ N := by rw [natCard_eq, Nat.card_zmod]

section
omit [NeZero N]

/-- The reduction of vectors, as a map that is linear along `R → R_q`. -/
@[expose, simps] noncomputable def reduceVectorHom (q : ℕ) :
    (κ → Negacyclic ℤ N) →ₛₗ[reduceCoefficients (N := N) q] κ → NegacyclicMod N q where
  toFun := reduceVector q
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => map_mul ..

variable [Fintype κ] (A : Matrix ι κ (NegacyclicMod N q))

/-- The vectors `y` over `R` with `A y = 0` modulo `q`. -/
@[expose] noncomputable def kernelMod : Submodule (Negacyclic ℤ N) (κ → Negacyclic ℤ N) :=
  A.mulVecLin.ker.comap (reduceVectorHom q)

/-- The kernel contains `q R^κ`. -/
theorem smul_mem_kernelMod (y : κ → Negacyclic ℤ N) : (q : Negacyclic ℤ N) • y ∈ kernelMod A := by
  rw [kernelMod, Submodule.mem_comap, map_smulₛₗ, map_natCast, natCast_self, zero_smul]
  exact zero_mem _

end

/-- The kernel has index at most `q^(|ι| N)`. -/
theorem index_kernelMod [Fintype ι] [Fintype κ] (A : Matrix ι κ (NegacyclicMod N q)) (hq : q ≠ 0) :
    (kernelMod A).toAddSubgroup.index ≠ 0 ∧ (kernelMod A).toAddSubgroup.index ≤ q ^ (Fintype.card ι * N) := by
  have := NeZero.mk hq
  rw [kernelMod, ← LinearMap.ker_comp, LinearMap.ker_toAddSubgroup, AddSubgroup.index_ker]
  refine ⟨Nat.card_pos.ne', (AddSubgroup.card_le_card_addGroup _).trans_eq ?_⟩
  rw [Nat.card_fun, card_mod, Nat.card_eq_fintype_card, ← pow_mul, mul_comm]

end QL.Negacyclic
