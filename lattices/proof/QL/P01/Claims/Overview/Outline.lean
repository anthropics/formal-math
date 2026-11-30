/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Weyl.Tab
public import QLStatement.Base.Machine.Run
import QL.Close.Words.Shapes
public import QL.NumberField.RealSubfield.Field
import QL.NumberField.RealSubfield.PrimeTwo

/-! # Sentences of the Overview and of Section 1 that join numbered statements -/

public section

namespace QL

open Matrix Polynomial NumberField

/-! ## Conventions -/

/-- PAPER. P01 Overview, «Results» (conventions): an object of `b` bits is given to a program in `κ` words, that is, in
`β = 64 κ ≤ b + 63` bits. -/
theorem exists_gives_bits_le {α : Type} [Enc α] (x : α) :
    ∃ κ input, Gives κ input x ∧ bits input ≤ bitSize x + 63 := by
  obtain ⟨input, gives⟩ := Common.exists_gives (κ := (bitSize x + 63) / 64) (x := x) (by unfold bitSize; omega)
  refine ⟨_, input, gives, ?_⟩
  rw [bits, gives.1]
  exact Nat.mul_div_le _ 64

/-! ## Integral forms -/

/-- PAPER. P01 Overview, «Informal outline of the methods» (integral forms): the flag vectors are the multiples of the
vectors in the orbit of a highest weight vector. -/
theorem isFlagTensor_iff_of_isHighest {δ : ℕ} {ν : Shape δ} {F : Type} [Field F] {v y : Tab ν → F}
    (hv : (tabRep ν).IsHighest ν v) : IsFlagTensor ν.len y ↔
      ∃ (z : F) (γ : Matrix (Fin δ) (Fin δ) F), IsUnit γ ∧ y = z • (tabRep ν).mat γ *ᵥ v := by
  obtain ⟨c, rfl⟩ : ∃ c, v = c • hw ν F := ⟨_, eq_smul_hw hv.mem⟩
  have c_ne : c ≠ 0 := left_ne_zero_of_smul hv.ne_zero
  simp only [isFlagTensor_iff, mulVec_smul, smul_smul]
  refine ⟨fun ⟨z, γ, unit, e⟩ => ⟨z / c, γ, unit, ?_⟩, fun ⟨z, γ, unit, e⟩ => ⟨z * c, γ, unit, e⟩⟩
  rwa [div_mul_cancel₀ _ c_ne]

/-- `C_(2^j)(x) = x^(2^j)` where `2 = 0`. -/
private theorem eval_chebyshevC_two_pow {A : Type} [CommRing A] (two : (2 : A) = 0) (x : A) (j : ℕ) :
    (Chebyshev.C A (2 ^ j : ℕ)).eval x = x ^ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have double := congrArg (eval x) (Chebyshev.C_mul_C A (2 ^ j : ℕ) (2 ^ j : ℕ))
    rw [sub_self, Chebyshev.C_zero, eval_mul, eval_add, eval_ofNat, two, add_zero, ih, ← Nat.cast_add] at double
    rw [pow_succ, mul_two, ← double, pow_add]

/-- PAPER. P01 Overview, «Informal outline of the methods» (integral forms): `𝔭` is the prime ideal of `𝒪_N` above
`2`. -/
theorem isPrime_two_mem_iff {k : ℕ} {P : Ideal (ON k)} : P.IsPrime ∧ 2 ∈ P ↔ P = prime2 k := by
  constructor
  · rintro ⟨prime, two_mem⟩
    have root : aeval (thetaO k 1) (cN ℤ k) = 0 := RingOfIntegers.ext <|
      (aeval_algebraMap_apply (EN k) (thetaO k 1) _).symm.trans ((cheb_eq_aeval k _).symm.trans (cheb_pow k))
    have two : (2 : ON k ⧸ P) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 two_mem
    have power : Ideal.Quotient.mk P (thetaO k 1) ^ 2 ^ k = 0 := by
      rw [← eval_chebyshevC_two_pow two, ← Chebyshev.aeval_C (R := ℤ)]
      exact (aeval_algHom_apply (Ideal.Quotient.mk P).toIntAlgHom _ _).trans (by rw [← cN, root, map_zero])
    have theta_mem : thetaO k 1 ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 (pow_eq_zero_iff (by positivity) |>.1 power)
    have le : prime2 k ≤ P := (Ideal.span_singleton_le_iff_mem _).2 (sub_mem two_mem theta_mem)
    exact (Ideal.IsMaximal.eq_of_le inferInstance prime.ne_top le).symm
  · rintro rfl
    exact ⟨inferInstance, by simpa [absNorm_prime2] using (prime2 k).absNorm_mem⟩

end QL
