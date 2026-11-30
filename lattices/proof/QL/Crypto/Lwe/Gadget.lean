/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Crypto.Lwe.Norm
public import QL.Data.Ring.ZMod
import QL.Num.Bits.Basic
import QL.Data.Index.Strings
import QL.Data.Sizes.Rules
import QL.Comb.Digits
public import QLStatement.Base.Math.Modulo

/-! # Vectors of residues as bit strings -/

public section

namespace QL.Lwe

open Matrix

variable {ι κ : Type}

/-- If the kernel of `A` modulo two is trivial, a power of two that divides `A x` divides `x`. -/
theorem two_pow_dvd_of_mulVec [Fintype κ] {A : Matrix ι κ ℤ} (h : ∀ v : κ → ZMod 2, matrixMod 2 A *ᵥ v = 0 → v = 0)
    (e : ℕ) {x : κ → ℤ} (hx : ∀ i, 2 ^ e ∣ (A *ᵥ x) i) (j) : 2 ^ e ∣ x j := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    have rows (i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ((dvd_pow_self 2 e.succ_ne_zero).trans (hx i))
    have even := h (residueOf 2 x) (funext fun i => by simpa [mulVec, dotProduct] using rows i)
    choose y hy using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd (x j) 2).1 (congrFun even j)
    obtain rfl : x = (2 : ℤ) • y := funext hy
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, pow_succ', mul_dvd_mul_iff_left (two_ne_zero' ℤ)] at hx ⊢
    exact ih hx

end QL.Lwe

/-! ## Vectors of residues as bit strings and as fractions -/

namespace QL

section
variable {n w N : ℕ}

theorem vecOfBits_vecBits [NeZero N] (h : N ≤ 2 ^ w) (y : Fin n → ZMod N) : vecOfBits n w N (vecBits w y) = y := by
  funext i
  simp only [vecOfBits, vecBits, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv, Nat.ofBits_testBit,
    Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le h), ZMod.natCast_zmod_val]

theorem vecBits_injective [NeZero N] (h : N ≤ 2 ^ w) : (vecBits w : (Fin n → ZMod N) → _).Injective :=
  Function.LeftInverse.injective (vecOfBits_vecBits h)

/-- `fracVec` is additive modulo one. -/
theorem exists_fracVec_add [NeZero N] {ι : Type} (y y' : ι → ZMod N) :
    ∃ k : ι → ℤ, fracVec y + fracVec y' = fracVec (y + y') + fun i => (k i : ℚ) := by
  refine ⟨fun i => (((y i).val + (y' i).val) / N : ℕ), funext fun i => ?_⟩
  simp only [fracVec, Pi.add_apply, ZMod.val_add, Int.cast_natCast]
  field_simp
  exact_mod_cast (Nat.mod_add_div ..).symm

end

variable {Γ : Ctx} {n w q : Γ.ι → ℕ} {y : ∀ i, Fin (n i) → ZMod (q i)}

@[poly] theorem poly_vecBits (hn : PolyU Γ n) (hw : PolyU Γ w) (hy : Poly Γ y) :
    Poly Γ fun i => vecBits (w i) (y i) := by poly [vecBits]

@[poly] theorem poly_vecOfBits {x : ∀ i, Fin (n i * w i) → Bool} (hn : PolyU Γ n) (hw : PolyU Γ w) (hq : Poly Γ q)
    (hx : Poly Γ x) : Poly Γ fun i => vecOfBits (n i) (w i) (q i) (x i) := by
  poly [vecOfBits]

@[poly] theorem poly_fracVec (hy : Poly Γ y) : Poly Γ fun i => fracVec (y i) :=
  hy.fun_map (φ := fun i (z : ZMod (q i)) => (z.val / q i : ℚ))
    (Poly.var.zmod_val.rat_natCast.rat_div Poly.var.zmod_modulus.rat_natCast)

end QL
