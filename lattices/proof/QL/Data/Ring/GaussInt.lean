/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.Basic
import QL.Poly.Tactic.Enc.Derive

/-! # Polynomial time: Gaussian integers -/

public section

namespace QL

attribute [fields] encGaussianInt

instance : Enc.Injective GaussianInt := ⟨fun _ _ h => Zsqrtd.ext_iff.2 (Prod.mk.inj (Enc.Injective.inj (α := ℤ × ℤ) h))⟩

private theorem leafCount_eq (z : GaussianInt) : leafCount z = leafCount z.re + leafCount z.im := rfl

/-- All Gaussian integers, with the absolute value of complex numbers. -/
noncomputable instance : Height GaussianInt :=
  .ofHom GaussianInt.toComplex ⊤ (exists_den := fun _ => ⟨1, one_pos, Nat.one_le_two_pow, trivial⟩)
  (nrm_le := fun z => by
    have part (x : ℤ) (h : leafCount x + 1 ≤ leafCount z) : 2 * |(x : ℝ)| ≤ 2 ^ leafCount z := by
      have le : 2 * |x| ≤ 2 ^ leafCount z := by
        grw [(abs_lt_two_pow_leafCount x).le, ← pow_succ']
        exact pow_le_pow_right₀ one_le_two h
      exact_mod_cast le
    have re := part z.re (Nat.add_le_add_left (BinaryTree.size_pos _) _)
    have im := part z.im ((Nat.add_le_add_left (BinaryTree.size_pos _) _).trans_eq (Nat.add_comm ..))
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    linarith)
  (bits_le := fun z d M _ _ (h : ‖(z : ℂ)‖ ≤ M) => by
    have part {x : ℤ} (hx : |(x : ℝ)| ≤ M) : leafCount x ≤ 2 * M.size + 5 :=
      leafCount_int_le_of_le (le_trans (mod_cast hx) (mod_cast M.lt_size_self.le))
    have re := part (GaussianInt.intCast_re z ▸ (Complex.abs_re_le_norm _).trans h)
    have im := part (GaussianInt.intCast_im z ▸ (Complex.abs_im_le_norm _).trans h)
    rw [leafCount_eq z]
    omega)

instance {ι : Type} : PRing fun _ : ι => GaussianInt where
  height _ := ⟨inferInstance⟩
  inj _ := inferInstance
  add := by
    have input := Poly.ringVar (R := fun _ : ι => GaussianInt) (β := fun _ : ι => GaussianInt × GaussianInt)
    refine GaussianInt.poly_of ?_ ?_ <;> simp only [Zsqrtd.re_add, Zsqrtd.im_add] <;> poly
  mul := by
    have input := Poly.ringVar (R := fun _ : ι => GaussianInt) (β := fun _ : ι => GaussianInt × GaussianInt)
    refine GaussianInt.poly_of ?_ ?_ <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> poly
  neg := by
    have input := Poly.ringVar (R := fun _ : ι => GaussianInt) (β := fun _ : ι => GaussianInt)
    refine GaussianInt.poly_of ?_ ?_ <;> simp only [Zsqrtd.re_neg, Zsqrtd.im_neg] <;> poly
  one := .const _

end QL
