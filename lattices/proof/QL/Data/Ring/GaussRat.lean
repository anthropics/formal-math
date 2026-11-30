/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.Basic
public import QL.Num.Rat.Complex
public import QLStatement.Base.Tasks.Zeros

/-! # Polynomial time: complex numbers with rational real and imaginary parts -/

public section

namespace QL

instance : Enc.Injective QI :=
  ⟨fun _ _ h => QuadraticAlgebra.equivProd _ _ |>.injective (Enc.Injective.inj (α := ℚ × ℚ) h)⟩

private theorem leafCount_qi (w : QI) : leafCount w = leafCount w.re + leafCount w.im := rfl

private theorem norm_toC_le (w : QI) : ‖w.toC‖ ≤ 2 ^ leafCount w := by
  have part_le (q : ℚ) (h : leafCount q + 1 ≤ leafCount w) : 2 * |(q : ℝ)| ≤ 2 ^ leafCount w :=
    calc 2 * |(q : ℝ)| ≤ 2 * 2 ^ leafCount q := by gcongr; exact_mod_cast (rat_abs_lt_two_pow_leafCount q).le
      _ = 2 ^ (leafCount q + 1) := pow_succ' .. |>.symm
      _ ≤ 2 ^ leafCount w := pow_le_pow_right₀ one_le_two h
  have re_le := part_le w.re (Nat.lt_add_of_pos_right (BinaryTree.size_pos _))
  have im_le := part_le w.im (Nat.lt_add_of_pos_left (BinaryTree.size_pos _))
  calc ‖w.toC‖ ≤ |(w.re : ℝ)| + |(w.im : ℝ)| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 ^ leafCount w := by linarith

/-- The Gaussian integers, with the absolute value of complex numbers. -/
noncomputable instance : Height QI := .ofHom QI.toC
  (int := {
    carrier := {w | w.re ∈ (⊥ : Subring ℚ) ∧ w.im ∈ (⊥ : Subring ℚ)}
    mul_mem' h h' := ⟨add_mem (mul_mem h.1 h'.1) (mul_mem (mul_mem (neg_mem (one_mem _)) h.2) h'.2),
      add_mem (add_mem (mul_mem h.1 h'.2) (mul_mem h.2 h'.1)) (mul_mem (mul_mem (zero_mem _) h.2) h'.2)⟩
    one_mem' := ⟨one_mem _, zero_mem _⟩
    add_mem' h h' := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
    zero_mem' := ⟨zero_mem _, zero_mem _⟩
    neg_mem' h := ⟨neg_mem h.1, neg_mem h.2⟩ })
  (exists_den := fun w => by
    refine ⟨w.re.den * w.im.den, by positivity, ?_, ⟨w.im.den * w.re.num, ?_⟩, ⟨w.re.den * w.im.num, ?_⟩⟩
    · exact (Nat.mul_le_mul (den_lt_two_pow_leafCount _).le (den_lt_two_pow_leafCount _).le).trans_eq (pow_add ..).symm
    all_goals
      simp [← Rat.mul_den_eq_num]
      ring)
  (nrm_le := fun w => by exact norm_toC_le w)
  (bits_le := fun w d M hd ⟨⟨y, hy⟩, z, hz⟩ (h : ‖w.toC‖ ≤ M) => by
    have part_le {q : ℚ} {z : ℤ} (e : d * q = z) (h : |(q : ℝ)| ≤ M) : leafCount q ≤ 4 * d.size + 2 * M.size + 8 :=
      leafCount_rat_le_of_le ((Rat.den_le_of_mul_eq hd e).trans d.lt_size_self.le)
        (le_trans (mod_cast h) (Nat.cast_le_two_pow_size M))
    have re_le := part_le (q := w.re) (by simpa using hy.symm) ((Complex.abs_re_le_norm w.toC).trans h)
    have im_le := part_le (q := w.im) (by simpa using hz.symm) ((Complex.abs_im_le_norm w.toC).trans h)
    have := Nat.size_pos.2 hd
    rw [leafCount_qi w]
    omega)

namespace Poly

variable {Γ : Ctx} {w : Γ.ι → QI} {x y : Γ.ι → ℚ}

@[poly] theorem qi_re (h : Poly Γ w) : Poly Γ fun i => (w i).re := fst (p := fun i => ((w i).re, (w i).im)) h

@[poly] theorem qi_im (h : Poly Γ w) : Poly Γ fun i => (w i).im := snd (p := fun i => ((w i).re, (w i).im)) h

@[poly] theorem qi_mk (hx : Poly Γ x) (hy : Poly Γ y) : Poly Γ fun i => (⟨x i, y i⟩ : QI) := hx.mk hy

private theorem qi_of (hx : Poly Γ fun i => (w i).re) (hy : Poly Γ fun i => (w i).im) : Poly Γ w := hx.mk hy

@[poly] theorem qi_sq (h : Poly Γ w) : Poly Γ fun i => (w i).sq := by
  poly [QI.sq]

@[poly] theorem qi_star (h : Poly Γ w) : Poly Γ fun i => star (w i) :=
  (h.qi_re.qi_mk h.qi_im.rat_neg).congr fun _ => by ext <;> simp

@[poly] theorem qi_inv (h : Poly Γ w) : Poly Γ fun i => (w i)⁻¹ := by
  have norm := h.qi_sq
  refine ((h.qi_re.rat_div norm).qi_mk (h.qi_im.rat_neg.rat_div norm)).congr fun _ => ?_
  ext <;> simp [QuadraticAlgebra.inv_def, QuadraticAlgebra.norm_def, QI.sq, div_eq_inv_mul, pow_two]

@[poly] theorem qi_ratCast (h : Poly Γ x) : Poly Γ fun i => (x i : QI) := h.qi_mk (const 0)

end Poly

open QuadraticAlgebra in
instance {ι : Type} : PRing fun _ : ι => QI where
  height _ := ⟨inferInstance⟩
  inj _ := inferInstance
  add := by
    have input := Poly.ringVar (R := fun _ : ι => QI) (β := fun _ : ι => QI × QI)
    refine .qi_of ?_ ?_ <;> simp only [re_add, im_add] <;> poly
  mul := by
    have input := Poly.ringVar (R := fun _ : ι => QI) (β := fun _ : ι => QI × QI)
    refine .qi_of ?_ ?_ <;> simp only [re_mul, im_mul, neg_mul, one_mul, zero_mul, add_zero] <;> poly
  neg := by
    have input := Poly.ringVar (R := fun _ : ι => QI) (β := fun _ : ι => QI)
    refine .qi_of ?_ ?_ <;> simp only [re_neg, im_neg] <;> poly
  one := .const _

end QL
