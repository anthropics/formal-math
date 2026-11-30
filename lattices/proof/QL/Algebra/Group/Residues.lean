/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Tactic.LinearCombination

/-! # Representatives of the classes of an abelian group `A` modulo `nA` -/

public section

namespace QL

open Function

variable {A C : Type*} [AddCommGroup A] {r : C → A}

/-- `r` picks one member of each class modulo `nA`. -/
@[expose] def RepsMod (n : ℕ) (r : C → A) : Prop := Bijective fun p : C × A => r p.1 + n • p.2

section
variable [IsAddTorsionFree A] {n : ℕ} [NeZero n]

/-- A section of a map whose fibers are the classes. -/
theorem RepsMod.of_section {cls : A → C} (cls_eq_iff : ∀ {x y}, cls x = cls y ↔ ∃ u, x = y + n • u)
    (cls_rep : ∀ c, cls (r c) = c) : RepsMod n r := by
  have cls_add (c u) : cls (r c + n • u) = c := (cls_eq_iff.2 ⟨u, rfl⟩).trans (cls_rep c)
  refine ⟨fun ⟨c, u⟩ ⟨c', u'⟩ e => ?_, fun x => ?_⟩
  · obtain rfl : c = c' := by simpa only [cls_add] using congrArg cls e
    exact Prod.ext rfl (nsmul_right_injective (NeZero.ne n) (add_left_cancel e))
  · obtain ⟨u, e⟩ := cls_eq_iff.1 (cls_rep (cls x)).symm
    exact ⟨(cls x, u), e.symm⟩

theorem repsMod_out : RepsMod n fun c : ModN A n => c.out :=
  .of_section (cls := Submodule.Quotient.mk)
    ((Submodule.Quotient.eq _).trans (by simp [eq_sub_iff_add_eq', eq_comm])) Quotient.out_eq

/-- Division with remainder for integer vectors. -/
theorem repsMod_val {ι : Type*} : RepsMod n fun (a : ι → ZMod n) i => ((a i).val : ℤ) :=
  .of_section (cls := fun x i => (x i : ZMod n)) (fun {x y} => by
    rw [eq_comm]
    simp [funext_iff, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_def, Classical.skolem, sub_eq_iff_eq_add'])
    fun a => by simp

/-- An integer vector is given by its class modulo `n` and a vector of quotients. -/
noncomputable abbrev divMod (ι : Type*) (n : ℕ) [NeZero n] : (ι → ZMod n) × (ι → ℤ) ≃ (ι → ℤ) :=
  .ofBijective _ repsMod_val

theorem cast_divMod {ι : Type*} (a : ι → ZMod n) (z : ι → ℤ) : (fun i => (divMod ι n (a, z) i : ZMod n)) = a := by
  ext
  simp [Equiv.ofBijective_apply, divMod]

end

/-- Each pair `(x, y)` has one class `c` and one pair `(s, t)` with `x + y = r c + 2s`, `x - y = r c + 2t`. -/
theorem RepsMod.sum_diff (h : RepsMod 2 r) :
    Bijective fun p : C × A × A => (p.2.1 + p.2.2 + r p.1, p.2.1 - p.2.2) := by
  refine ⟨fun ⟨c, s, t⟩ ⟨c', s', t'⟩ e => ?_, fun ⟨x, y⟩ => ?_⟩
  · obtain ⟨sum_eq : s + t + r c = s' + t' + r c', diff_eq : s - t = s' - t'⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.1 (a₁ := (c, t)) (a₂ := (c', t'))
      (by linear_combination (norm := module) sum_eq - diff_eq))
    rw [sub_left_injective diff_eq]
  · obtain ⟨⟨c, t⟩, e : r c + 2 • t = x - y⟩ := h.2 (x - y)
    exact ⟨(c, y + t, t), Prod.ext (by linear_combination (norm := module) e) (add_sub_cancel_right y t)⟩

end QL
