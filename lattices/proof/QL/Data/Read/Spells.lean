/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Read.Decode
public import QL.Tree.Spells

/-! # Polynomial time: the test that a tree encodes an object

The tree `w` is read as an object (`dec`), and the encoding of that object is compared with `w`. -/

public section

namespace QL

open QL.BinaryTree

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {w : Γ.ι → BinaryTree} {P : ∀ i, α i → Prop}

/-- A further test on the object that `w` spells. -/
theorem Poly.spells_exists [∀ i, Enc.Injective (α i)] {Q : ∀ i a, P i a → Prop} (hw : Poly Γ w)
    (hP : Poly Γ fun i => Spells (w i) (P i)) (hQ : Poly (Γ.ext α P) fun p => Q p.1 p.2.1 p.2.2) :
    Poly Γ fun i => Spells (w i) fun a => ∃ h, Q i a h := by
  have test : Poly (Γ.ext α P) fun p => ∃ h, Q p.1 p.2.1 h := hQ.congr_iff fun _ => ⟨fun h => ⟨_, h⟩, fun h => h.2⟩
  have spelled : Poly (Γ.sub fun i => Spells (w i) (P i)) fun p => Spells (w p.1) fun a => ∃ h, Q p.1 a h := by
    refine branch (f := fun i a => ∃ h, Q i a h) (b := fun i => Spells (w i) fun a => ∃ h, Q i a h) hw test
      fun i ⟨a, e, h⟩ => ⟨a, h, e, ?_⟩
    simp [Spells, ← e, enc_inj]
  exact (hP.and spelled).congr_iff fun _ => and_iff_right_of_imp fun ⟨a, e, h, _⟩ => ⟨a, e, h⟩

theorem Poly.spells_and [∀ i, Enc.Injective (α i)] {Q : ∀ i, α i → Prop} (hw : Poly Γ w)
    (hP : Poly Γ fun i => Spells (w i) (P i)) (hQ : Poly (Γ.ext α P) fun p => Q p.1 p.2.1) :
    Poly Γ fun i => Spells (w i) fun a => P i a ∧ Q i a :=
  (hw.spells_exists (Q := fun i a _ => Q i a) hP hQ).congr fun _ => by simp

/-- The string is read only after a test `R` that every good string passes. -/
theorem Poly.spells_of_test [∀ i, Dec (α i)] {R : Γ.ι → Prop} (hw : Poly Γ w) (hR : Poly Γ R)
    (h : ∀ i, Spells (w i) (P i) → R i) (hd : Poly (Γ.sub R) fun p => (dec (w p.1) : α p.1))
    (hP : Poly (Γ.all α) fun p => P p.1 p.2.1) : Poly Γ fun i => Spells (w i) (P i) := by
  have read : Poly (Γ.sub R) fun p => QL.enc (dec (w p.1) : α p.1) = w p.1 ∧ P p.1 (dec (w p.1)) :=
    (hd.enc_eq hw.weakenSub).and
      (hP.feed (f := P) Ctx.Le.refl.sub.sub (hw.weakenSub.weakenSub.of_enc fun p => p.2.symm) fun _ => trivial)
  refine (hR.and (R' := fun i => QL.enc (dec (w i) : α i) = w i ∧ P i (dec (w i))) read).congr_iff fun i => ?_
  rw [← spells_iff_dec, and_iff_right_of_imp (h i)]

theorem PolyDec.spells [∀ i, Dec (α i)] (h : PolyDec Γ α) (hw : Poly Γ w)
    (hP : Poly (Γ.all α) fun p => P p.1 p.2.1) : Poly Γ fun i => Spells (w i) (P i) :=
  hw.spells_of_test .true (fun _ _ => trivial) (h.app hw).weakenSub hP

end QL
