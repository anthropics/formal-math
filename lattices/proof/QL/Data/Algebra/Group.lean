/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.Basic
import QL.Data.Matrix.Det
public import Mathlib.Algebra.Group.Action.Sum

/-! # Families of groups and of actions with polynomial-time operations; permutations -/

public section

namespace QL

variable {ι : Type}

/-- One program for each group operation, for all groups of the family. -/
class PGroup (G : ι → Type) [∀ i, Group (G i)] [∀ i, Enc (G i)] : Prop where
  mul : Poly (.fam fun i => G i × G i) fun p => p.2.1 * p.2.2
  inv : Poly (.fam G) fun p => p.2⁻¹

/-- One program for the action, for all members of the family. -/
class PSMul (G X : ι → Type) [∀ i, SMul (G i) (X i)] [∀ i, Enc (G i)] [∀ i, Enc (X i)] : Prop where
  smul : Poly (.fam fun i => G i × X i) fun p => p.2.1 • p.2.2

instance (priority := low) PSMul.comap {κ : Type} (π : κ → ι) {G X : ι → Type} [∀ i, SMul (G i) (X i)] [∀ i, Enc (G i)]
    [∀ i, Enc (X i)] [h : PSMul G X] : PSMul (fun k => G (π k)) fun k => X (π k) where
  smul := (h.smul.comapFam π :)

namespace Poly

variable {Γ : Ctx} {G X : Γ.ι → Type} [∀ i, Enc (G i)] [∀ i, Enc (X i)] {a b : ∀ i, G i} {x : ∀ i, X i}

@[poly] theorem group_smul [∀ i, SMul (G i) (X i)] [PSMul G X] (ha : Poly Γ a) (hx : Poly Γ x) :
    Poly Γ fun i => a i • x i :=
  PSMul.smul.callFam (f := fun i (p : G i × X i) => p.1 • p.2) (π := id) (ha.mk hx)

private theorem sum_smul {Y : Γ.ι → Type} [∀ i, Enc (Y i)] [∀ i, SMul (G i) (X i)] [∀ i, SMul (G i) (Y i)] [PSMul G X]
    [PSMul G Y] {z : ∀ i, X i ⊕ Y i} (ha : Poly Γ a) (hz : Poly Γ z) : Poly Γ fun i => a i • z i :=
  sum_map (f := fun i x => a i • x) (g := fun i y => a i • y) hz (by poly) (by poly)

variable [∀ i, Group (G i)] [PGroup G]

@[poly] theorem group_mul (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i * b i :=
  PGroup.mul.callFam (f := fun i (p : G i × G i) => p.1 * p.2) (π := id) (ha.mk hb)

@[poly] theorem group_inv (ha : Poly Γ a) : Poly Γ fun i => (a i)⁻¹ :=
  PGroup.inv.callFam (f := fun _ g => g⁻¹) (π := id) ha

end Poly

/-! ## A group acts on itself, on pairs, sums and lists -/

section
variable {G X Y : ι → Type} [∀ i, Enc (G i)] [∀ i, Enc (X i)] [∀ i, Enc (Y i)]

variable [∀ i, SMul (G i) (X i)] [∀ i, SMul (G i) (Y i)] [PSMul G X] [PSMul G Y]

instance : PSMul G fun i => X i × Y i :=
  ⟨(Poly.famVar.fst.group_smul Poly.famVar.snd.fst).mk (Poly.famVar.fst.group_smul Poly.famVar.snd.snd)⟩

instance : PSMul G fun i => X i ⊕ Y i := ⟨Poly.famVar.fst.sum_smul Poly.famVar.snd⟩

end

/-! ## Permutations -/

section
variable {J : ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]

instance : PGroup fun i => Equiv.Perm (J i) where
  mul := Poly.famVar.snd.equiv_trans' Poly.famVar.fst
  inv := .equiv_symm' Poly.famVar.enum_of_equiv Poly.famVar

/-- `PSMul.comap` in the form that is found for groups of permutations. -/
instance (priority := low) PSMul.comapPerm {κ : Type} (π : κ → ι) {X : ι → Type} [∀ i, Enc (X i)]
    [∀ i, MulAction (Equiv.Perm (J i)) (X i)] [PSMul (fun i => Equiv.Perm (J i)) X] :
    PSMul (fun k => Equiv.Perm (J (π k))) fun k => X (π k) := .comap π (G := fun i => Equiv.Perm (J i)) (X := X)

instance : PSMul (fun i => Equiv.Perm (J i)) J := ⟨Poly.famVar.fst.equiv_apply Poly.famVar.snd⟩

end

end QL
