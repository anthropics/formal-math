/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.ZMod

/-! # Polynomial time: every tree is read as an element -/

public section

namespace QL

open QL.BinaryTree

/-- Trees are read as elements of `α i` in polynomial time. -/
abbrev PolyDec (Γ : Ctx) (α : Γ.ι → Type) [∀ i, Enc (α i)] [∀ i, Dec (α i)] : Prop :=
  Poly (Γ.all fun _ => BinaryTree) fun p => (dec p.2.1 : α p.1)

@[poly] theorem Poly.val_items {Γ : Ctx} {v : Γ.ι → BinaryTree} (h : Poly Γ v) : Poly Γ fun i => (v i).items :=
  h.of_enc fun _ => (enc_items _).symm

theorem Common.length_items_enc {n : ℕ} {α : Type} [Enc α] (f : Fin n → α) : (enc f).items.length = n :=
  (congrArg List.length (BinaryTree.items_enc (Enumeration.list.map fun i => (⟨i, f i⟩ : Σ _ : Fin n, α)))).trans
    (by simp [Enumeration.list])

namespace PolyDec

variable {Γ : Ctx} {α β ι κ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Dec (α i)] [∀ i, Dec (β i)]

theorem app (h : PolyDec Γ α) {v : Γ.ι → BinaryTree} (hv : Poly Γ v) : Poly Γ fun i => (dec (v i) : α i) :=
  h.cut hv fun _ => trivial

/-- The same further in. -/
theorem feed (h : PolyDec Γ α) {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {v : Δ.ι → BinaryTree} (hv : Poly Δ v) :
    Poly Δ fun j => (dec (v j) : α (φ j)) := Poly.feed (f := fun _ => dec) h hφ hv fun _ => trivial

local_rules [weaken] PolyDec

theorem val : PolyDec Γ fun _ => BinaryTree := .var
theorem unit : PolyDec Γ fun _ => Unit := Poly.unit
theorem bool : PolyDec Γ fun _ => Bool := Poly.var.val_eq_nil.not.decide
theorem prod (h : PolyDec Γ α) (h' : PolyDec Γ β) : PolyDec Γ fun i => α i × β i :=
  (h.feed Ctx.Le.refl.ext Poly.var.val_hd).mk (h'.feed Ctx.Le.refl.ext Poly.var.val_tl)
theorem sum (h : PolyDec Γ α) (h' : PolyDec Γ β) : PolyDec Γ fun i => α i ⊕ β i :=
  Poly.var.val_hd.val_eq_nil.ite' (h.feed Ctx.Le.refl.ext Poly.var.val_tl).inl
    (h'.feed Ctx.Le.refl.ext Poly.var.val_tl).inr
theorem option (h : PolyDec Γ α) : PolyDec Γ fun i => Option (α i) :=
  Poly.var.val_hd.val_eq_nil.ite' .none (h.feed Ctx.Le.refl.ext Poly.var.val_tl).some
theorem list (h : PolyDec Γ α) : PolyDec Γ fun i => List (α i) :=
  Poly.var.val_items.list_map (h.feed Ctx.Le.refl.ext.ext .var)
theorem nat : PolyDec Γ fun _ => ℕ := (list bool).nat_ofBits
theorem int : PolyDec Γ fun _ => ℤ :=
  have h := (nat.feed Ctx.Le.refl.ext Poly.var.val_tl).int_natCast
  (bool.feed Ctx.Le.refl.ext Poly.var.val_hd).cond_bool h.int_neg.weakenSub h.weakenSub
theorem rat : PolyDec Γ fun _ => ℚ :=
  (int.feed Ctx.Le.refl.ext Poly.var.val_hd).rat_mkRat (nat.feed Ctx.Le.refl.ext Poly.var.val_tl)
theorem zmod {q : Γ.ι → ℕ} (hq : Poly Γ q) : PolyDec Γ fun i => ZMod (q i) :=
  hq.weaken.zmod_intCast (int.feed Ctx.Le.refl.ext Poly.var.val_tl)

variable [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] [∀ i, DecidableEq (κ i)]

omit [∀ i, Enc.Injective (ι i)] in
theorem pi (hι : PolyEnum Γ ι) (h : PolyDec Γ α) : PolyDec Γ fun i => ι i → α i :=
  Poly.pairs.1 <| (hι.weaken.list_zipWith (f := fun _ j v => (j, dec v.tl))
    (Poly.list_pad hι.enumCard.weaken (Poly.val_items (Poly.var (α := fun _ => BinaryTree))) (.const nil))
    (Poly.var.fst.mk (h.feed Ctx.Le.refl.ext.ext Poly.var.snd.val_tl))).congr fun p =>
      List.ext_getElem (by simp [Enumeration.card]) fun k _ _ => by simp [dec, Enumeration.nodup.idxOf_getElem]
omit [∀ i, Enc.Injective (ι i)] [∀ i, Enc.Injective (κ i)] in
theorem matrix (hι : PolyEnum Γ ι) (hκ : PolyEnum Γ κ) (h : PolyDec Γ α) :
    PolyDec Γ fun i => Matrix (ι i) (κ i) (α i) := pi hι (pi hκ h)
theorem dpi {γ : ∀ i, ι i → Type} [∀ i j, Enc (γ i j)] [∀ i j, Dec (γ i j)] (hι : PolyEnum Γ ι)
    (h : PolyDec (Γ.all ι) fun p => γ p.1 p.2.1) : PolyDec Γ fun i => ∀ j, γ i j :=
  have index : ((Γ.all fun _ => BinaryTree).all fun p => ι p.1).Le (Γ.all ι) fun p => ⟨p.1.1, p.2⟩ := by poly
  .lam hι.weaken (h.feed index ((Poly.weaken (pi hι val)).app .var))

end PolyDec

end QL
