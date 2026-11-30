/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Compare
public import QL.Tree.Bits

/-! # Objects as strings: numbers in unary, the code of an object, its length; an object is read from its code -/

public section

namespace QL

open QL.BinaryTree

@[poly] theorem Poly.unary {Γ : Ctx} {n : Γ.ι → ℕ} (h : PolyU Γ n) : Poly Γ fun i => unary (n i) :=
  h.of_enc fun _ => (enc_unary _).symm

@[poly_fwd] theorem PolyU.of_unary {Γ : Ctx} {n : Γ.ι → ℕ} (h : Poly Γ fun i => unary (n i)) : PolyU Γ n :=
  h.of_enc fun _ => enc_unary _

@[poly] protected theorem Poly.prefixCode {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} (h : Poly Γ x) :
    Poly Γ fun i => (enc (x i)).prefixCode := h.enc.val_prefixCode

@[poly] theorem Poly.bitsOf {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} (h : Poly Γ x) :
    Poly Γ fun i => bitsOf (x i) := h.prefixCode.congr fun _ => (bitsOf_eq _).symm

protected theorem PBd.bitSize {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}
    (h : PBd Γ fun i => leafCount (x i)) :
    PBd Γ fun i => bitSize (x i) := ((PBd.const 2).mul h).of_le fun _ => length_bitsOf_le _

namespace Poly

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {a : ∀ i, ι i}

@[poly] theorem val_parse {l : Γ.ι → List Bool} (h : Poly Γ l) : Poly Γ fun i => parse (l i) := by
  refine val_hd (foldr_add (f := fun _ => push) h (const _) ?_ (.const 2) fun _ x y _ => size_push y x)
  poly [push]

/-- An object is read from a string that begins with its code. -/
theorem of_prefix {l : Γ.ι → List Bool} (h : Poly Γ l) (e : ∀ i, (enc (a i)).prefixCode <+: l i) : Poly Γ a := by
  refine resize (h.val_parse.of_enc fun i => parse_eq_of_prefix (e i)) (h.leafCount.of_le fun i => ?_)
  have := (enc (a i)).length_prefixCode
  have := (e i).length_le
  have := length_lt_leafCount (l i)
  change (enc (a i)).size ≤ _
  omega

end Poly

end QL
