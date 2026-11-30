/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Index.Choices
public import QL.LinAlg.Canonical.Relations

/-! # What the encoding of a subgroup shows: the zero vector and the canonical basis -/

public section

namespace QL

open Module Submodule

namespace Poly

variable {Γ : Ctx} {M : Γ.ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, ZGen (M i)] [∀ i, Enc (M i)]
  {X : ∀ i, Submodule ℤ (M i)}

@[poly_fwd] theorem zsub_zero (hX : Poly Γ X) : Poly Γ fun i => (0 : M i) :=
  fst (p := fun i => ((0 : M i), List.ofFn (zgen (X i)))) hX

theorem zgen_list (hX : Poly Γ X) : Poly Γ fun i => List.ofFn (zgen (X i)) :=
  snd (p := fun i => ((0 : M i), List.ofFn (zgen (X i)))) hX

@[poly] theorem un_zrank (hX : Poly Γ X) : PolyU Γ fun i => finrank ℤ (X i) :=
  (un_length hX.zgen_list).congr fun _ => congrArg UnaryNumber.mk List.length_ofFn

@[poly] theorem rankBasis {n : Γ.ι → ℕ} (hX : Poly Γ X) (hn : PolyEnum Γ fun i => Fin (n i)) :
    Poly Γ fun i => rankBasis (n i) (X i) :=
  .lam hn (hX.zgen_list.weaken.list_getD var.fin_val hX.zsub_zero.weaken)

end Poly

end QL
