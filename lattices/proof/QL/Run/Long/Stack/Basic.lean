/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Tactic
public import QL.Data.Sizes.Fit
public import QL.Text.Alg.Compare.Refines

/-! # Long data on the stacks of the tree machine -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree

/-- Nothing is given; bounds are polynomial in `sz`. -/
@[expose, reducible] def Tape.bare {ι : Type} (sz : ι → ℕ) : Ctx := ⟨ι, fun _ => nil, sz⟩

/-- The objects `x i` are given; bounds are polynomial in `sz`. -/
abbrev Tape.shown {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (x : ∀ i, α i) (sz : ι → ℕ) : Ctx :=
  ⟨ι, fun i => enc (x i), sz⟩

/-- The bits `l` as they lie on a stack when they have been pushed one after the other. -/
@[expose] def Tape.laid (l : List Bool) : List Sym := l.reverse.map some

/-- A tree on a stack: the mark, and its word above it. -/
@[expose] def Tape.seg (v : BinaryTree) : List Sym := laid v.prefixCode ++ [none]

open Tape

@[instance_reducible] instance {Q : Type} {A : Q → Type} : InterfaceCode (bigSig Q A) :=
  ⟨fun _ => nil, fun _ => ⟨fun _ => nil⟩⟩

@[instance_reducible] instance {Q : Type} {A : Q → Type} [Enc Q] [∀ q, Enc (A q)] : SigBig (bigSig Q A) :=
  ⟨fun q : Q => seg (enc q), fun (q : Q) (a : A q) => seg (enc a)⟩

end QL
