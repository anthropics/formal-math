/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings

/-! The interfaces through which a party puts queries. -/

@[expose] public section

namespace QL

/-- An interface: the queries, and for each query the type of its answers. -/
structure Interface : Type 1 where
  Query : Type
  Answer : Query → Type

/-- The query `x : X` has an answer in `Y x`. -/
@[reducible] def Interface.fn (X : Type) (Y : X → Type) : Interface := ⟨X, Y⟩

/-- The queries of both interfaces. -/
@[instance_reducible] def Interface.add (S S' : Interface) : Interface :=
  ⟨S.Query ⊕ S'.Query, Sum.rec S.Answer S'.Answer⟩

@[inherit_doc] infixl:65 " ⊞ " => Interface.add

/-- The calls made so far with their answers, the latest first. -/
abbrev History (S : Interface) : Type := List (Σ q, S.Answer q)

/-- How queries and answers are written. -/
class InterfaceCode (S : Interface) where
  q : S.Query → BinaryTree
  a : ∀ q, Enc (S.Answer q)

attribute [instance_reducible, instance low] InterfaceCode.a

/-- Queries are written as the interface says. -/
@[instance_reducible] instance (priority := low) InterfaceCode.encQ {S : Interface} [InterfaceCode S] :
    Enc S.Query := ⟨InterfaceCode.q⟩

/-- A bit says to which of the two interfaces a query belongs. -/
@[instance_reducible] instance {S S' : Interface} [InterfaceCode S] [InterfaceCode S'] : InterfaceCode (S ⊞ S') where
  q := Sum.elim (fun q => .nil ⫶ InterfaceCode.q q) fun q => (.nil ⫶ .nil) ⫶ InterfaceCode.q q
  a := fun | .inl q => InterfaceCode.a q | .inr q => InterfaceCode.a q

/-- Queries and answers are written as the objects that they are. -/
@[instance_reducible] instance (priority := low) {X : Type} {Y : X → Type} [Enc X] [∀ x, Enc (Y x)] :
    InterfaceCode (.fn X Y) := ⟨enc, fun x => inferInstanceAs (Enc (Y x))⟩

/-- One kind of query: `x : X` is answered by an element of `Y`. -/
abbrev Cryptography.functionInterface (X Y : Type) : Interface := .fn X fun _ => Y

/-- For each query the answers that may be given. -/
abbrev AllowedAnswers (S : Interface) : Type := ∀ q, S.Answer q → Prop

end QL
