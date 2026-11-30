/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Attributes
public meta import Lean.ScopedEnvExtension
public import QL.Tactic.Small

/-! # The marks by which a declaration tells the command `extract` how to treat it -/

public meta section

namespace QL.Named

open Lean

/-- A judgment whose rules `extract` may make subroutines. -/
initialize callAttr : TagAttribute ← registerTagAttribute `extract_call "its rules may become subroutines"

/-- A rule that `extract` does not make a subroutine: its bound for the size is chosen according to the arguments, and
a logarithm of a bound is lost if the rule is proved for variables. -/
initialize inlineAttr : TagAttribute ← registerTagAttribute `extract_inline "a rule that is no subroutine"

/-- A rule whose data count as one application of a rule, since it calls its programs as subroutines. -/
initialize lightAttr : TagAttribute ← registerTagAttribute `extract_light "a rule of weight one"

/-- An inductive predicate `J` that carries the data of the conclusion of `J.sound`, which is proved by induction. -/
initialize soundAttr : TagAttribute ← registerTagAttribute `extract_sound "a predicate with the data of J.sound"

/-- A definition whose data depend on an argument; `extract` unfolds it. -/
initialize unfoldAttr : TagAttribute ← registerTagAttribute `extract_unfold "a definition that extract unfolds"

/-- Programs, and records of programs, as types of variables that are arguments of extracted data. -/
initialize programExt : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension { addEntry := NameSet.insert, initial := {} }

initialize registerBuiltinAttribute {
  name := `extract_program
  descr := "a type of programs"
  add := fun decl _ kind => programExt.add decl kind }

end QL.Named
