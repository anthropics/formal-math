/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import QLMeta.Registry
public meta import QLMeta.Terms

/-! # The attribute `@[enclosure]`, for the rules of the tactic `interval` -/

public meta section

namespace QL.Interval

open Lean Meta Terms

/-- The rules, by the function whose values they enclose. -/
initialize enclosureExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ← registerFacts

initialize registerBuiltinAttribute {
  name := `enclosure
  descr := "a rule x ∈ a → f x ∈ g a for balls a"
  add := fun decl _ kind => do enclosureExt.add (headName (← getConstInfo decl).type.getForallBody.appArg!, decl) kind }

end QL.Interval
