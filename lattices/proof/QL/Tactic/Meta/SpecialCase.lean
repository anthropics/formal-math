/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import QLMeta.Rule
public meta import Mathlib.Lean.Meta.Simp
public meta import Mathlib.Util.AddRelatedDecl

/-! # Attributes that declare a special case of a theorem -/

public meta section

namespace QL.Terms

open Lean Meta

/-- The attribute `attr` declares, for a theorem `src`, the theorem `target src`: the special case `case`, whose
statement is simplified by the equations `facts`. -/
def registerSpecialCase (attr : Name) (descr : String) (target : Name → Name) (case : Expr → MetaM Expr)
    (facts : List Name) (ref : Name := by exact decl_name%) : IO Unit :=
  registerBuiltinAttribute {
    ref, name := attr, descr
    applicationTime := .afterCompilation
    add := fun src stx _ => MetaM.run' do
      Mathlib.Tactic.addRelatedDecl src (target src) stx ⟨mkNullNode⟩ fun value levels => do
        let ctx ← Simp.mkContext {} #[← facts.foldlM (·.addConst ·) {}] (← getSimpCongrTheorems)
        let value ← simpType (fun e => return (← simp e ctx).1) (← case value)
        return (value, levels.filter (collectLevelParams {} value).params.contains) }

end QL.Terms
