/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Elab.InfoTree.Main
public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public import Lean.Parser.Extra
public meta import QLMeta.Registry
public meta import QLMeta.Rule
public import QL.Tactic.Small
public import QLMeta.Terms

/-! # The attributes `@[num f]`, for what is known of each term `f ..`, and `@[real_cast]` -/

public meta section

/-- A rule that moves a cast inside, beyond those of `push_cast`. -/
register_simp_attr real_cast

namespace QL.Numbers

open Lean Meta Terms

/-- The facts, by the function that they are about. -/
initialize numExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ← registerFacts

/-- `@[num f]`: comparisons about one term `f ..`, such as `x ≤ ⌈x⌉₊`. The tactics add them to the context,
whereas `@[sign]` answers the questions of `positivity`. -/
syntax (name := numAttr) "num " ident : attr

initialize registerBuiltinAttribute {
  name := `numAttr
  descr := "a fact for the tactics on numbers"
  add := fun decl stx kind => do numExt.add (← Elab.realizeGlobalConstNoOverloadWithInfo stx[1], decl) kind }

/-- The names of the facts on the function `f`. -/
def factsOn (f : Name) : CoreM (Array Name) := return (numExt.getState (← getEnv)).getD f #[]

/-- The fact `n` at the term `x`; `side` proves its hypotheses. -/
def factAt {m : Type → Type} [Monad m] [MonadLiftT MetaM m] (n : Name) (x : Expr) (side : MVarId → m Unit) :
    m Expr := instantiateAt n (·.find? (headName · == headName x)) x side

end QL.Numbers
