/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Basic
public import PaperDetails.Common.Alg.Loops

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Alg/Loops`: loops and recursion for texts. -/

public section

namespace QL.Alg

/-! ## Further loops for texts -/

variable {S : Interface} {α β γ ι σ ρ : Type}

/-- Execute `f x` for the members `x` of `l` in turn and return the list of the outputs; "failure" if one of them
fails. -/
@[expose] def mapTry (l : List β) (f : β → Alg S (Option γ)) : Alg S (Option (List γ)) :=
  (forEachUntil l [] fun x acc => (f x).bind fun o => pure (o.elim (.inr ()) fun y => .inl (acc ++ [y]))).bind
    fun r => pure r.getLeft?

/-- `hosted` without a memory. -/
@[expose] def attempted {S' : Interface} (h : ∀ q : S.Query, Alg S' (Option (S.Answer q))) (t : Alg S α) :
    Alg S' (Option α) :=
  (t.hosted (fun q _ => (h q).bind fun o => pure (o.map (·, ()))) ()).bind fun o => pure (o.map Prod.fst)

/-- A loop whose rounds append members to an output list. -/
@[expose] def emit (b : σ → Alg S ((σ × List γ) ⊕ ρ)) (s : σ) : Alg S (List γ × ρ) :=
  loop (fun p : σ × List γ =>
    (b p.1).bind fun r => pure (r.elim (fun x => .inl (x.1, p.2 ++ x.2)) fun y => .inr (p.2, y))) (s, [])

/-- The round `t` appends its members to `o`, or ends the loop. -/
@[expose] def appUntil (t : Alg S ((σ × List γ) ⊕ ρ)) (o : List γ) : Alg S ((σ × List γ) ⊕ (ρ × List γ)) :=
  t.bind fun r => pure (r.map (fun x => (x.1, o ++ x.2)) (·, o))

/-- Run `f 0, …, f (n - 1)`, passing on a state. The counter is binary. -/
@[expose] def times (n : ℕ) (s : σ) (f : ℕ → σ → Alg S σ) : Alg S σ :=
  loop (fun p : ℕ × σ => if p.1 < n then (f p.1 p.2).bind fun s => pure (.inl (p.1 + 1, s)) else pure (.inr p.2)) (0, s)

/-- The same, left as soon as a round returns `.inr y`. -/
@[expose] def timesUntil (n : ℕ) (s : σ) (f : ℕ → σ → Alg S (σ ⊕ ρ)) : Alg S (σ ⊕ ρ) :=
  loop (fun p : ℕ × σ =>
    if p.1 < n then (f p.1 p.2).bind fun r => pure (r.elim (fun s => .inl (p.1 + 1, s)) fun y => .inr (.inr y))
    else pure (.inr (.inl p.2))) (0, s)

/-- `timesUntil`; the lists that the rounds return are appended. -/
@[expose] def gatherNUntil (n : ℕ) (s : σ) (f : ℕ → σ → Alg S ((σ × List γ) ⊕ ρ)) :
    Alg S ((σ × List γ) ⊕ (ρ × List γ)) :=
  timesUntil n (s, []) fun j p => appUntil (f j p.1) p.2

/-- The call is made if the number `n` of calls that are left is not zero. -/
@[expose] def callsLeft : Host S S ℕ := fun q n =>
  tick.bind fun _ => if n = 0 then pure none else (ask q).bind fun a => pure (some (a, n - 1))

/-- `t`, stopped with «failure» when it is about to make more than `T` calls. -/
@[expose] protected def budget (T : ℕ) (t : Alg S α) : Alg S (Option α) :=
  (t.hosted callsLeft T).bind fun o => pure (o.map Prod.fst)

/-- The calls of either kind are answered by `t₁` and `t₂`. -/
@[expose] def either {S₁ S₂ : Interface} (t₁ : ∀ q, Alg S (S₁.Answer q)) (t₂ : ∀ q, Alg S (S₂.Answer q)) :
    ∀ q, Alg S ((S₁ ⊞ S₂).Answer q)
  | .inl q => t₁ q
  | .inr q => t₂ q

/-- The algorithm `u q`, whose calls are answered by `t`; to call it takes one step. -/
@[expose]
def answeredBy {S₁ S₂ : Interface} (u : ∀ q, Alg S₁ (S₂.Answer q)) (t : ∀ q, Alg S (S₁.Answer q)) (q : S₂.Query) :
    Alg S (S₂.Answer q) :=
  tick.bind fun _ => (u q).subst t

end QL.Alg

/-! ## Texts that call themselves, and loops that search or collect -/

namespace QL

/-- Calls of a subprogram: the query is its argument, the answer its value. As an interface this is `Interface.fn`; the
name marks the calls whose arguments and values need not be of polynomial length. -/
@[expose] def bigSig (Q : Type) (A : Q → Type) : Interface := .fn Q A

namespace Alg

variable {S : Interface} {α β : Type}

/-- The recursive algorithm with the text `body`, to the depth `k`: a call to `R` is an execution of `body`. Below this
depth it does not halt. -/
@[expose] def recurse (R : Interface) (body : ∀ q, Alg (S ⊞ R) (R.Answer q)) : ℕ → ∀ q, Alg S (R.Answer q)
  | 0, _ => stuck
  | k + 1, q => (body q).answer (recurse R body k)

/-- Run `f x` for the members `x` of `l` in turn until one returns something. -/
@[expose] def firstSome (l : List α) (f : α → Alg S (Option β)) : Alg S (Option β) :=
  (forEachUntil l () fun x _ => (f x).bind fun o => pure (o.elim (.inl ()) .inr)).bind fun r => pure r.getRight?

/-- Run `f x` for the members `x` of `l` in turn and return the union of the outputs. -/
@[expose] def unionOver [DecidableEq β] (l : List α) (f : α → Alg S (Finset β)) : Alg S (Finset β) :=
  (mapA l f).bind fun outputs => pure (outputs.foldr (· ∪ ·) ∅)

end Alg

end QL
