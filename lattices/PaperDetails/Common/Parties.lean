/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs
public import PaperDetails.Common.Interface

/-! Parties that put queries and draw samples, and operations on them. -/

@[expose] public section

namespace QL.Cryptography

/-- A party with the interface `S` and output in `α`. Every execution is finite. -/
inductive Process (S : Interface) (α : Type) : Type 1
  | ret (a : α)
  | ask (q : S.Query) (k : S.Answer q → Process S α)
  | draw {β : Type} (μ : PMF β) (k : β → Process S α)

namespace Process

variable {S : Interface} {α σ : Type}

/-- The execution against a challenger `h` in the state `s`: the law of the output and of the last state. -/
noncomputable def run (h : ∀ q, σ → PMF (S.Answer q × σ)) : Process S α → σ → PMF (α × σ)
  | ret a, s => .pure (a, s)
  | ask q k, s => (h q s).bind fun r => (k r.1).run h r.2
  | draw μ k, s => μ.bind fun b => (k b).run h s

/-- The law of the output when every query `q` is answered by a fresh sample from `K q`. -/
noncomputable def call (K : ∀ q, PMF (S.Answer q)) : Process S α → PMF α
  | ret a => .pure a
  | ask q k => (K q).bind fun a => (k a).call K
  | draw μ k => μ.bind fun b => (k b).call K

/-- The law of the output when the function `O` answers the queries. -/
noncomputable def eval (O : ∀ q, S.Answer q) (t : Process S α) : PMF α := t.call fun q => .pure (O q)

/-- In every execution the prices `p q` of the queries add up to at most `n`. -/
def Costs (p : S.Query → ℕ) : Process S α → ℕ → Prop
  | ret _, _ => True
  | ask q k, n => p q ≤ n ∧ ∀ a, (k a).Costs p (n - p q)
  | draw μ k, n => ∀ a ∈ μ.support, (k a).Costs p n

/-- The executions of `t` and `t'` against any challenger have the same law. (If some query has no possible answer,
there is no challenger.) -/
def Same (t t' : Process S α) : Prop := ∀ (σ : Type) (h : ∀ q, σ → PMF (S.Answer q × σ)) (s : σ), t.run h s = t'.run h s

/-- After the exchanges `l` (the latest first), the party `t` acts as the next-message function `f` says; it draws
nothing. -/
inductive Follows (f : History S → S.Query ⊕ α) : History S → Process S α → Prop
  | ret {l a} : f l = .inr a → Follows f l (ret a)
  | ask {l q k} : f l = .inl q → (∀ a, Follows f (⟨q, a⟩ :: l) (k a)) → Follows f l (ask q k)

end Process

/-- The queries in `l` (the latest first) are those of the next-message function `f`. -/
def Consistent {S : Interface} {α : Type} (f : History S → S.Query ⊕ α) : History S → Prop
  | [] => True
  | e :: l => f l = .inl e.1 ∧ Consistent f l

namespace Process

variable {S : Interface} {α : Type}

/-- Some execution with answers in `ans` returns `a`. -/
def CanReturn (ans : AllowedAnswers S) : Process S α → α → Prop
  | ret a, b => b = a
  | ask q k, b => ∃ a, ans q a ∧ (k a).CanReturn ans b
  | draw μ k, b => ∃ a ∈ μ.support, (k a).CanReturn ans b

end Process

/-- `|Pr[b' = b] - 1/2|` for a fair bit `b`, where `G b` is the law of `b'`. -/
noncomputable def guessAdvantage (G : Bool → PMF Bool) : ℝ :=
  |acceptProbability (fair.bind fun b => (G b).map (· == b)) - 1 / 2|

end QL.Cryptography

namespace QL.Cryptography.Process

variable {S S' : Interface} {α β σ : Type}

/-- One after the other. -/
protected def bind : Process S α → (α → Process S β) → Process S β
  | ret a, f => f a
  | ask q k, f => ask q fun a => (k a).bind f
  | draw μ k, f => draw μ fun b => (k b).bind f

/-- Parties are written in `do` notation. -/
instance instMonad : Monad (Process S) where
  pure := ret
  bind := Process.bind

/-- Put a query. -/
def query (q : S.Query) : Process S (S.Answer q) := ask q ret

/-- Every query `q` is replaced by an execution of `h q`. -/
def subst (h : ∀ q, Process S' (S.Answer q)) : Process S α → Process S' α
  | ret a => ret a
  | ask q k => (h q).bind fun a => (k a).subst h
  | draw μ k => draw μ fun b => (k b).subst h

/-- `f 0, …, f (n - 1)` in turn, passing on a state. -/
def iter (f : ℕ → σ → Process S σ) (s : σ) : ℕ → Process S σ
  | 0 => ret s
  | n + 1 => (iter f s n).bind (f n)

end QL.Cryptography.Process
