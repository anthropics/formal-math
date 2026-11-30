/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import PaperDetails.Common.Alg.Basic

/-! Probabilities for texts: the execution with an oracle, the probability of a set of outputs. -/

@[expose] public section

namespace QL

variable {S : Interface} {α : Type}

/-- An oracle for a text: the law of the answer may depend on all that precedes the call. -/
abbrev Interface.Oracle (S : Interface) : Type := History S → ∀ q, PMF (S.Answer q)

/-- The oracle that answers `q` by a fresh sample from `K q`. -/
def Interface.Oracle.fresh (K : ∀ q, PMF (S.Answer q)) : S.Oracle := fun _ => K

/-- The end of an execution: the output, if there is one, the history and the number of rounds of loops. -/
structure Run (S : Interface) (α : Type) : Type where
  out : Option α
  history : History S
  rounds : ℕ

namespace Alg

/-- At most `n` rounds of a loop whose body is executed by `body`. -/
noncomputable def runLoop {σ : Type} (body : σ → History S → ℕ → PMF (Run S (σ ⊕ α))) :
    ℕ → σ → History S → ℕ → PMF (Run S α)
  | 0, _, h, r => .pure ⟨none, h, r⟩
  | n + 1, s, h, r => (body s h (r + 1)).bind fun x => match x.out with
    | none => .pure ⟨none, x.history, x.rounds⟩
    | some (.inl s') => runLoop body n s' x.history x.rounds
    | some (.inr a) => .pure ⟨some a, x.history, x.rounds⟩

/-- The execution with the oracle `O`, stopped without output when a loop has made `n` rounds. -/
noncomputable def run (O : S.Oracle) (n : ℕ) : {α : Type} → Alg S α → History S → ℕ → PMF (Run S α)
  | _, pure a, h, r => .pure ⟨some a, h, r⟩
  | _, note _, h, r => .pure ⟨some (), h, r⟩
  | _, ask q, h, r => (O h q).map fun a => ⟨some a, ⟨q, a⟩ :: h, r⟩
  | _, bind t k, h, r => (t.run O n h r).bind fun x => match x.out with
    | none => .pure ⟨none, x.history, x.rounds⟩
    | some a => (k a).run O n x.history x.rounds
  | _, loop b s, h, r => runLoop (fun s => (b s).run O n) n s h r

/-- The probability that `t`, executed with the oracle `O`, terminates with an output in `A`. -/
protected noncomputable def chance (O : S.Oracle) (t : Alg S α) (A : Set α) : ℝ :=
  (⨆ n, (t.run O n [] 0).toOuterMeasure {x | ∃ a ∈ A, x.out = some a}).toReal

end Alg

end QL
