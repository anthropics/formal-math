/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Quantum
public import PaperDetails.Common.Security
public import PaperDetails.Common.Probability
public import Mathlib.Data.Real.Basic
public import PaperDetails.Common.PPT

/-! TRUSTED. Beyond `PaperDetails/Common/{Security, Parties, PPT}`: further operations on parties, and the format in
which a named program samples. -/

public section

namespace QL.Cryptography

open Crypto

/-! ## Parties

Nothing here speaks of running times. -/

namespace Process

variable {S : Interface} {α : Type}

/-- `n` executions, one after the other. -/
@[expose] def times (n : ℕ) (t : Process S α) : Process S (List α) := (List.replicate n ()).mapM fun _ => t

/-- The fraction of the outputs `true` in `m` executions (`0` for `m = 0`). -/
@[expose] def estimate (t : Process S Bool) (m : ℕ) : Process S ℚ :=
  (times m t).bind fun l => ret ((l.count true : ℚ) / m)

/-- Some execution with answers in `ans` puts the query `q`. -/
@[expose] def Asked (ans : AllowedAnswers S) (q : S.Query) : Process S α → Prop
  | ret _ => False
  | ask q' k => q = q' ∨ ∃ a, ans q' a ∧ (k a).Asked ans q
  | draw μ k => ∃ a ∈ μ.support, (k a).Asked ans q

/-- No challenger tells `t` from `t'` better than `ε`. As for `Same`, there may be no challenger. -/
@[expose] def Close (ε : ℝ) (t t' : Process S α) : Prop :=
  ∀ (σ : Type) (h : ∀ q, σ → PMF (S.Answer q × σ)) (s : σ), (t.run h s).totalVariation (t'.run h s) ≤ ε

end Process

/-! ## A named polynomial-time algorithm: a program with its constants -/

namespace Code

variable (P : Code) {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  (x : ∀ i, α i)

/-- The program samples `K i` from `x i`. -/
@[expose] def Samples (K : ∀ i, PMF (β i)) : Prop := PPTBy P.prog P.C P.c x K

end Code

end QL.Cryptography
