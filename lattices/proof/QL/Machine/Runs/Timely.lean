/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Setting
import Crypto.Machine.Paths
public import PaperDetails.Common.Supplied

/-! # Runs in time -/

public section

namespace QL

open Crypto Crypto.Comp ITree

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {R : QOracle ar} {P : Prog Ω Ξ}
  {K : QBank} {ps : List ℕ} {T m : ℕ} {input : List Word}

variable (ar P ps T input) in
/-- On `w` qubits, every path of the computation ends in time. -/
abbrev Timely (w : ℕ) : Prop := (P.tree ar.qsig w 0 (.start ps input) T).All fun es l =>
  startCost(P, ps) + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ T

variable (ar P ps T input) in
/-- Every path that ends does so in time. -/
abbrev EndsInTime : Prop := ∀ es l, (P.tree ar.qsig 0 0 (.start ps input) T).Path es l →
  startCost(P, ps) + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ T

/-- All branches halt, whatever the classical oracles answer, exactly if all paths are in time. -/
theorem halted_iff_timely :
    (∀ O, ∀ r ∈ runFrom ar O R P K ps T input m, r.halted) ↔ Timely ar P ps T input K.W := by
  refine .trans ?_ (Prog.final_iff_all (R := R) (K := K) Prog.Control.wellFormed_whole)
  simp only [runFrom, List.forall_mem_map, decide_eq_true_eq]
  rfl

end QL
