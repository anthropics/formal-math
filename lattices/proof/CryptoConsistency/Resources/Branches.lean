/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Computes
import Crypto.Machine.Paths

/-! # From the branches of the machine to the computation of its program -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar} {T : ℕ}

/-- If all paths end within the space `S`, so do those from each state that the machine reaches, on any fuel. -/
theorem all_of_mem_exec {S : ℕ∞} {c : Control Ω Ξ Unit} {K x fuel r} (formed : c.WellFormed False 0 K.W)
    (all : (c.tree ar.qsig 0 T).All fun _ l => l.2.space ≤ S) (hr : r ∈ exec ar O R fuel (c.cfg K x)) :
    ∃ d : Control Ω Ξ Unit, r.1 = d.cfg r.1.bank r.1.side ∧ d.WellFormed False 0 r.1.bank.W ∧
      (d.tree ar.qsig 0 T).All fun _ l => l.2.space ≤ S := by
  induction fuel generalizing c K x r with
  | zero => cases List.mem_singleton.1 hr; exact ⟨c, rfl, formed, all⟩
  | succ fuel ih =>
    obtain ⟨first, hfirst, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨rest, hrest, rfl⟩ := List.mem_map.1 hr
    obtain ⟨_, d, n, _, _, path, e, formed', -⟩ := path_of_mem_step formed hfirst
    refine ih (r := rest) formed' ?_ (e ▸ hrest)
    by_cases final : c.Final
    · simp only [Control.next_of_none (at?_eq_none_iff.2 final.2), nextRet, final.1] at path
      cases path; exact all
    cases T with
    | zero => exact (not_all_abort _ (Control.tree_zero final ▸ all)).elim
    | succ T =>
      rw [Control.tree_succ final, all_bind] at all
      have next := all_map.1 (all.path path)
      rw [Control.tree_eq_of_le (next.mono fun _ _ _ => .inl T.le_succ)]
      exact next.mono fun _ _ => (Nat.cast_le.2 (le_max_right ..)).trans

/-- If a program keeps to its time, all paths end from each state that the machine reaches. -/
public theorem total_of_mem_exec {P : Prog Ω Ξ} {ps input fuel r} (time : P.Within ar ps 0 T)
    (hr : r ∈ exec ar O R fuel (.start P ps input [])) :
    (Control.tree ar.qsig 0 T ⟨r.1.a, r.1.stack, r.1.stores, ()⟩).Total := by
  obtain ⟨d, e, -, all⟩ := all_of_mem_exec (S := ⊤) (c := .root P 0 id 0 _) Control.wellFormed_start
    ((within_iff.1 time input trivial).mono fun _ _ _ => le_top) hr
  rw [e]
  exact all.total

/-- The stack frames count the qubits of the bank as space. -/
public theorem qubitsWithin_of_space {P : Prog Ω Ξ} {ps} {S : ℕ∞} (time : P.Within ar ps 0 T)
    (space : P.AtHalt ar ps 0 fun r => r.space ≤ S) : P.QubitsWithin ar ps S := by
  intro O R input fuel r hr
  have all := (within_iff.1 time input trivial).total.of_path fun es l path =>
    (Nat.cast_le.2 (Nat.le_add_left ..)).trans ((atHalt_iff fun _ _ => id).1 space input trivial T es l path)
  obtain ⟨c, -, formed, all⟩ := all_of_mem_exec (c := .root P 0 id 0 _) Control.wellFormed_start all hr
  obtain ⟨_, _, path⟩ := all.exists_path
  refine (Nat.cast_le.2 ?_).trans (all.path path)
  rw [formed.top_eq, Nat.zero_add]
  exact c.qubits_le_fp.trans (Control.fp_le_space path).1

end Crypto.Complexity
