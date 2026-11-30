/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Repeat
public import QL.Run.Short.Lists
public import QL.Data.Index.Equiv

/-! # Repetition in polynomial time -/

public section

namespace QL.Feas

open Alg

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α : Γ.ι → Type} [∀ i, Enc (α i)]
  {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} {k : Γ.ι → ℕ} (hk : PolyU Γ k)
include hk

@[poly] theorem hits {t : ∀ i, Alg (S i) Bool} (h : Feas Γ ans t) : Feas Γ ans fun i => hits (k i) (t i) := by
  poly [Alg.hits]

@[poly] theorem majority {t : ∀ i, Alg (S i) (Option Bool)} (h : Feas Γ ans t) :
    Feas Γ ans fun i => majority (k i) (t i) := by
  poly [Alg.majority]

variable {t : ∀ i, Alg (S i) (Option (α i))} (h : Feas Γ ans t) {test : ∀ i, α i → Bool}
include h

@[poly] theorem firstGood (ht : Poly (Γ.ext α fun i y => (t i).Out (ans i) (some y)) fun p => test p.1 p.2.1) :
    Feas Γ ans fun i => firstGood (k i) (test i) (t i) := by
  refine .tries hk (h.bind (.pure (Poly.option_bind .var (.cond_bool ?_ (.some (.weakenSub .var)) .none))))
  exact Poly.feed (f := test) ht Ctx.Le.refl.ext⁺ .var fun p => p.2.2 ▸ p.1.2.2

variable {β : Γ.ι → Type} [∀ i, LinearOrder (β i)] {cost : ∀ i, α i → β i}

/-- The outputs are tested together, so that what the test needs is prepared once. -/
theorem best_of_filter
    (ht : Poly (Γ.ext (fun i => List (α i)) fun i l => ∀ y ∈ l, (t i).Out (ans i) (some y)) fun p =>
      p.2.1.filter (test p.1))
    (hc : Poly (Γ.ext (fun i => α i × α i) fun i y => ((t i).Out (ans i) (some y.1) ∧ test i y.1) ∧
      (t i).Out (ans i) (some y.2) ∧ test i y.2) fun p => cost p.1 p.2.1.1 < cost p.1 p.2.1.2) :
    Feas Γ ans fun i => best (k i) (test i) (cost i) (t i) := by
  have mem {i l y} (o : (Alg.collect (k i) fun _ => t i).Out (ans i) l) (hy : y ∈ l.filterMap id) :
      (t i).Out (ans i) (some y) := out_of_mem_collect o (by simpa using hy)
  refine .bind (.collect_unary hk h.weaken) (.pure (Poly.list_argmin (Poly.feed
    (f := fun i (l : List (α i)) => l.filter (test i)) ht Ctx.Le.refl.ext (.list_filterMap .var .var)
    fun p _ => mem p.2.2) ?_))
  exact Poly.feed (f := fun i (y : α i × α i) => cost i y.1 < cost i y.2) hc Ctx.Le.refl.ext⁺ .var fun p =>
    ⟨(List.mem_filter.1 p.2.2.1).imp_left (mem p.1.2.2), (List.mem_filter.1 p.2.2.2).imp_left (mem p.1.2.2)⟩

@[poly] theorem best (ht : Poly (Γ.ext α fun i y => (t i).Out (ans i) (some y)) fun p => test p.1 p.2.1)
    (hc : Poly (Γ.ext (fun i => α i × α i) fun i y => ((t i).Out (ans i) (some y.1) ∧ test i y.1) ∧
      (t i).Out (ans i) (some y.2) ∧ test i y.2) fun p => cost p.1 p.2.1.1 < cost p.1 p.2.1.2) :
    Feas Γ ans fun i => best (k i) (test i) (cost i) (t i) :=
  best_of_filter hk h (.list_filter .var (Poly.feed (f := test) ht Ctx.Le.refl.ext⁺ .var fun p => p.1.2.2 _ p.2.2)) hc

end QL.Feas
