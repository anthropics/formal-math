/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Notes

/-! # Texts that only make events -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α : Type} {ans : AllowedAnswers S} {τ : ℝ≥0∞} {n : ℕ} {a b : α} {t : Alg S α}

/-- `n` events, and one more. -/
@[expose] def cost (n : ℕ) : Alg S Unit := .loop (fun k : ℕ => .pure (k.casesOn (.inr ()) .inl)) n

/-- `n` events. -/
@[expose] def ticks (n : ℕ) : Alg S Unit := n.casesOn (.pure ()) cost

/-- `t`, after `cost n`. -/
@[expose] def after (n : ℕ) (t : Alg S α) : Alg S α := (cost n).bind fun _ => t

/-- The value `a`, after `cost n`. -/
@[expose] def charge (n : ℕ) (a : α) : Alg S α := after n (.pure a)

@[simp] theorem unmarked_cost : (cost n : Alg S Unit).Unmarked := fun | 0 | _ + 1 => trivial

@[simp] theorem unmarked_after : (after n t).Unmarked ↔ t.Unmarked := by simp [after]

@[simp] theorem unmarked_charge : (charge n a : Alg S α).Unmarked := ⟨unmarked_cost, fun _ => trivial⟩

section
variable {V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] [Payoff V] {_ : Marking V} {E : Fn S V}

@[simp] theorem wp_cost (f : Unit → V) : (cost n : Alg S Unit).wp E τ f = (n + 1 : ℝ≥0∞) * τ + f () := by
  have succ (k : ℕ) : ((k + 1 : ℕ) + 1 : ℝ≥0∞) * τ + f () = τ + ((k + 1 : ℝ≥0∞) * τ + f ()) := by
    rw [← Payoff.add_assoc, add_mul, one_mul, add_comm, Nat.cast_succ]
  refine le_antisymm (wp_loop_le (fun k : ℕ => (k + 1 : ℝ≥0∞) * τ + f ()) (fun k => ?_) n) (le_iInf₂ fun X hX => ?_)
  · cases k with
    | zero => simp
    | succ k => exact (succ k).ge
  · induction n with
    | zero => simpa using hX 0
    | succ n ih => exact (succ n).trans_le ((Payoff.add_le_add_right ih τ).trans (by simpa using hX (n + 1)))

theorem wp_ticks (f : Unit → V) : (ticks n : Alg S Unit).wp E τ f = (n : ℝ≥0∞) * τ + f () := by
  cases n <;> simp [ticks, Payoff.zero_add]

@[simp] theorem wp_after (f : α → V) : (after n t).wp E τ f = (n + 1 : ℝ≥0∞) * τ + t.wp E τ f := wp_cost ..

@[simp] theorem wp_charge (f : α → V) : (charge n a : Alg S α).wp E τ f = (n + 1 : ℝ≥0∞) * τ + f a := wp_cost ..

end

attribute [pointwise] wp_after wp_charge

@[simp] theorem out_cost {v} : (cost n : Alg S Unit).Out ans v := by
  induction n with
  | zero => exact .stop rfl
  | succ n ih => exact .more rfl ih

@[simp] theorem not_asked_cost {q} : ¬(cost n : Alg S Unit).Asked ans q := fun ⟨_, _, h⟩ => h

@[simp] theorem out_after : (after n t).Out ans a ↔ t.Out ans a := ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(), out_cost, h⟩⟩

@[simp] theorem asked_after {q} : (after n t).Asked ans q ↔ t.Asked ans q :=
  ⟨fun h => h.elim (not_asked_cost · |>.elim) fun ⟨_, _, h⟩ => h, fun h => .inr ⟨(), out_cost, h⟩⟩

@[simp] theorem out_charge : (charge n a : Alg S α).Out ans b ↔ b = a := out_after

@[simp] theorem not_asked_charge {q} : ¬(charge n a : Alg S α).Asked ans q := fun h => asked_after.1 h

theorem Reach.after {σ : Type} {s : σ} {b : σ → Alg S (σ ⊕ α)} {e : σ → ℕ} {s'} (r : Reach ans b s s') :
    Reach ans (fun s => .after (e s) (b s)) s s' :=
  .mono (fun _ _ => out_after.2) _ _ r

end QL.Alg
