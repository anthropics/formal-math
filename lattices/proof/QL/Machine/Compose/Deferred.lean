/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Calls
public import QL.Machine.Runs.Clocked
public import QL.Machine.Runs.Partial
import Crypto.Machine.Paths

/-! # The value of a run from that of its tree: steps that are paid at the end, guests that keep to bounds -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Store Control)
open scoped ENNReal

variable {Ω Ξ ω : Type} {Θ : QSig Ω Ξ} {V : FnT (effSig Θ) ω} {τ : ℝ≥0∞} {μ : ω} {post : Store → ω → ℝ≥0∞} {w : ℕ}

/-- The steps of a run may be paid at its end. -/
theorem Defers.runValue_le (h : Defers τ V) (hV : V.Good ⊤) (y n) (c : Control Ω Ξ Unit) :
    runValue V (τ * y) post ⊤ w n c μ ≤ Tape.val V (ptree Θ w n c) (payOn ⊤ (τ * y) post) μ := by
  refine le_trans ?_ (val_mono (t := ptree Θ w n c) (f := fun l μ => τ * y * l.2.steps + l.1.elim 0 (post · μ))
    hV (fun _ _ _ _ => le_iInf fun _ => le_rfl) _)
  induction n generalizing c μ with
  | zero | succ n ih =>
    by_cases hc : c.Final
    · simp [runValue_final hc, ptree_final hc]
    first
    | simp [runValue_zero hc]
    | obtain ⟨k, same⟩ := Control.next_steps (Θ := Θ) (w := w) c
      rw [ptree_succ, val_bind]
      refine (runValue_succ_le hc le_top (same.mono fun _ _ => le_of_eq)).trans ?_
      rw [mul_assoc]
      refine (h.val hV ..).trans (val_mono hV (fun _ r path _ => ?_) _)
      rw [val_map]
      exact (add_le_add_right (ih _) _).trans ((h.val hV ..).trans
        (val_mono hV (fun _ l _ _ => by simp [mul_add, add_assoc, ← mul_assoc, same.path path]) _))

/-- A classical run is worth at most `T` steps and what it is worth while it keeps to `T` steps and `S` words. -/
theorem runValue_le_bounded {Θ : QSig Ω Empty} {V : FnT (effSig Θ) ω} (hV : V.Good ⊤) {S f T n : ℕ}
    {c : Control Ω Empty Unit} (plain : c.Classical) :
    runValue (byCalls fun q => V ⟨.call q.1, q.2⟩) τ post S 0 n c μ ≤
      τ * T + val V (bounded Θ S f T c) (fun o => o.elim ⊤ post) μ := by
  unfold bounded
  generalize f + 1 = f
  induction f generalizing T n c μ with
  | zero => exact le_add_left le_top
  | succ f ih =>
    rw [clocked]
    split
    case isFalse =>
      split
      exacts [le_add_left ((runValue_final ‹_ ∧ _›.2).trans_le (iInf_le _ (Nat.cast_le.2 ‹_ ∧ _›.1))),
        le_add_left le_top]
    obtain ⟨sp, going, cheap⟩ : c.fp ≤ S ∧ ¬c.Final ∧ stepsOf Θ c ≤ T := ‹_›
    obtain _ | n := n
    · exact Upto.one going (Nat.cast_le.2 sp) 0 one_pos
    obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le cheap
    rw [val_bind, Nat.cast_add, mul_add, add_assoc, Nat.add_sub_cancel_left]
    refine (runValue_succ_le going (Nat.cast_le.2 sp) ((all_stepsOf c).mono fun _ _ => le_of_eq)).trans
      (add_le_add_right ?_ _)
    obtain ⟨r, e, plain⟩ | ⟨o, q, r, e, plain⟩ := plain.next (Θ := Θ) (base := 0) <;> rw [e]
    exacts [ih plain, hV.le ⟨.call o, q⟩ _ _ _ (fun y _ μ => ih (plain y)) μ]

end QL.Tape
