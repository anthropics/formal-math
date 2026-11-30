/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Clocked
public import Crypto.Machine.Sober
public import QL.Machine.Runs.Setting
public import QL.Machine.Events.Traces
public import QL.Text.Alg.Value.Always

/-! # A classical program that a text runs step by step -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog Alg

variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {S : Interface} {c : Control Ω Empty Unit} {O : Oracle ar}
  {x : Transcript ar}

theorem transition_silent (h : Sober c) {r} (e : c.next ar.qsig 0 = .done r) :
    transition O (c.cfg ⟨0, .basis 0⟩ x) = (r.1.cfg ⟨0, .basis 0⟩ [], r.2) := by
  obtain ⟨τ, first, price⟩ := h.step_silent O nofun [] e
  change Prod.map _ _ ((step ar O nofun (c.cfg ⟨0, .basis 0⟩ [])).headD _) = _
  exact first ▸ Prod.ext rfl price

theorem transition_call (h : Sober c) {o q} {k : _ → _}
    (e : c.next ar.qsig 0 = .ask (.call o) q fun a => .done (k a)) : transition O (c.cfg ⟨0, .basis 0⟩ x) =
      ((k (O o [] q)).1.cfg ⟨0, .basis 0⟩ [⟨o, q, O o [] q⟩], (k (O o [] q)).2 + ar.price o) := by
  obtain ⟨τ, first, price⟩ := h.step_call O nofun [] e
  change Prod.map _ _ ((step ar O nofun (c.cfg ⟨0, .basis 0⟩ [])).headD _) = _
  exact first ▸ Prod.ext rfl price

variable (h : ∀ o, BitVec (ar.inLen o) → ℕ → Alg S (Option (BitVec (ar.outLen o) × ℕ))) (m : ℕ)

/-- The run from a state of the program. -/
@[expose] noncomputable def carriedOn (fuel left : ℕ) (c : Control (Adjoin Ω) Empty Unit) :
    Alg S (Option (BitVec m × ℕ)) :=
  carryOn h m fuel left (c.cfg ⟨0, .basis 0⟩ [])

variable {h m} {fuel left : ℕ} {c : Control (Adjoin Ω) Empty Unit}

theorem forTotal_eq (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (N : ℕ) : forTotal h m P ps input N =
    if N < startCost(P, ps) then .pure none else
      carriedOn h m (N + 1) (N - startCost(P, ps)) (.root (louder P) 0 id 0 (.start ps input)) := rfl

theorem carriedOn_final (final : c.Final) : carriedOn h m (fuel + 1) left c = .pure (some (c.C.result m, left)) := by
  rw [carriedOn, carryOn]
  exact ite_eq_left (Control.final_cfg.2 final)

private theorem carryOn_cfg (sober : Sober c) (x) :
    carryOn h m fuel left (c.cfg ⟨0, .basis 0⟩ x) = carriedOn h m fuel left c := by
  cases fuel
  · rfl
  obtain ⟨r, e, -⟩ | ⟨o, q, k, e, -⟩ := sober.next (ar := recording ar)
  · simp only [carriedOn, carryOn, transition_silent sober e, Control.final_cfg, Control.C_cfg]
  · simp only [carriedOn, carryOn, transition_call sober e, Control.final_cfg, Control.C_cfg]

section
variable (sober : Sober c) (busy : ¬c.Final)
include sober busy

theorem carriedOn_silent {r} (e : c.next (Rec ar) 0 = .done r) : carriedOn h m (fuel + 1) left c =
    if left < r.2 then .pure none else
      (note (enc (left - r.2, glance r.1 (assignee c.a)))).bind fun _ => carriedOn h m fuel (left - r.2) r.1 := by
  simp only [carriedOn, carryOn, transition_silent sober e, Control.final_cfg, busy, ite_false]
  rfl

theorem carriedOn_record {x} {k : _ → _} (e : c.next (Rec ar) 0 = .ask (.call none) x fun a => .done (k a))
    (next : ∀ a, Sober (k a).1) : carriedOn h m (fuel + 1) left c = if left < 1 then .pure none else
      (note (enc (BitVec.toNat (w := 64) x))).bind fun _ => carriedOn h m fuel (left - 1) (k (0 : BitVec 0)).1 := by
  rw [carriedOn, carryOn]
  simp only [transition_call sober e, Control.final_cfg, busy, ite_false, carryOn_cfg (next _)]
  rfl

theorem carriedOn_call {o q} {k : _ → _} (e : c.next (Rec ar) 0 = .ask (.call (some o)) q fun a => .done (k a))
    (next : ∀ a, Sober (k a).1) : carriedOn h m (fuel + 1) left c = if left < callCost ar o then .pure none else
      (h o q (left - callCost ar o)).andThen fun a => if left - callCost ar o < a.2 then .pure none else
        carriedOn h m fuel (left - callCost ar o - a.2) (k a.1).1 := by
  rw [carriedOn, carryOn]
  simp only [transition_call sober e, Control.final_cfg, busy, ite_false, carryOn_cfg (next _), Function.update_self,
    fun a => (steps_of_call e a).result]
  rfl

end

variable {ans : AllowedAnswers S} {N : ℕ}

/-- The run consists of records and of at most `n` calls. -/
theorem carryOn_induction {M : ℕ → Alg S (Option (BitVec m × ℕ)) → Prop} (done : ∀ n o, M n (.pure o))
    (noted : ∀ n v t, M n t → M (n + 1) ((note v).bind fun _ => t))
    (call : ∀ n o q, ∀ left ≤ N, ∀ k, (∀ a, M n (k a)) → M (n + 1) ((h o q left).andThen k)) (n) {left} (le : left ≤ N)
    (c) : M n (carryOn h m n left c) := by
  induction n generalizing left c with
  | zero => exact done ..
  | succ n ih =>
    rw [carryOn]
    split
    split
    · exact done ..
    split <;> split
    exacts [done .., noted _ _ _ (ih (by omega) _), done .., noted _ _ _ (ih (by omega) _), done ..,
      call _ _ _ _ (by omega) _ fun _ => by split; exacts [done .., ih (by omega) _]]

theorem asks_forTotal {ok} (asks : ∀ o q, ∀ left ≤ N, (h o q left).Asks ans ok) (P ps input) :
    (forTotal h m P ps input N).Asks ans ok := by
  rw [forTotal]
  split_ifs
  · exact .pure
  refine carryOn_induction (N := N) (M := fun _ t => t.Asks ans ok) (fun _ _ => .pure)
    (fun _ _ _ rest => .bind nofun fun _ _ => rest) (fun _ o q left within _ rest => (asks o q left within).bind ?_) _
    (Nat.sub_le ..) _
  rintro (_ | a) -
  exacts [.pure, rest a]

end QL.Machine
