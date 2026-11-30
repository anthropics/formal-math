/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Compose.Forward
public import QLStatement.Base.Tie.Run.Trace

/-! # A guest that calls the recorder

The recorder is not handed on, so that the host can be silenced: code passes its words on. All other names are handed
on. -/

public section

namespace QL.Machine

open Crypto Crypto.Asm Asm.Code Crypto.Comp ITree Tape
open Prog (Store wt)

variable {Ω α : Type}

/-- The words for the recorder pass through the cell at the address in register `q`. -/
@[expose] def markedSite (wid : Ω → AOp × AOp) (q : ℕ) (fr : Frame) : Site (Adjoin Ω) Empty (Adjoin Ω) Empty :=
  forwardSite (·.elim (.lit 64, .lit 0) wid) q fr Option.isSome

variable [Fintype Ω] [DecidableEq Ω] {wid : Ω → AOp × AOp} {q : ℕ} {fr : Frame} {A : Prog (Adjoin Ω) Empty} {b : AOp}

theorem avoids_markedSite {quantum names} (hA : quantum → A.Classical)
    (handed : ∀ o, ¬names (some o) := by exact nofun) (plain : fr.qubits = .lit 0 := by rfl) :
    ((markedSite wid q fr).run A b).Avoids quantum names :=
  avoids_forwardSite (⟨plain, hA ·⟩) (by rintro (_ | o) ⟨⟩; exact handed o)

/-- A step of the guest costs `y + 3` steps, if a call has the price `y` at most. -/
theorem runs_markedSite {ar : Arity Ω Empty} {p} {y w v ℓ n lv : ℕ} {C : Store} {t : Comp (recording ar).qsig α}
    {R : α → Store → Prop} {N : α → ℕ} (entry : fr.Reads b C v ℓ n 0 lv)
    (widths : ∀ o, (wid o).1.eval C.aregs = ar.inLen o ∧ (wid o).2.eval C.aregs = ar.outLen o)
    (cell : C.aregs q = v + ℓ + n)
    (hA : A.Runs _ 0 0 (C.guest v ℓ lv) t fun x D κ => R x D ∧ κ.steps ≤ N x) (price : ∀ o, p o ≤ y) :
    ((markedSite wid q fr).run A b).Runs (recording ar).qsig p ⊤ w C (fresh 0 w t) fun x D m =>
      (∃ G E, R x G ∧ Agree (cells ∅ ∅ {v + ℓ + n}) C E ∧ D = E.write (v + ℓ) (readWords G.mem (G.aregs 0) n)) ∧
        m ≤ (y + 3) * N x + ℓ + n + wt v + wt ℓ + wt n + wt lv + ∑ o, (wt (ar.inLen o) + wt (ar.outLen o)) + 4 := by
  refine (runs_forwardSite (M := ⊤) ⟨entry, ?names⟩ cell ?word price hA (fun _ _ => trivial)
    fun _ _ _ _ => le_top).mono ?back
  case names =>
    refine Callee.textArity_qsig ?_ ?_ <;> rintro (_ | o)
    exacts [rfl, (widths o).1, rfl, (widths o).2]
  case word => exact fun | none, _ => ⟨.inl rfl, (by decide : words 64 + words 0 ≤ 1)⟩ | some _, h => (h rfl).elim
  case back =>
    rintro a _ m ⟨G, κ, D, ⟨out, steps : _ ≤ N a⟩, same, rfl, hosted⟩
    have names : ∑ o, (wt ((recording ar).qsig.inW o) + wt ((recording ar).qsig.outW o)) =
        wt 64 + wt 0 + ∑ o, (wt (ar.inLen o) + wt (ar.outLen o)) := Fintype.sum_option _
    rw [Prog.hostCost_steps, Cost.zero_steps, Prog.frameWords, names,
      Prog.wt_eq_one (a := 64) (by decide), Prog.wt_eq_one (a := 0) (by decide)] at hosted
    exact ⟨⟨G, D, out, same, rfl⟩, by nlinarith [Nat.mul_le_mul_left y steps]⟩

end QL.Machine
