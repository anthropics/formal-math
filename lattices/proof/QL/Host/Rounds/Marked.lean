/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Machine.Runs.Halting
import Crypto.Words.Memory
public import QL.Host.Rounds.Again
public import QL.Machine.Events.Traces
public import QLStatement.Base.Tie.Guest.Clocked
public import Crypto.Machine.ClassicalRun
import Crypto.Machine.Width
import QL.Machine.Recorded.Alike

/-! # A guest that calls the recorder -/

public section

namespace QL.Machine

open Crypto Crypto.Asm Asm.Code

/-- Run `A`, which calls the recorder, on the words at `b`; lengths, parameter and the address of the cell for the
words of the recorder are in the registers named. -/
abbrev callMarked (A : Prog (Adjoin Empty) Empty) (b : AOp) (ℓ n lv q : ℕ) : Asm.Code (Adjoin Empty) Empty :=
  (markedSite nofun q ⟨.reg ℓ, .reg n, .lit 0, .reg lv⟩).run A b

open Crypto.Comp ITree
open Prog (Store awt)

/-- The call, the addresses being at most `X`. -/
theorem runs_marked {A : Prog (Adjoin Empty) Empty} {b : AOp} {rℓ rn rv rq v ℓ n lv N X : ℕ} {C : Store}
    {α : Type} {t : Comp (Rec .empty) α} {R : α → Store → Prop} (hv : b.eval C.aregs = v) (hℓ : C.aregs rℓ = ℓ)
    (hn : C.aregs rn = n) (hlv : C.aregs rv = lv) (hq : C.aregs rq = v + ℓ + n)
    (hA : A.Runs (Rec .empty) 0 0 (.start [lv] (readWords C.mem v ℓ)) t fun x D κ => R x D ∧ κ.steps ≤ N)
    (hX : v + ℓ + n ≤ X) :
    (callMarked A b rℓ rn rv rq).Runs (Rec .empty) 0 ⊤ 0 C t fun x D m =>
      (∃ G E, R x G ∧ Agree (cells ∅ ∅ {v + ℓ + n}) C E ∧
        D = E.write (v + ℓ) (readWords G.mem (G.aregs 0) n)) ∧
        m ≤ 3 * N + lv + ℓ + n + 3 * awt X + 8 := by
  refine .congr ((runs_markedSite (ar := .empty) (N := fun _ => N) (R := fun x G => ∃ G', R x G' ∧ G = G'.forget)
    (fr := ⟨.reg rℓ, .reg rn, .lit 0, .reg rv⟩) (y := 0) ⟨hv, hℓ, hn, rfl, hlv⟩ nofun hq (hA.forget.mono ?_)
    fun _ => le_rfl).mono ?_) (fresh_zero t)
  · exact fun _ _ _ ⟨G, _, ⟨out, le⟩, store, steps, _⟩ => ⟨⟨G, out, store⟩, steps.trans_le le⟩
  rintro a _ m ⟨⟨_, E, ⟨G, out, rfl⟩, same, rfl⟩, steps⟩
  have frame := And.intro (Prog.awt_le_awt v X) (And.intro (Prog.awt_le_awt ℓ X) (Prog.awt_le_awt n X))
  have level := Prog.awt_le_self lv
  refine ⟨⟨G, E, out, same, rfl⟩, ?_⟩
  simp only [Prog.wt_eq, Finset.univ_eq_empty, Finset.sum_empty] at steps
  omega

variable {B : Prog Empty Empty} {m L N : ℕ} {l input : List Word}

theorem ends_louder (halts : HaltsOn B [L] l N) :
    ((louder B).tree (Rec .empty) 0 0 (.start [L] l) N).All fun _ r => (louder B).length + r.2.steps ≤ 2 * N :=
  (all_tree_louder halts.steps_le).mono fun _ _ ⟨_, loud, steps⟩ => by
    rw [length_louder]
    omega

/-- A program that makes the computation of `B` has the qubits and the outputs of `B`; of the `N` steps, `c` are left
for the numbers that it is told. -/
theorem within_of_last {P : Prog Empty Empty} {ps ps' : List ℕ} {T' c : ℕ} {N' s' : ℝ}
    {Φ : ((BitVec m → Prop) → ℝ) → Prop} (numbers : (ps.map Prog.wt).sum ≤ c)
    (run : P.Runs noOracle 0 0 (.start ps input) (B.output noOracle ps' 0 T' l m)
      fun y D κ => y = D.result m ∧ P.length + κ.steps ≤ N - c) (room : c ≤ N)
    (qubits : QubitsOn B ps' l s') (halts : HaltsOn B ps' l T') (law : Φ (outputWeight B ps' T' l)) (hN : N ≤ N') :
    Within P ps input N' s' Φ := by
  have whole := run.mono fun _ _ _ h => And.intro h.1 (h.2.trans (N.sub_le _))
  have ends : HaltsOn P ps input N := QL.haltsOn_iff.2
    (((run.rel_of_le (N.sub_le _)).all run.total).mono fun _ _ ⟨_, ⟨_, steps⟩, _⟩ => by omega)
  refine ⟨(qubitsOn_iff.2 (whole.qubitsWithin (qubitsWithin_map.2 (qubitsOn_iff.1 qubits.floor.1 T')))).mono
    qubits.floor.2, N, hN, ends, ?_⟩
  rwa [funext ends.outputWeight_eq_worth, whole.output_eq le_rfl, ← funext halts.outputWeight_eq_worth]

end QL.Machine
