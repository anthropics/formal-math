/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Classes
import CryptoConsistency.Hosting.Call
import CryptoConsistency.Languages.Deciding
import Crypto.Words.Memory

/-! # The time classes relative to a language are closed under complement

This holds on true answers too, although runs that lose need not halt: a run that wins returns the verdict. -/

namespace Crypto.Complexity

open ITree Crypto.Comp
open Prog hiding Runs
open Asm Asm.Code Hosting
open scoped PolyBd

namespace Oracles

/-- Flip the lowest bit of the result and point at it. -/
abbrev flipBit : Code Empty Empty :=
  atom (.ld 0 (.reg Reg.result)) ;; atom (.op .xor 0 (.reg 0) (.lit 1)) ;;
    atom (.st (.reg Reg.result) (.reg 0)) ;; point

theorem concludes_flipBit : Concludes flipBit (m := 1) (~~~·) := fun D bits =>
  .atom_seq trivial <| .atom_seq trivial <| .atom_seq trivial <| .atom trivial
    ⟨⟨by simp [Store.result, readBits_one, Op.eval], bits⟩, by have := awt_le_self (D.aregs Reg.result); simp; omega⟩

/-- The lengths of a host for queries of `poly d n` bits. -/
abbrev widths (d : ℕ) : Lengths := { width := .poly d }

/-- Run `G` on the input and the names of the host, and put out the other bit. -/
abbrev negated (d : ℕ) (G : Prog (Adjoin Unit) Unit) : Code (Adjoin Unit) Unit :=
  host (widths d).load flipBit Option.isNone (fun _ => some ()) .same .qsame G

variable {G : Prog (Adjoin Unit) Unit}

theorem classical_negated {d : ℕ} (h : G.Classical) : (negated d G).assemble.Classical :=
  classical_host (widths d).classical_load h (fun _ => id) (by simp)

/-- The negated program keeps to its time if `G` does, and wins on `Kᶜ` as `G` does on `K`. -/
theorem exists_negated (L K : Language Bool) (d c : ℕ) : ∃ e, ∀ n,
    (G.Within (guestArity (poly d n)) [n] 0 (poly c n) →
      (negated d G).assemble.Within (guestArity (poly d n)) [n] 0 (poly e n)) ∧
      ∀ x, (decisionWith L d K n).successProb G [n] (poly c n) x ≤
        (decisionWith L d Kᶜ n).successProb (negated d G).assemble [n] (poly e n) x := by
  have run n l := (tracks_relay (ar := guestArity (poly d n)) (G := G) (prepares_load (widths d) n l)
    (g := G.timed _ [n] 0 (poly c n) (readWords (memOf l) 0 (words n)) 1) shaped_guest rfl concludes_flipBit
    (by rintro _ rfl; exact delivers_timed)).delivers
  obtain ⟨e, time⟩ := exists_time_of_delivers (ar := fun n => guestArity (poly d n)) (fun _ => prices_guest)
    (negated d G).assemble
    (polyBd_hostBound (negated d G) (Fintype.card (Adjoin Unit)) .var (widths d).polyBd_loadCost (.poly c) (.const 0))
  refine ⟨e, fun n => ⟨fun h => (time n).2 (fun _ => all_map.2 (h.total_timed trivial 1)) (run n), ?_⟩⟩
  rintro ⟨x, rfl⟩
  have other (y : BitVec 1) : ~~~y = verdictBit Kᶜ x ↔ y = verdictBit K x := by
    rcases y.eq_zero_or_eq_one with rfl | rfl <;> by_cases x ∈ K <;>
      simp [verdictBit, show x ∈ Kᶜ ↔ x ∉ K from .rfl, *]
  rw [successProb_decisionWith, successProb_decisionWith]
  refine le_of_eq_of_le ?_ (meanUnder_le_of_refines _ _ ((time _).1 (run x.length (inputWords x))))
  simp only [meanUnder_map, readWords_input, other]

end Oracles

open Oracles

variable {k : Model} {K L : Language Bool} {p : ℕ → ℝ} {d : ℕ}

/-- Who wins on a language wins on its complement. -/
public theorem WonBy.compl (h : WonBy k p (decisionWith L d K)) : WonBy k p (decisionWith L d Kᶜ) :=
  have ⟨G, c, model, good⟩ := h
  have ⟨e, h⟩ := exists_negated (G := G) L K d c
  ⟨_, e, model.imp classical_negated, fun n x => (good n x).trans ((h n).2 x)⟩

/-- Who solves a language solves its complement. -/
public theorem SolvedBy.compl (h : SolvedBy k p (decisionWith L d K)) : SolvedBy k p (decisionWith L d Kᶜ) :=
  have ⟨G, c, model, good⟩ := h
  have ⟨e, h⟩ := exists_negated (G := G) L K d c
  ⟨_, e, model.imp classical_negated, fun n => uses_time_iff.2 ((h n).1 (good.uses n).time),
    fun n x => (good.success n x).trans ((h n).2 x)⟩

end Crypto.Complexity
