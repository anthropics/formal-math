/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.TuringToMachine.Run

/-! # A Turing machine on the word RAM in polynomial space

A machine with low stacks halts, if at all, within the number of its configurations. -/

namespace Crypto.Complexity.TuringToMachine

open Turing Function Lang TM2
open scoped PolyBd Classical

/-- In a sequence whose entries determine their successors, each entry occurs among the first `card α`. -/
theorem exists_lt_card {α : Type} [Fintype α] {g : ℕ → α} (next : ∀ i j, g i = g j → g (i + 1) = g (j + 1)) (T : ℕ) :
    ∃ t < Fintype.card α, g t = g T := by
  induction T using Nat.strong_induction_on with | _ T ih => ?_
  by_cases small : T < Fintype.card α
  · exact ⟨T, small, rfl⟩
  obtain ⟨i, j, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (T + 1) => g i) (by simp; omega)
  wlog lt : i.1 < j.1 generalizing i j
  · exact this j i ne.symm same.symm (by have := Fin.val_ne_of_ne ne; omega)
  have later d : g (i + d) = g (j + d) := d.rec same fun _ => next _ _
  obtain ⟨t, ht, e⟩ := ih (i + (T - j)) (by omega)
  exact ⟨t, ht, by rw [e, later, Nat.add_sub_cancel' j.is_le]⟩

/-- Polynomial space on Turing machines is polynomial space, and time `2 ^ poly`, on the word RAM. -/
public theorem polySpaceExpTimeStr {f : List Bool → List Bool} (h : TM2.PolySpaceStr f) : PolySpaceExpTimeStr f := by
  obtain ⟨A, c, h⟩ := h
  let H : LenExpr := .add (.add .var (.poly c)) (.const (growth A))
  let B : LenExpr := .add (.const (controls A)) (.mul (.mul (.const 64) (.add H (.const 1))) (.const (width A)))
  refine (simulate A H B fun n => by simp only [H, LenExpr.eval]; omega).polySpaceExpTimeStr
    (B.polyBd.add (.const 2)) (fun n => by have := (B.eval n).two_pow_pos; rw [pow_add]; omega) fun x => ?_
  obtain ⟨T₀, ⟨out⟩, reached⟩ := h x
  have low t : InColumns (run A x t).stk (poly c x.length) := fun k =>
    ⟨reached _ (reaches_iff.2 ⟨t, rfl⟩) k, (inColumns_run x t k).2⟩
  have room : poly c x.length + growth A ≤ H.eval x.length + 1 :=
    le_add_right (Nat.add_le_add_right (Nat.le_add_left ..) _)
  have halt := run_of_outputs out le_rfl
  obtain ⟨T, few, early⟩ := exists_lt_card (g := fun t => encode (H.eval x.length) (run A x t)) (fun i j e => by
    have step t := den_step (Θ := noOracle) _ (low t) room
    rw [run_succ, run_succ]
    exact ITree.done.inj ((step i).symm.trans (e ▸ step j))) T₀
  have many : T ≤ controls A * 2 ^ (64 * (H.eval x.length + 1) * width A) := by
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, mul_one, ← pow_mul,
      show Fintype.card Word = 2 ^ 64 from FinEnum.card_eq_fintypeCard.symm, mul_assoc] using few.le
  have halted : run A x T = haltWith A (f x) := by
    have none : (run A x T).l = none :=
      congrArg Prod.fst ((numbering A).injective (congrArg Prod.fst (halt ▸ early)))
    rw [← iterate_next_of_halted none T₀, run, ← iterate_add_apply]
    exact run_of_halt halt (Nat.le_add_right ..)
  exact returns_simulate (fun t _ => low t) room (run_of_halt halted (many.trans ((Nat.mul_le_mul_right _
    (controls A).lt_two_pow_self.le).trans_eq (pow_add ..).symm))) ((halt ▸ low T₀).length_le.trans (by omega))

end Crypto.Complexity.TuringToMachine
