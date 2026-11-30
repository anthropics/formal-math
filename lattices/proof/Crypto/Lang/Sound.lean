/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Sound.Qubits
public import Crypto.Lang.Sound.Statements
public import Crypto.Lang.Behaves
public import Crypto.Lang.Ops

/-! # The compiler is correct -/

namespace Crypto.Lang

open Asm
open Bounds (within_upTo le_upTo)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape}

namespace Stmt

theorem code_of_isSkip (S : Stmt Θ R W Q) (h : S.isSkip) (E : Env) : S.code E = .skip := by
  cases S <;> first | rfl | cases h

/-- The code of a statement realizes its meaning within its static bounds. -/
public theorem realizes (S : Stmt Θ R W Q) :
    Realizes Q S.code ⟦S⟧ S.stack S.hosted fun E A p _ _ _ => S.cost p E A := by
  induction S with
  | skip => exact .skip
  | seq _ _ ih ih' =>
    exact (ih.mono (le_max_left ..) (le_max_left ..) fun _ _ _ _ _ _ => le_rfl).seq
      (ih'.mono (le_max_right ..) (le_max_right ..) fun _ _ _ _ _ _ => le_rfl) fun _ _ _ _ _ _ _ => le_rfl
  | set p e => exact .set p e
  | ite c _ _ ih ih' =>
    exact .ite c (ih.mono (le_max_left ..) (le_max_left ..) fun _ _ _ _ _ _ => le_rfl)
      (ih'.mono (le_max_right ..) (le_max_right ..) fun _ _ _ _ _ _ => le_rfl) (code_of_isSkip _) (code_of_isSkip _)
      fun _ _ _ _ _ _ => le_rfl
  | @narrow _ _ _ _ k z s t ih ih' =>
    refine .choose _ (code_of_isSkip _) (code_of_isSkip _) (B := fun E A p _ _ _ => s.cost p E A)
      (B' := fun E A p _ _ _ => t.cost p E A) (fun E A p wd C r w hC => ?_) fun _ _ _ _ _ _ => le_rfl
    rw [den_narrow, show (belowCond z).eval r w = decide (r.1.1 < k) by simp [belowCond, (z.ok r w).2]]
    split <;> simp only [decide_true, decide_false, Bool.cond_true, Bool.cond_false, *]
    exacts [ih.mono (le_max_left ..) (le_max_left ..) (fun _ _ _ _ _ _ => le_rfl) E A p wd C _ w (hC.narrow _),
      ih'.mono (le_max_right ..) (le_max_right ..) (fun _ _ _ _ _ _ => le_rfl) E A p wd C r w hC]
  | letR e _ ih => exact ih.letR e fun _ _ _ _ _ _ => le_rfl
  | letW e _ ih => exact ih.letW e fun _ _ _ _ _ _ => le_rfl
  | invoke σ h _ ih => exact ih.invoke σ h fun _ _ _ _ _ _ => le_rfl
  | each z σ h s stop ih =>
    obtain _ | t := stop
    · exact (ih.each z σ h).mono le_rfl le_rfl fun _ _ _ _ _ _ => (Nat.add_zero _).ge
    · exact (ih.eachUntil z σ h (t := (t.eval · ·)) (fun _ _ _ _ _ _ h => t.decides h within_upTo le_upTo)
        fun _ _ _ _ => le_rfl).mono le_rfl le_rfl
        fun _ _ _ _ _ _ => by simp only [cost, Option.elim, Slots.loopCost, Nat.mul_add]; omega
  | call o p => exact .call o p _ _ _ _
  | gate g q h => exact .gate g q h
  | qcall o q h pos => exact .qcall o q h pos
  | measure p q => exact .measure p q
  | fresh s z pos _ _ ih => exact ih.fresh s z pos fun _ _ _ _ _ _ => le_rfl
  | prim P => exact P.realizes

end Stmt

end Crypto.Lang
