/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Compose
public import Crypto.Comp.Refines
public import Crypto.World.Value
import Crypto.World.Refines

/-! # The mean of a function at the result of a computation whose names are answered by a handler -/

namespace Crypto.Comp

open ITree Quantum

variable {Ω Ξ α β σ : Type} {Θ : QSig Ω Ξ} (H : Handler Θ world σ) (s : σ) {t t' : Comp Θ α}

/-- The mean of `f` at the result of `t`, started on no qubit, when `H` answers its names from the state `s` on. -/
@[expose] public noncomputable def meanUnder (t : Comp Θ α) (f : α → ℝ) : ℝ :=
  val ((simulate H 0 t s).map fun r => f r.1) (Ket.zero 0)

/-- The mean after a map. -/
@[simp] public theorem meanUnder_map (g : α → β) (f : β → ℝ) :
    meanUnder H s (t.map g) f = meanUnder H s t fun a => f (g a) := by
  simp [meanUnder]

/-- The mean without effects. -/
@[simp] public theorem meanUnder_done (a : α) (f : α → ℝ) : meanUnder H s (.done a) f = f a := by
  simp [meanUnder, nsq_pi_single]

/-- A refinement is worth at most what it refines. -/
public theorem meanUnder_le_of_refines (h : Refines Eq t t') {f : α → ℝ} (pos : ∀ a, 0 ≤ f a := by intros; positivity) :
    meanUnder H s t f ≤ meanUnder H s t' f :=
  h.val_simulate_le H 0 s pos (fun _ _ e => e ▸ le_rfl) _

/-- Answers by computations that `H` answers in turn. -/
public theorem meanUnder_simulate {Ω' Ξ' τ : Type} {Θ' : QSig Ω' Ξ'} {A : Handler Θ' Θ τ} (own : A.own = 0)
    (scope : A.Scoped) {t : Comp Θ' α} (ht : Scoped 0 t) (a : τ) (f : α → ℝ) :
    meanUnder H s ((simulate A 0 t a).map (·.1)) f = meanUnder (A.comp H) (a, s) t f := by
  have nested := simulate_simulate H scope ht a s
  rw [own] at nested
  rw [meanUnder_map, meanUnder, nested, map_map, meanUnder]

variable {H} in
/-- A total computation has weight one, if all answers are total. -/
public theorem meanUnder_one (call : ∀ o q s, (H.call o q s).Total) (qcall : ∀ o s, (H.qcall o s).Total)
    (total : t.Total) (silent : H.Silent := by exact fun _ _ => rfl) : meanUnder H s t (fun _ => 1) = 1 :=
  (val_one (all_simulate (I := fun _ => True) (fun o q s _ => call o q s) (fun o s _ => qcall o s) total 0
    trivial fun o s _ => silent o s ▸ .done trivial).total _).trans (nsq_pi_single ..)

end Crypto.Comp
