/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.While
public import Crypto.Lang.Sound
public import Crypto.Lang.Tactic

/-! # Loops that end on a condition -/

namespace Crypto.Lang

open ITree Crypto.Comp Asm

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape} (c : Cond R W) (S : Stmt Θ R W Q)

/-- The steps for one test of the condition. -/
public abbrev Cond.roundCost (E : Env) (A : Bounds) : ℕ := (c.guard E).roundCost (A.upTo c.demand.peak) c.demand.addend

public theorem Cond.roundCost_le {E A T stack anc} (hA : A.Within T stack anc) (h : c.demand.peak ≤ T) :
    c.roundCost E A ≤ (c.demand.work + .copyFree 1).steps T := by
  have := c.cost_le (E := E) hA h
  rw [roundCost, Guard.roundCost, Work.steps_add, Work.steps_copyFree]; omega

/-- The loop from a state in which it ends; `J i` holds after `i` rounds, and only the rounds made are paid for. -/
public theorem runs_while {E A C wd p r w N} {J : ℕ → W.Val → Prop} (hC : E.Models C S.stack A wd Q r w)
    (hN : EndsWithin (c.eval r) (⟦S⟧ r) N w) (start : J 0 w)
    (round : ∀ i w, J i w → c.eval r w → (⟦S⟧ r w).All fun _ => J (i + 1)) :
    ((c.guard E).while (S.code E)).Runs Θ p ⟨E.writes C S.stack W, S.hosted⟩ wd C
      (place (window C Q E.Q) (numQubits Q) wd (whileM (c.eval r) (⟦S⟧ r) N w)) fun w' D m => W.Holds E.W D w' ∧
        ∃ i ≤ N, J i w' ∧ m ≤ c.roundCost E A + i * (S.cost p E A + c.roundCost E A) := by
  rw [place, rename_whileM]
  refine (Guard.runs_while (I := fun i w D => E.Models D S.stack A wd Q r w ∧ Agree (E.writes C S.stack W) C D ∧ J i w)
    temps_le (fun _ _ _ _ ⟨h, same, inv⟩ e => ⟨h.temps e, same.trans (e.mono Env.temps_subset_writes), inv⟩)
    (fun _ _ _ h => c.decides h.1 Bounds.within_upTo Bounds.le_upTo) (fun i w D ⟨h, same, inv⟩ hc => ?_)
    (hN.rename _) ⟨hC, .refl _ C, start⟩).mono fun _ _ _ ⟨i, hi, h, steps⟩ => ⟨h.1.holdsW, i, hi, h.2.2, steps⟩
  exact ((S.realizes.runs_from hC same h.holdsW).and_all (all_rename.2 (round i w inv hc))).mono
    fun _ _ _ ⟨⟨h', same', steps⟩, inv'⟩ => ⟨⟨h', same', inv'⟩, steps⟩

namespace Stmt

variable (N : ℕ) (hN : ∀ r w, EndsWithin (c.eval r) (⟦S⟧ r) N w)

/-- Repeat `S` while `c` holds, which takes at most `N` rounds. -/
@[expose] public def «while» : Stmt Θ R W Q := prim
  { code E := (c.guard E).while (S.code E)
    den := .mk fun r => whileM (c.eval r) (⟦S⟧ r) N
    cost E A p := c.roundCost E A + N * (S.cost p E A + c.roundCost E A)
    calls p := N * S.calls p
    stack := S.stack
    hosted := S.hosted
    ancillas := S.ancillas
    avoids := fun E => by simp only [Guard.while]; split <;> simp [S.avoids_code]
    realizes := fun _ _ _ _ _ r w hC => by
      rw [Erased.out_mk]
      exact (runs_while c S (J := fun _ _ => True) hC (hN r w) trivial fun _ w _ _ => S.total r w).mono
        fun _ _ _ ⟨holds, _, few, _, steps⟩ => ⟨holds, steps.trans (by dsimp only; gcongr)⟩
    behaves := fun r w => by rw [Erased.out_mk]; exact .whileM (S.behaves r) w
    work := .cast (c.demand.work + .copyFree 1) + N • (.cast (c.demand.work + .copyFree 1) + S.work)
    peak := max c.demand.peak S.peak
    cost_le := fun E A _ T hE hA h => by
      have test := c.roundCost_le (E := E) hA (Nat.max_le.1 h).1
      rw [Nat.add_comm (S.cost ..)]
      exact Work.cast_add_le test (Work.mul_le (Work.cast_add_le test (S.cost_le hE hA (Nat.max_le.1 h).2)) _) }

@[simp, den] public theorem den_while (r : R.Val) (w : W.Val) :
    ⟦«while» c S N hN⟧ r w = whileM (c.eval r) (⟦S⟧ r) N w := by simp [«while»]

end Stmt

end Crypto.Lang
