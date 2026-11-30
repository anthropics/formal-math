/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Steps
import Crypto.Asm.Lift

/-! # Loops that end on a condition: their steps against the rounds that are made -/

public section

namespace Crypto.Lang

open Crypto.Comp ITree Asm

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Lang.Ctx} {Q : List Shape} {c : Cond R W} {U S : Stmt Θ R W Q}
  {N t o v a : ℕ} {φ : W.Val → ℕ}

/-- A first part `U` that establishes `I`, then a loop whose rounds keep `I` and raise `φ`: at most `φ` rounds are paid
for. -/
private theorem realizes_counted {hN} {I : R.Val → W.Val → Prop} (start : ∀ r w, (⟦U⟧ r w).All fun _ => I r)
    (counts : ∀ r w, I r w → c.eval r w → (⟦S⟧ r w).All fun _ w' => I r w' ∧ φ w < φ w') :
    let L := U.seq (.while c S N hN)
    Realizes Q L.code ⟦L⟧ L.stack L.hosted fun E A p _ _ w' =>
      U.cost p E A + c.roundCost E A + φ w' * (S.cost p E A + c.roundCost E A) := by
  intro L E A p wd C r w hC
  change (Code.seq ..).Runs _ _ _ _ _ (place _ _ _ ((⟦U⟧ r w).bind _)) _
  have first := (U.realizes.mono (le_max_left _ S.stack) (le_max_left _ S.hosted) fun _ _ _ _ _ _ => le_rfl).runs
    (p := p) hC le_rfl
  rw [place, rename_bind]
  refine .seq ((first.and_all (all_rename.2 (start r w))).mono ?_)
  rintro w' D m ⟨⟨hD, same, steps⟩, inv⟩
  have loop := runs_while c S (p := p) (J := fun i w => I r w ∧ i ≤ φ w) (hD.mono (le_max_right ..))
    (hN r w') ⟨inv, Nat.zero_le _⟩ fun i w now on => (counts r w now.1 on).mono fun _ _ next => ⟨next.1, by omega⟩
  rw [Stmt.den_while]
  refine hC.seen same ((loop.enlarge ⟨Env.writes_mono (le_max_right ..), le_max_right ..⟩).mono ?_)
  rintro w'' _ _ ⟨holds, i, -, ⟨-, rounds⟩, rest⟩
  have := Nat.mul_le_mul_right (S.cost p E A + c.roundCost E A) rounds
  exact ⟨holds, by dsimp only; omega⟩

/-- If each round raises `φ` by one and makes calls of the weight `b`, the calls pay `b` for each unit; there is a first
round. -/
private theorem count_le_weight {hN} {I : R.Val → W.Val → Prop} {q : Prices Ω Ξ} {b : ℕ} {r w es w'}
    (start : (⟦U⟧ r w).All fun _ w => I r w ∧ φ w = 0 ∧ c.eval r w)
    (counts : ∀ w, I r w → c.eval r w → (⟦S⟧ r w).All fun es w' =>
      I r w' ∧ φ w' = φ w + 1 ∧ b ≤ Trace.weight (Eff.count q) es)
    (path : (⟦U.seq (.while c S N hN)⟧ r w).Path es w') :
    0 < φ w' ∧ φ w' * b ≤ Trace.weight (Eff.count q) es := by
  obtain ⟨_, w₀, _, first, rest, rfl⟩ := path_bind.1 path
  obtain ⟨inv, zero, going⟩ := start.path first
  rw [Stmt.den_while] at rest
  have stopped : c.eval r w' = false := (hN r w₀).path rest
  rw [whileM_eq_forUntil, forUntil_const] at rest
  obtain ⟨-, begun, paid⟩ := (all_forM
    (fun _ es w => I r w ∧ (0 < φ w ∨ c.eval r w) ∧ φ w * b ≤ Trace.weight (Eff.count q) es)
    ⟨inv, .inr going, by simp [zero]⟩ fun _ es w ⟨inv, begun, paid⟩ => by
      split
      · refine (counts w inv (not_not.1 ‹_›)).mono fun _ _ ⟨inv, step, more⟩ => ⟨inv, .inl (by omega), ?_⟩
        rw [step, Nat.succ_mul, Trace.weight_append]
        omega
      · exact .done ⟨inv, begun, by simpa using paid⟩).path rest
  exact ⟨begun.resolve_right (by simp [stopped]), Trace.weight_append .. ▸ le_add_left paid⟩

/-- A call that is answered by `U` and a loop with at least one round, each of which raises `φ` by one and makes calls
of the weight `b`: these calls pay for the answer. -/
theorem Host.CoversCall.of_rounds {Ω' Ξ' : Type} {ar : Arity Ω' Ξ'} {ℓ m T₀ T a₀ o₀ b : ℕ} {E : Env}
    {A : Bounds} {H : Host ar Θ R W ℓ m Q} {hN} {q : Prices Ω Ξ} {I : R.Val → W.Val → Prop} {x y k : ℕ}
    {z : Src R W (.vec k)} {fits}
    (start : ∀ r w, (⟦U⟧ r w).All fun _ w => I r w ∧ φ w = 0 ∧ c.eval r w)
    (counts : ∀ r w, I r w → c.eval r w → (⟦S⟧ r w).All fun es w' =>
      I r w' ∧ φ w' = φ w + 1 ∧ b ≤ Trace.weight (Eff.count q) es)
    (first : U.Takes t o₀ a₀) (round : S.Takes t o a) (test : c.demand.work.ops + 1 ≤ v ∧ c.demand.peak ≤ t)
    (answer : z.Points t v) (hE : E.Q.length = Q.length) (hA : A.Within T₀ 0 0)
    (hT : T₀ + t + o₀ ≤ T ∧ T₀ + t + o ≤ T)
    (each : (a₀ + a) * copyCost T + 3 * (v * opCost T) + 31 * (o₀ + o) ≤ b) :
    H.CoversCall E A 1 0 q 0 (.code (U.seq (.while c S N hN)) z fits : Clause Θ R W Q x y) := by
  refine ⟨_, realizes_counted (φ := φ) (fun r w => (start r w).mono fun _ _ h => h.1)
    fun r w inv hc => (counts r w inv hc).mono fun _ _ h => ⟨h.1, h.2.1.ge⟩, fun r _ _ es w' path => ?_⟩
  obtain ⟨pos, rounds⟩ := count_le_weight (start r _) (counts r) path
  have result := answer.cost_le (E := E) hA (le_of_add_le_left hT.1)
  have before := first.cost_le_copies 1 hE hA hT.1
  have body := round.cost_le_copies 1 hE hA hT.2
  have few := add_le_add first.calls round.calls
  have tested : c.roundCost E A ≤ v * opCost T :=
    ((c.roundCost_le (hA.raise (by omega)) (test.2.trans (by omega))).trans (Work.steps_le _)).trans
      (Nat.mul_le_mul_right _ test.1)
  have paid {once body : ℕ} (both : once + body ≤ b) : once + φ w' * body ≤ φ w' * b :=
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans (Nat.mul_add .. ▸ Nat.mul_le_mul_left _ both)
  rw [Nat.add_mul] at each
  have all := paid (show U.cost 1 E A + c.roundCost E A + z.returnSteps E A + (S.cost 1 E A + c.roundCost E A) ≤ b by
    omega)
  simp only [Pi.zero_apply]
  omega

end Crypto.Lang
