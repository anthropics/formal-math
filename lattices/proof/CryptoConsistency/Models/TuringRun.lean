/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Turing
import Crypto.Words.PolyBd

/-! # The run of a Turing machine as an iterated total function

Mathlib iterates a partial step function. Both simulations follow the total function that rests where the partial one
has no value. -/

namespace Crypto.Complexity.TM2

open Turing TM2 Function

section Rest

variable {σ : Type} {f : σ → Option σ} {a b : σ} {s T : ℕ}

/-- One step of `f`; a state without successor stays. -/
@[expose] public def rest (f : σ → Option σ) (a : σ) : σ := (f a).getD a

/-- A state without successor stays for good. -/
public theorem iterate_rest_of_none (h : f a = none) (t : ℕ) : (rest f)^[t] a = a :=
  iterate_fixed (by rw [rest, h]; rfl) t

/-- `s` steps of the partial run are `s` steps of `rest f`. -/
theorem iterate_rest_of_evals (h : (flip bind f)^[s] (some a) = some b) : (rest f)^[s] a = b := by
  induction s generalizing a with
  | zero => exact Option.some.inj h
  | succ s ih =>
    rw [iterate_succ_apply, show flip bind f (some a) = f a from rfl] at h
    cases e : f a with
    | none => rw [e, iterate_fixed (f := flip bind f) rfl s] at h; cases h
    | some a' => rw [iterate_succ_apply, rest, e]; exact ih (e ▸ h)

/-- `T` steps of `rest f` are at most `T` steps of the partial run. -/
public theorem evals_of_iterate_rest (h : (rest f)^[T] a = b) : ∃ s ≤ T, (flip bind f)^[s] (some a) = some b := by
  induction T generalizing a with
  | zero => exact ⟨0, le_rfl, congrArg some h⟩
  | succ T ih =>
    cases e : f a with
    | none => exact ⟨0, Nat.zero_le _, congrArg some ((iterate_rest_of_none e _).symm.trans h)⟩
    | some a' =>
      rw [iterate_succ_apply, rest, e] at h
      obtain ⟨s, le, evals⟩ := ih h
      exact ⟨s + 1, Nat.succ_le_succ le, (congrArg _ e).trans evals⟩

/-- A partial run that ends within `T` steps has come to rest after exactly `T` steps. -/
theorem iterate_rest_of_ends (h : (flip bind f)^[s] (some a) = some b) (last : f b = none) (le : s ≤ T) :
    (rest f)^[T] a = b := by
  rw [← Nat.sub_add_cancel le, iterate_add_apply, iterate_rest_of_evals h, iterate_rest_of_none last]

/-- The states reached are those of `rest f`. -/
public theorem reaches_iff : StateTransition.Reaches f a b ↔ ∃ t, (rest f)^[t] a = b := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ e ih => exact ih.elim fun t h => ⟨t + 1, by rw [iterate_succ_apply', h, rest, e]; rfl⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | zero => exact .refl
    | succ t ih =>
      rw [iterate_succ_apply', rest]
      cases e : f ((rest f)^[t] a)
      exacts [ih, .tail ih e]

end Rest

/-! ## Finite machines -/

public instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
public instance (tm : FinTM2) : Fintype tm.σ := tm.σFin

/-- The start, without casts. -/
public theorem initList_eq (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    initList tm l = ⟨some tm.main, tm.initialState, update (fun _ => []) tm.k₀ l⟩ := by
  simp only [initList]; congr 1; funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

variable (A : TM2ComputableAux Bool Bool)

/-- The configurations of `A`. -/
public abbrev Config : Type := Cfg A.tm.Γ A.tm.Λ A.tm.σ

/-- One step of `A`; a halted configuration stays. -/
public abbrev next : Config A → Config A := rest (step A.tm.m)

/-- The start on the input `x`. -/
public abbrev startOn (x : List Bool) : Config A := initList A.tm (x.map A.inputAlphabet.symm)

/-- The halt with the output `z`: in the initial state, all other stacks empty. -/
public abbrev haltWith (z : List Bool) : Config A := haltList A.tm (z.map A.outputAlphabet.symm)

/-- The configuration after `t` steps on the input `x`. -/
@[expose] public def run (x : List Bool) (t : ℕ) : Config A := (next A)^[t] (startOn A x)

variable {A} {x z : List Bool} {t T : ℕ}

/-- A configuration without label stays. -/
public theorem iterate_next_of_halted {c : Config A} (h : c.l = none) (t : ℕ) : (next A)^[t] c = c := by
  obtain ⟨l, v, S⟩ := c; cases h; exact iterate_rest_of_none rfl t

/-- One step more. -/
public theorem run_succ : run A x (t + 1) = next A (run A x t) := iterate_succ_apply' ..

/-- A machine that has halted stays. -/
public theorem run_of_halt (h : run A x t = haltWith A z) (le : t ≤ T) : run A x T = haltWith A z := by
  rw [← Nat.sub_add_cancel le, run, iterate_add_apply, ← run, h, iterate_next_of_halted rfl]

/-- A machine that prints `z` in time has come to its halt. -/
public theorem run_of_outputs (h : TM2OutputsInTime A.tm (x.map A.inputAlphabet.symm)
    (some (z.map A.outputAlphabet.symm)) t) (le : t ≤ T) : run A x T = haltWith A z :=
  iterate_rest_of_ends h.evals_in_steps rfl (h.steps_le_m.trans le)

/-- More steps and higher stacks may be allowed. -/
public theorem Outputs.mono {S S' : ℕ} (h : Outputs A x z t S) (time : t ≤ T) (space : S ≤ S') : Outputs A x z T S' :=
  ⟨h.halts.map fun t => ⟨t.toEvalsTo, t.steps_le_m.trans time⟩, fun cfg reach k => (h.low cfg reach k).trans space⟩

open Polynomial PolyBd in
theorem polyBd_eval (p : ℕ[X]) : PolyBd fun n => p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial k a => simpa only [eval_monomial] using (const a).mul (var.pow k)

/-- A polynomial-time machine has halted after `poly c n` steps, whatever the encoding of its input. -/
public theorem exists_exponent {α : Type} {enc : α → List Bool} {f : α → List Bool}
    (h : TM2ComputableInPolyTime enc (id : List Bool → List Bool) f) :
    ∃ c, ∀ a, run h.toTM2ComputableAux (enc a) (poly c (enc a).length) = haltWith h.toTM2ComputableAux (f a) :=
  (polyBd_eval h.time).le_poly.imp fun _ hc a => run_of_outputs (h.outputsFun a) (hc _)

end Crypto.Complexity.TM2
