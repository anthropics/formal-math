/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Stacks.Machine
public import ConsistencyDefs.Turing
import CryptoConsistency.Models.TuringRun

/-! # A stack machine that asks nothing of the bank is a Turing machine

Each place of the flowchart is a label of Mathlib's machine, and each round is a step. -/

namespace Crypto.Complexity.MachineToTuring

open ITree Turing Function Commands Stacks StackMachine Requests

variable {K G σ X : Type}

/-- The alphabets: input (`false`) and output (`true`) hold bits. -/
abbrev Alphabet (K G : Type) : K ⊕ Bool → Type
  | .inl _ => G
  | .inr _ => Bool

/-- Go to the label that the control gives, or halt. -/
def goOn [Inhabited X] (f : σ → Option X) : TM2.Stmt (Alphabet K G) X σ :=
  .branch (f · |>.isSome) (.goto (f · |>.getD default)) .halt

/-- A box as a statement; the reply to a request is `false`. -/
def stmt [Inhabited X] : Box (StackOp K G σ) σ (Option X) → TM2.Stmt (Alphabet K G) X σ
  | .act (.load f) x => .load f (goOn fun _ => x)
  | .act (.push k g) x => .push (.inl k) g (goOn fun _ => x)
  | .act (.pop k f) x => .pop (.inl k) f (goOn fun _ => x)
  | .act (.read f) x => .pop (.inr false) f (goOn fun _ => x)
  | .act (.write b) x => .push (.inr true) b (goOn fun _ => x)
  | .act (.ask _ _ f) x => .load (f · false) (goOn fun _ => x)
  | .goto f => goOn f

/-- All stacks of the machine. -/
def tapes (s : StackState K G σ) : (k : K ⊕ Bool) → List (Alphabet K G k)
  | .inl k => s.stk k
  | .inr false => s.inp
  | .inr true => s.out

theorem length_tapes_le {h : ℕ} {s : StackState K G σ} (low : s.HeightLe h) : ∀ k, (tapes s k).length ≤ h
  | .inl k => low.1 k
  | .inr false => low.2.1
  | .inr true => low.2.2

variable (M : StackMachine)

/-- The Turing machine. -/
noncomputable def tm : TM2ComputableAux Bool Bool where
  tm := { K := M.K ⊕ Bool, k₀ := .inr false, k₁ := .inr true, Γ := Alphabet M.K M.G, Λ := M.cmd.Pos
          main := M.cmd.start, σ := M.σ, initialState := M.first, Γk₀Fin := inferInstanceAs (Fintype Bool)
          m := fun p => @stmt _ _ _ _ ⟨M.cmd.start⟩ (M.box (some p)) }
  inputAlphabet := .refl _
  outputAlphabet := .refl _

variable {M}

/-- Its configuration for one of the stack machine. -/
def cfg (c : M.Config) : TM2.Config (tm M) := ⟨c.1, c.2.v, tapes c.2⟩

/-- A step is a round. -/
theorem next_cfg (c : M.Config) : TM2.next (tm M) (cfg c) = cfg (next c false) := by
  obtain ⟨_ | p, s⟩ := c
  · rfl
  have go (f v t) : TM2.stepAux (@goOn M.K M.G M.σ _ ⟨M.cmd.start⟩ f) v t = ⟨f v, v, t⟩ := by
    cases e : f v <;> simp [goOn, e]
  have same {t t' : (k : M.K ⊕ Bool) → List (Alphabet M.K M.G k)} (work : ∀ j, t (.inl j) = t' (.inl j))
      (inp : t (.inr false) = t' (.inr false)) (out : t (.inr true) = t' (.inr true)) : t = t' :=
    funext fun | .inl j => work j | .inr false => inp | .inr true => out
  change TM2.stepAux (@stmt _ _ _ _ ⟨_⟩ (M.box (some p))) s.v (tapes s) = cfg (silent (Box.run _ (M.box (some p)) _))
  rcases M.box (some p) with ⟨_ | k | k | _ | _ | ⟨_, ρ, _⟩, _⟩ | _ <;> simp only [stmt, TM2.stepAux, go]
  case push | pop =>
    refine congrArg (TM2.Cfg.mk _ _) (same (fun j => ?_) rfl rfl)
    by_cases e : j = k <;> simp [e, Box.run, tapes]
  case ask => cases e : ρ s.v <;> simp only [cfg, Box.run, StackOp.step, e] <;> rfl
  all_goals exact congrArg (TM2.Cfg.mk _ _) (same (fun _ => rfl) rfl rfl)

/-- A path without events is a run on the reply `false`, at low stacks. -/
theorem iterate_of_path {H t W : ℕ} {c c' : M.Config} (path : (rounds H t c W).Path [] c') :
    (TM2.next (tm M))^[t] (cfg c) = cfg c' ∧ ∀ i < t, ∀ k, (((TM2.next (tm M))^[i] (cfg c)).stk k).length ≤ H := by
  induction t generalizing c W with
  | zero => cases path; exact ⟨rfl, nofun⟩
  | succ t ih =>
    rw [rounds] at path
    split at path
    case isFalse => exact (Comp.not_path_abort path).elim
    next good =>
    obtain ⟨_, m, _, first, rest, e⟩ := path_bind.1 path
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    obtain rfl : false = m := .trans (by cases request c <;> rfl) (Dialogue.ask_of_path good.2 first []).1
    simp only [Nat.forall_lt_succ_left, iterate_succ_apply, next_cfg]
    exact ⟨(ih rest).1, length_tapes_le good.1, (ih rest).2⟩

/-- What the stack machine puts out without events, the Turing machine puts out. -/
public theorem exists_tm2 (M : StackMachine) : ∃ A : TM2ComputableAux Bool Bool,
    ∀ {x y t h}, M.Outputs x [] y t h → TM2.Outputs A x y t h := by
  refine ⟨tm M, fun {x y t h} out => ?_⟩
  have start : TM2.startOn (tm M) x = cfg (M.start x) := congrArg (TM2.Cfg.mk _ _) <| funext fun
    | .inl _ | .inr true => rfl
    | .inr false => List.map_id x
  have halt : cfg (M.final y) = TM2.haltWith (tm M) y := congrArg (TM2.Cfg.mk _ _) <| funext fun
    | .inl _ | .inr false => rfl
    | .inr true => (List.map_id y).symm
  have run T (le : t ≤ T) := start ▸ halt ▸ iterate_of_path (out T h le le_rfl)
  obtain ⟨s, hs, evals⟩ := TM2.evals_of_iterate_rest (run t le_rfl).1
  refine ⟨⟨⟨⟨s, evals⟩, hs⟩⟩, fun _ reach => ?_⟩
  obtain ⟨i, rfl⟩ := TM2.reaches_iff.1 reach
  exact (run (t + (i + 1)) (by omega)).2 i (by omega)

end Crypto.Complexity.MachineToTuring
