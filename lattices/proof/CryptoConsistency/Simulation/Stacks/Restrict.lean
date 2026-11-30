/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Stacks.Actions

/-! # A command works on finitely many stacks: those it names -/

namespace Crypto.Complexity.Stacks

open Function Commands

variable {K G σ : Type}

/-- The stacks an action works on. -/
@[expose] public def StackOp.stacks : StackOp K G σ → List K
  | .push k _ | .pop k _ => [k]
  | .ask ks .. => .ofFn ks
  | _ => []

/-- The stacks a command names. -/
@[expose] public def namedStacks (c : Cmd (StackOp K G σ) σ) : List K := c.acts.flatMap StackOp.stacks

/-- The stacks in `l` only. -/
@[expose] public def StackState.restrict (l : List K) (s : StackState K G σ) : StackState {k // k ∈ l} G σ :=
  ⟨s.v, fun k => s.stk k.1, s.inp, s.out, s.talk⟩

/-- Fewer stacks are no higher. -/
public theorem StackState.HeightLe.restrict {h : ℕ} {s : StackState K G σ} (low : s.HeightLe h) (l : List K) :
    (s.restrict l).HeightLe h :=
  ⟨fun k => low.1 k.1, low.2⟩

variable [DecidableEq K]

/-- The action on the stacks in `l`, if it works on no other; otherwise an action that does nothing. -/
@[expose] public def StackOp.restrict (l : List K) : StackOp K G σ → StackOp {k // k ∈ l} G σ
  | .load f => .load f
  | .push k g => if h : k ∈ l then .push ⟨k, h⟩ g else .load id
  | .pop k f => if h : k ∈ l then .pop ⟨k, h⟩ f else .load id
  | .read f => .read f
  | .write b => .write b
  | .ask ks ρ f => if h : ∀ j, ks j ∈ l then .ask (fun j => ⟨ks j, h j⟩) ρ f else .load id

/-- The command on the stacks in `l`. -/
@[expose] public def restrict (l : List K) (c : Cmd (StackOp K G σ) σ) : Cmd (StackOp {k // k ∈ l} G σ) σ :=
  c.bind id fun a => .act (a.restrict l)

/-- On stacks that include the named ones the run is the same. -/
public theorem exec_restrict {P : StackState K G σ → Prop} {l : List K} {P' : StackState {k // k ∈ l} G σ → Prop}
    {c : Cmd (StackOp K G σ) σ} {s s' : StackState K G σ} {m : ℕ} (h : Exec pushPop P c s s' m)
    (named : namedStacks c ⊆ l) (hP : ∀ s, P s → P' (s.restrict l)) :
    Exec pushPop P' (restrict l c) (s.restrict l) (s'.restrict l) m := by
  obtain ⟨_, run, rfl⟩ := h.bind (M' := pushPop) (P' := P') (π := id) (f := fun a => .act (a.restrict l)) (k := 0)
    (R := fun s t => t = s.restrict l) (fun e => by rw [e]; rfl) (fun a ha s _ hs e => by
      subst e
      refine ⟨_, .act (hP s hs), ?_⟩
      have mem k (hk : k ∈ a.stacks) : k ∈ l := named (List.mem_flatMap.2 ⟨a, ha, hk⟩)
      cases a with
      | push k | pop k =>
        simp [StackOp.restrict, mem k (.head _), StackState.restrict, funext_iff, update_apply, Subtype.ext_iff]
      | ask ks => rw [StackOp.restrict, dite_eq_left fun j => mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)]; rfl
      | _ => rfl) rfl
  exact run

end Crypto.Complexity.Stacks
