/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Calls
public import QL.Machine.Runs.Partial

/-! # A bound for the value of a run up to the worst good end, also as a guest -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Store Control)
open scoped ENNReal

variable {Ω ω : Type} {P : Prog Ω Empty} {ps : List ℕ} {input : List Word} {m : ℕ}

/-- If calls are worth what `E` says and a step `τ`, the run from the state `μ` is worth at most `B` and the worst good
end. -/
@[expose] def Bounded (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (good : BitVec m → ω → Prop)
    (Θ : QSig Ω Empty) (E : FnT (callSig Θ) ω) (τ : ℝ≥0∞) (μ : ω) (B : ℝ≥0∞) : Prop :=
  ∀ n (X : Store → ω → ℝ≥0∞) c, (∀ (D : Store) μ, good (D.result m) μ → X D μ ≤ c) →
    val (byCalls E) (ptree Θ 0 n (.root P 0 id 0 (.start ps input))) (payOn ⊤ τ X) μ ≤ B + c

/-- The same for the run as a guest. -/
theorem Bounded.guest {good : BitVec m → ω → Prop} {Θ : QSig Ω Empty} {E : FnT (callSig Θ) ω} {τ B : ℝ≥0∞} {μ}
    (h : Bounded P ps input good Θ E τ μ B) (n : ℕ) {X : Store → ω → ℝ≥0∞} {c}
    (le : ∀ (D : Store) μ, good (D.result m) μ → X D μ ≤ c) :
    val (byCalls E) (ptree Θ 0 n (.root P 0 id 0 (Store.start ps input).forget)) (payOn ⊤ τ X) μ ≤ B + c := by
  refine le_trans (le_of_eq ?_) (h n (fun D => X D.forget) c fun D => le D.forget)
  have same := ((Control.cut_forget (Θ := Θ) (c := .root P 0 id 0 (.start ps input)) 0 n).mono
    (R' := fun l l' => payOn ⊤ τ X (seenOf l) = payOn ⊤ τ (fun D => X D.forget) (seenOf l')) ?_).map_eq
  · simpa only [ptree, val_map] using! congrArg (val (byCalls E) · id μ) same
  rintro ⟨_, _⟩ ⟨d, _⟩ ⟨rfl, steps, -⟩
  by_cases final : d.Final <;> ext <;> simp_all [payOn, seenOf, Control.final_forget, Control.forget_C]

end QL.Tape
