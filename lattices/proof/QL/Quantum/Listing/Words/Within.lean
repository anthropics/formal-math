/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Scripts
import QL.Quantum.Listing.Trusted.Given
public import QL.Ket.Distance.Operator
public import QL.Poly.Core.Poly
public import QLStatement.Base.Model.Lawful

/-! # Words that are close to gates, and templates that are translated word by word -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Common

variable {G₀ G : Type} [Gates G₀] [Gates G] [Gates.Matrices G₀] [Gates.Matrices G] {k n : ℕ} {ε : ℝ}
  {l₀ : List (Placed n G₀)} {l : List (Placed n G)}

/-- The distance is the operator norm. -/
theorem Placed.within_iff : Within ε l₀ l ↔ NearUpToPhase ε (circuitOperator l) (circuitOperator l₀) := by
  refine exists_congr fun z => and_congr_right fun _ => ⟨fun h => (norm_le_iff_knorm ?_).2 fun ψ => ?_, fun h ψ => ?_⟩
  · simpa using (Real.sqrt_nonneg _).trans ((h (ket 0)).trans_eq (congrArg (ε * √·) (nsq_ket 0)))
  · simpa only [sub_mulVec, smul_mulVec] using! h ψ
  · simpa only [sub_mulVec, smul_mulVec] using! knorm_le_of_norm_le h ψ

namespace Placed.Within

/-- Gates on some qubits among others. -/
theorem move {l₀ : List (Placed k G₀)} {l : List (Placed k G)} (h : Within ε l₀ l) {q : Fin k → Fin n}
    (hq : q.Injective) : Within ε (l₀.map (·.move hq)) (l.map (·.move hq)) := by
  simpa only [within_iff, circuitOp_move, onQubits_eq_lift hq] using (within_iff.1 h).lift _

end Placed.Within

namespace Common.Template.Translates

variable {G' : Type} [Gates G'] [Gates.Matrices G'] {w r : ℕ}
  {l₀ s₀ : List (Step w r Crypto.Gate)} {l s : List (Step w r G')} {ε' : ℝ}

theorem mono (h : Translates ε l₀ l) (le : ε ≤ ε') : Translates ε' l₀ l := by
  induction h generalizing ε' with
  | nil pos => exact .nil (pos.trans le)
  | word near _ ih => exact add_sub_cancel _ ε' ▸ .word near (ih (le_sub_iff_add_le'.2 le))
  | call _ ih => exact .call (ih le)
  | zero _ ih => exact .zero (ih le)
  | swap _ ih => exact .swap (ih le)

theorem append (h : Translates ε l₀ l) (h' : Translates ε' s₀ s) : Translates (ε + ε') (l₀ ++ s₀) (l ++ s) := by
  induction h with
  | nil pos => exact h'.mono (le_add_of_nonneg_left pos)
  | word near _ ih => exact add_assoc _ _ ε' ▸ List.append_assoc .. ▸ .word near ih
  | call _ ih => exact .call ih
  | zero _ ih => exact .zero ih
  | swap _ ih => exact .swap ih

theorem flatMap {X : Type} {f₀ : X → List (Step w r Crypto.Gate)} {f : X → List (Step w r G')} {L : List X}
    (h : ∀ x ∈ L, Translates ε (f₀ x) (f x)) : Translates (L.length * ε) (L.flatMap f₀) (L.flatMap f) := by
  induction L with
  | nil => exact .nil (by simp)
  | cons x L ih => exact ((h x (.head _)).append (ih fun y hy => h y (.tail _ hy))).mono (by simp [add_mul, add_comm])

theorem parts {X Y₀ Y : Type} {p₀ : X → List Y₀} {p : X → List Y} {f₀ : Y₀ → List (Step w r Crypto.Gate)}
    {f : Y → List (Step w r G')} {L : List X} (h : ∀ x ∈ L, Translates ε ((p₀ x).flatMap f₀) ((p x).flatMap f)) :
    Translates (L.length * ε) ((L.flatMap p₀).flatMap f₀) ((L.flatMap p).flatMap f) := by
  simpa only [List.flatMap_assoc] using flatMap h

end Common.Template.Translates

end QL
