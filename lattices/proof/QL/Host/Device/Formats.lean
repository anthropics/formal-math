/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Input
public import QL.Data.Basic.Prefix

/-! # The trusted formats: inputs, results, zero error, deterministic classical algorithms -/

public section

namespace QL

open Machine QL.BinaryTree

section
variable {α β : Type} [Enc α] [Enc β]

theorem Gives.begins {κ : ℕ} {input : List Crypto.Word} {x : α} (h : Gives κ input x) : Begins κ input (enc x) :=
  (bitsOf_eq x ▸ h.2 : (enc x).prefixCode <+: _)

/-- An input gives every object with the same code. -/
theorem Gives.of_enc {κ : ℕ} {input : List Crypto.Word} {x : α} {y : β} (h : Gives κ input x) (same : enc x = enc y) :
    Gives κ input y := by simpa only [Gives, bitsOf_eq, same] using h

variable {m : ℕ} {r : BitVec m} {y y' : β}

theorem Says.ne_zero (h : Says r y) : r ≠ 0 := by
  rintro rfl
  simpa using h.subset List.mem_cons_self

variable [Enc.Injective β]

theorem Says.unique (h : Says r y) (h' : Says r y') : y = y' := eq_of_marked_prefix h h'

end

section
open Crypto
variable {P : Prog Empty Empty} {C κ : ℕ}

/-- Polynomial time in the words of the machine. -/
theorem polyTime_iff : PolyTime P C ↔ P.classical ∧ ∀ κ, 1 ≤ κ → P.Uses .empty [κ] { time := (64 * κ) ^ C } := by
  have same (O R) ps T input : P.run .empty O R ps T input 0 = runsWith P ps T input O 0 :=
    congrArg (P.run .empty O · ps T input 0) (funext nofun)
  refine ⟨fun h => ⟨(h 1 le_rfl []).1, fun κ hκ => ⟨fun _ _ _ _ _ _ => le_top, fun O R input r run => ?_⟩⟩,
    fun h κ hκ input => ⟨h.1, fun O r run => ?_⟩⟩
  · have timely := (h κ hκ input).2 O r (same .. ▸ run)
    exact ⟨timely.1, timely.2, le_top, le_top, le_top⟩
  · exact ((h.2 κ hκ).halts O nofun input r ((same ..).symm ▸ run)).imp_right And.left

theorem PolyTime.classical (h : PolyTime P C) : P.classical := (polyTime_iff.1 h).1

theorem PolyTime.uses (h : PolyTime P C) (hκ : 1 ≤ κ) : P.Uses .empty [κ] { time := (64 * κ) ^ C } :=
  (polyTime_iff.1 h).2 κ hκ

end

theorem SolvesWithin.mono {α β : Type} [Enc α] [Enc β] {P : Crypto.Prog Empty Empty} {κ : ℕ} {x : α}
    {N N' : ℝ} {good good' : β → Prop} (h : SolvesWithin P κ x N good) (hN : N ≤ N') (hg : ∀ y, good y → good' y) :
    SolvesWithin P κ x N' good' := by
  intro input hx
  obtain ⟨qubits, T, m, hT, hm, halts, finds⟩ := h input hx
  have better (r : BitVec m) : (∃ y, good y ∧ Says r y) → ∃ y, good' y ∧ Says r y := .imp fun y => .imp_left (hg y)
  exact ⟨fun fuel r hr => (qubits fuel r hr).trans hN, T, m, hT.trans hN, hm.trans hN, halts, finds.mono better⟩

end QL
