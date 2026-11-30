/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Short.Words
public import QLStatement.Base.Tie.Guest.Clocked

/-! # The run of a program inside a text, against a text on words -/

public section

open scoped ENNReal

namespace QL.Machine

open Crypto Alg

/-- What a call on words is worth, if `z` is the value when `h` gives up. -/
@[expose] noncomputable def through {S : Interface} {ω : Type} {W : ℕ}
    (h : ∀ o, BitVec ((oracleAndCoin W).inLen o) → Alg S (Option (BitVec ((oracleAndCoin W).outLen o)))) (E : FnT S ω)
    (z : ω → ℝ≥0∞) :
    FnT bitSig ω
  | none => fun f => (h none (0 : BitVec 0)).wp E 0 (·.elim z fun a : BitVec 64 => f (bitList a))
  | some l => fun f => (h (some none) (word W l)).wp E 0 (·.elim z fun a : BitVec W => f (bitList a))

theorem good_through {S : Interface} {ω : Type} {W : ℕ} {h} {E : FnT S ω} {ans} {allowed : BitVec W → BitVec W → Prop}
    (hE : E.Good ans) (sure : ∀ q, (h (some none) q).Sure ans (∀ a ∈ ·, allowed q a)) (z) :
    (through h E z).Good (bitAns allowed) := by
  refine .of_apply ?_
  rintro (_ | l) f g c le μ <;> refine wp_le_add_apply hE ?_ μ <;> rintro (_ | a) out μ
  exacts [le_add_self, le _ (List.length_ofFn ..) μ, le_add_self, le _ ⟨a, rfl, sure _ _ out a rfl⟩ μ]

/-- The run of `P` for `T` steps is worth at most what the text `t` is worth, if the answers are allowed. -/
@[expose] def Recites (W : ℕ) (allowed : BitVec W → BitVec W → Prop) (T : ℕ) (P : Prog Names Empty) (ps : List ℕ)
    (input : List Word) (t : Alg bitSig (List Bool)) : Prop :=
  ∀ {S : Interface} {ω : Type} {h : ∀ o, BitVec ((oracleAndCoin W).inLen o) →
    Alg S (Option (BitVec ((oracleAndCoin W).outLen o)))}
    {E : FnT S ω} {ans}, E.Good ans →
    (∀ q, (h (some none) q).Sure ans (∀ a ∈ ·, allowed q a)) → ∀ g μ,
      (forSteps h W P ps input T).wp E 0 g μ ≤ t.wp (through h E (g none)) 0 (fun l => g (some (word W l))) μ

end QL.Machine
