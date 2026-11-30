/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Small

/-! # Functions that do not tell some arguments apart -/

public section

namespace QL

open Function

/-- `f` does not tell situations apart that are the `same`. -/
@[expose]
def Indifferent {ι α : Type*} (same : ι → ι → Prop) (f : ι → α) : Prop := ∀ i i', same i i' → f i = f i'

namespace Indifferent

variable {ι κ α β : Type*} {same same' : ι → ι → Prop} {key : ι → κ} {f : ι → α} {g : ι → β}

theorem mono (h : Indifferent same f) (le : ∀ i i', same' i i' → same i i') : Indifferent same' f :=
  fun i i' e => h i i' (le i i' e)

theorem comp (h : Indifferent same f) (φ : α → β) : Indifferent same fun i => φ (f i) :=
  fun i i' e => congrArg φ (h i i' e)

theorem mk (h : Indifferent same f) (h' : Indifferent same g) : Indifferent same fun i => (f i, g i) :=
  fun i i' e => Prod.ext (h i i' e) (h' i i' e)

/-- Situations over one situation, or over two that are the `same`, are not told apart. -/
theorem comap (h : Indifferent same f) (φ : κ → ι) :
    Indifferent (fun p p' => φ p = φ p' ∨ same (φ p) (φ p')) fun p => f (φ p) :=
  fun _ _ e => e.elim (congrArg f) (h _ _)

/-- What sees only the key is a function of the key. -/
theorem exists_comp [Nonempty α] (h : Indifferent (Eq on key) f) : ∃ φ : κ → α, ∀ i, f i = φ (key i) :=
  ((Function.factorsThrough_iff f).1 fun i i' => h i i').imp fun _ => congrFun

end Indifferent

end QL
