/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Rules.Local

/-! # The rules for printed lines -/

public section

namespace QL.Local

/-- Texts with printed lines: the line `l` gives the value `a`, and `k a` follows. -/
class Lines (X : Sort*) where
  line {α : Type} [Enc α] (l : List ℕ) (a : α) (k : α → X) : X

/-- The value of a line is computed once and kept. -/
abbrev StepLet {Λ : Type} {T : Λ → Sort*} [∀ i, Lines (T i)] (J : Judgment T) : Prop :=
  ∀ ⦃Δ φ⦄ ⦃α : Δ.ι → Type⦄ [∀ j, Enc (α j)] ⦃l⦄ ⦃a : ∀ j, α j⦄ ⦃k : ∀ j, α j → T (φ j)⦄, Poly Δ a →
    J (Δ.ext α fun j x => x = a j) (fun p => φ p.1) (fun p => k p.1 p.2.1) → J Δ φ fun j => Lines.line l (a j) (k j)

variable {Γ : Ctx} {T : Γ.ι → Sort*} {J : Judgment T} [∀ i, Lines (T i)] (hlet : StepLet J) (hle : Le J)
  (hcond : Cond J) {α : Γ.ι → Type} [∀ i, Enc (α i)] {R : Γ.ι → Prop} {line : List ℕ} {a : ∀ i, α i}
  {k : ∀ i, α i → T i} {t t' : ∀ i, T i}
include hlet

/-- The rest is given for the value `a` itself; the fact that `a` is computed reads the record. -/
theorem step_share (ha : Poly Γ a)
    (hk : ∀ {P}, Poly (Γ.ext α P) (fun p => a p.1) → J (Γ.ext α P) (fun p => p.1) fun p => k p.1 (a p.1)) :
    J Γ (fun i => i) fun i => Lines.line line (a i) (k i) := hlet ha (at_value hk)

include hle

/-- Only the property `P` of the value is kept. -/
theorem step_sure (P : ∀ i, α i → Prop) (ha : Poly Γ a) (hP : ∀ i, P i (a i))
    (hk : J (Γ.ext α P) (fun p => p.1) fun p => k p.1 p.2.1) : J Γ (fun i => i) fun i => Lines.line line (a i) (k i) :=
  hlet ha (feed hle hk Ctx.Le.refl.ext .var fun p => p.2.2 ▸ hP p.1)

/-- The value is computed again wherever `k` reads it: for variables and values that are read off. -/
theorem step_bind (ha : Poly Γ a) (hk : J Γ (fun i => i) fun i => k i (a i)) :
    J Γ (fun i => i) fun i => Lines.line line (a i) (k i) := step_share hlet ha fun _ => weaken hle hk

include hcond

/-- The outcome of a test decides how the text goes on. -/
theorem step_test [∀ i, Decidable (R i)] (hR : Poly Γ R) (ht : J (Γ.sub R) (fun p => p.1) fun p => t p.1)
    (ht' : J (Γ.sub fun i => ¬R i) (fun p => p.1) fun p => t' p.1) :
    J Γ (fun i => i) fun i => Lines.line line (decide (R i)) fun b => if b then t i else t' i :=
  step_share hlet hR.decide fun known => ite (hcond.along Sigma.fst) known.eq_true
    (feedSub hle ht Ctx.Le.refl.ext.sub fun p => of_decide_eq_true p.2)
    (feedSub hle ht' Ctx.Le.refl.ext.sub fun p => mt decide_eq_true p.2)

/-- The outcome of a search decides how the text goes on. -/
theorem step_option {a : ∀ i, Option (α i)} {k : ∀ i, Option (α i) → T i} (ha : Poly Γ a)
    (none : J (Γ.sub fun i => a i = none) (fun p => p.1) fun p => k p.1 none)
    (some : J (Γ.ext α fun i x => a i = some x) (fun p => p.1) fun p => k p.1 (some p.2.1)) :
    J Γ (fun i => i) fun i => Lines.line line (a i) (k i) :=
  step_share hlet ha fun known => optionSplit (Γ := Γ.ext ..) (hle.along Sigma.fst) (hcond.along Sigma.fst)
    (F := fun p => k p.1) known
    (feedSub hle (t := fun i => k i .none) none Ctx.Le.refl.ext.sub fun p => p.2)
    (feed hle (f := fun i x => k i (.some x)) some Ctx.Le.refl.ext.ext .var fun p => p.2.2)

attribute [local_rule] step_share step_sure step_bind step_test step_option

end QL.Local
