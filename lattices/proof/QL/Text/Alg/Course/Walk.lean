/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Value.Compute
public import QL.Text.Alg.Loops.Repeat
public import QL.Text.Alg.Course.Meets
public import QL.Text.Alg.Course.Yields
import QL.Tree.Sets
import Mathlib.Data.Set.PowersetCard
import Mathlib.Algebra.Order.Floor.Semifield

/-! # The rules of `walk` for loops, counts and values

Queries: loops are entered without an invariant. Counts: the numbers in `Costs` and `Meets` are budgets, from which each
call takes its counts; what remains are the hypotheses of the facts, the property of the output in each branch, and
inequalities on counts. -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α β : Type} {ans : AllowedAnswers S} {ok : S.Query → Prop} {t t' : Alg S α}
  {k : α → Alg S β} {c e c' e' τ : ℕ} {P : α → Prop} {R : β → Prop} {p p' : S.Query → ℕ} {test : Prop}
  {_ : Decidable test}

attribute [text_rule] Asks.forEach_of_forall Asks.mapA Asks.collect Asks.tab Asks.firstSome Asks.tries
  Asks.whether Sure.whether Sure.compute
  Abides.whether
attribute [text_unfold] andThen
attribute [text_lift] Spends.toAbides Meets.toAbides Yields.toCosts Meets.of_top
attribute [text_mono] Meets.mono
attribute [text_simp] Pi.one_apply Pi.zero_apply

/-! ## `inr` moves inward -/

section
variable {l : List ℕ} {a : α}

@[text_form] theorem inr_step [Enc α] : (.step l a : Alg S α).inr (S := S') = .step l a := rfl
@[text_form] theorem inr_bind : (t.bind k).inr (S := S') = t.inr.bind fun a => (k a).inr := rfl

end

/-! ## Costs -/

namespace Spends

variable {B : Type} [CommSemiring B] {L : Laws S} {p : S.Query → B} {τ r r' : B}

attribute [text_rule] pure step call

/-- The first part takes its cost from the budget. -/
@[text_rule] theorem spend [PartialOrder B] [CanonicallyOrderedAdd B] [IsOrderedRing B] [Sub B] [OrderedSub B]
    (h : Spends ans ok L p τ t r' P) (h' : ∀ a, P a → Spends ans ok L p τ (k a) (r - r') R) (le : r' ≤ r) :
    Spends ans ok L p τ (.bind t k) r R := add_tsub_cancel_of_le le ▸ h.bind h'

@[text_rule] theorem ite_bind (h : test → Spends ans ok L p τ (.bind t k) r R)
    (h' : ¬test → Spends ans ok L p τ (.bind t' k) r R) :
    Spends ans ok L p τ (.bind (if test then t else t') k) r R := by split <;> simp_all

end Spends

attribute [counted] Spends.spend Spends.ite_bind

namespace Meets

attribute [text_rule] pure step inl inr whether ite spend step_bind assoc pure_bind ite_bind

@[text_rule] theorem priced_call {q : S.Query} (hq : ok q) : Meets ans ok (.ask q) (p q) (p' q) (ans q) p p' := query hq

end Meets

/-! ## Values -/

attribute [text_mono] Plain.congr
attribute [text_rule] Plain.pure Plain.step Plain.bind Always.pure Always.step Always.bind Always.mapA
attribute [text_lift] Plain.toAlways

variable {a a' : α}

@[text_rule] theorem Always.ite (h : test → Always t a) (h' : ¬test → Always t' a') :
    Always (if test then t else t') (if test then a else a') := by split <;> simp_all

@[text_rule] theorem Always.biUnion [Enc α] [DecidableEq β] {s : Finset α} {f : α → Alg S (Finset β)}
    {g : α → Finset β} (h : ∀ x, Always (f x) (g x)) : Always (unionOver (elems s) f) (s.biUnion g) := by
  refine (mapA h).map (Finset.ext fun y => ?_)
  have mem (l : List α) : y ∈ (l.map g).foldr (· ∪ ·) ∅ ↔ ∃ x ∈ l, y ∈ g x := by induction l <;> simp_all
  simp [mem]

end QL.Alg
