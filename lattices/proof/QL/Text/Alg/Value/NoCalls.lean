/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Spends
public import QL.Text.Alg.Semantics.Walk

/-! # Texts without calls

That a text makes no call is read off its form: `instance : NoCalls (f ..) := by walk !`. What is known of its output is
then all that the judgments with queries and prices need. -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α β σ : Type} {ans : AllowedAnswers S} {ok : S.Query → Prop} {t t' : Alg S α} {a : α}
  {P : α → Prop}

/-- The text makes no call. -/
class NoCalls (t : Alg S α) : Prop where
  asks : t.Asks ⊤ ⊥

@[text_rule] theorem Asks.none [h : NoCalls t] : Asks ans t ok := h.asks.of_top.mono nofun

@[text_lift] theorem Sure.abides [NoCalls t] (h : Sure ans t P) : Abides ans ok t P := ⟨h, .none⟩

/-- If rounds are not counted, the text costs nothing. -/
@[text_lift] theorem Sure.spends {B : Type} [CommSemiring B] {L} {p : S.Query → B} {r} [NoCalls t]
    (h : Sure ans t P) : Spends ans ok L p 0 t r P := .of_silent h.abides

namespace NoCalls

@[text_rule] instance pure : NoCalls (.pure a : Alg S α) := ⟨.pure⟩
@[text_rule] instance step [Enc α] {line} : NoCalls (.step line a : Alg S α) := ⟨.step⟩

@[text_rule] theorem bind {k : α → Alg S β} (h : NoCalls t) (h' : ∀ a, NoCalls (k a)) : NoCalls (t.bind k) :=
  ⟨h.asks.bind fun a _ => (h' a).asks⟩

@[text_rule] theorem loop {b : σ → Alg S (σ ⊕ α)} {s : σ} (h : ∀ s, NoCalls (b s)) : NoCalls (.loop b s) :=
  ⟨.loop_forall fun s => (h s).asks⟩

@[text_rule] theorem forEach {l : List β} {s : σ} {f : β → σ → Alg S σ} (h : ∀ x s, NoCalls (f x s)) :
    NoCalls (forEach l s f) := loop fun | ([], _) => pure | (x :: _, s) => (h x s).bind fun _ => pure

@[text_rule] theorem dite {c : Prop} {_ : Decidable c} {t : c → Alg S α} {t' : ¬c → Alg S α} (h : ∀ x, NoCalls (t x))
    (h' : ∀ x, NoCalls (t' x)) : NoCalls (dite c t t') := by split <;> simp_all

@[text_rule] theorem ite {c : Prop} {_ : Decidable c} (h : NoCalls t) (h' : NoCalls t') :
    NoCalls (if c then t else t') := by split <;> simp_all

/-- All calls are answered by texts without calls. -/
@[text_rule] theorem subst_of_forall {g : ∀ q, Alg S' (S.Answer q)} (h : ∀ q, NoCalls (g q)) : NoCalls (t.subst g) :=
  ⟨fun q' o => have ⟨q, _, asked⟩ := asked_subst o; (h q).asks q' asked⟩

instance compute {t : Alg noInterface α} : NoCalls (compute t : Alg S α) := subst_of_forall nofun

end NoCalls

end QL.Alg
