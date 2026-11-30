/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Tape

/-! # Outputs, queries and counts of texts; texts whose queries are answered -/

public section

namespace QL.Cryptography.Process

variable {S S' S'' : Interface} {α β : Type}

/-! ## Outputs and queries -/

section
variable {ans : AllowedAnswers S} {l : List ℕ} {a b : α} {q : (S ⊞ markSig).Query}

@[simp] theorem out_step [Enc α] : (step l a : Text S α).CanReturn (ans.add ⊤) b ↔ b = a :=
  ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨(), trivial, e⟩⟩

/-- For any answers of the recorder. -/
theorem eq_of_out_step [Enc α] {A : AllowedAnswers (S ⊞ markSig)} (h : (step l a : Text S α).CanReturn A b) : b = a :=
  h.choose_spec.2

@[simp] theorem out_put {A : AllowedAnswers (S ⊞ markSig)} {x : S.Query} {y} : (put x).CanReturn A y ↔ A (.inl x) y :=
  out_query (S := S ⊞ markSig)

@[simp] theorem not_asked_step [Enc α] {A : AllowedAnswers (S ⊞ markSig)} {x : S.Query} :
    ¬(step l a : Text S α).Asked A (.inl x) := by
  simp [step, Asked]

@[simp] theorem not_asked_sample [Enc α] {A : AllowedAnswers (S ⊞ markSig)} {μ : PMF α} {x : S.Query} :
    ¬(sample l μ : Text S α).Asked A (.inl x) := fun ⟨_, _, o⟩ => not_asked_step o

@[simp] theorem asked_put {A : AllowedAnswers (S ⊞ markSig)} {x : S.Query} : (put x).Asked A q ↔ q = .inl x :=
  asked_query (S := S ⊞ markSig)

@[simp] theorem not_asked_inside {A : AllowedAnswers (S ⊞ markSig)} {t : Text silent α} {x : S.Query} :
    ¬(t.inside : Text S α).Asked A (.inl x) := by
  induction t using text_induction with
  | ret => exact id
  | put q => exact q.elim
  | record v k ih => exact fun o => ih _ (o.resolve_left nofun).choose_spec.2
  | draw μ k ih => exact fun ⟨b, _, o⟩ => ih b o

end

/-! ## Queries answered by texts -/

section
variable (h : ∀ q, Text S' (S.Answer q))

@[simp] theorem answered_ret (a : α) : answered h (ret a) = ret a := rfl
@[simp] theorem answered_step [Enc α] (l) (a : α) : answered h (step l a) = step l a := rfl
@[simp] theorem answered_put (q : S.Query) : answered h (put q) = h q := bind_ret _

@[simp] theorem answered_draw (μ : PMF β) (k : β → Text S α) :
    answered h (draw μ k) = draw μ fun b => answered h (k b) := rfl

@[simp] theorem answered_bind (t : Text S α) (k : α → Text S β) :
    answered h (t.bind k) = (answered h t).bind fun a => answered h (k a) := subst_bind ..

@[simp] theorem answered_mapM (f : α → Text S β) (l : List α) :
    answered h (l.mapM f) = l.mapM fun a => answered h (f a) := (hom_subst _).mapM ..

theorem answered_answered (g : ∀ q, Text S'' (S'.Answer q)) (t : Text S α) :
    answered g (answered h t) = answered (fun q => answered g (h q)) t :=
  (subst_subst ..).trans (congrArg (t.subst ·) (funext fun | .inl _ | .inr _ => rfl))

end

theorem Certain.party_inside {t : Text silent α} (h : t.Certain) : party (t.inside : Text S α) = ret t.value := by
  rw [Process.inside, party_answered, h.party_eq, Process.subst]

end QL.Cryptography.Process
