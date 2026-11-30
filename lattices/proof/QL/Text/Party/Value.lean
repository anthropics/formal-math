/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Records

/-! # Parties that draw nothing; the value of a text -/

public section

namespace QL.Cryptography.Process

variable {S : Interface} {α β σ : Type}

@[simp] theorem value_step [Enc α] (l) (a : α) : value (step l a) = a := rfl

@[simp] theorem value_bind (t : Text silent α) (k : α → Text silent β) : value (t.bind k) = value (k t.value) := by
  induction t using text_induction with
  | put q => exact q.elim
  | record v k ih => exact ih ()
  | _ => simp [value, *]

@[simp] theorem certain_ret (a : α) : (ret a : Process S α).Certain := trivial
@[simp] theorem certain_step [Enc α] (l) (a : α) : (step l a : Text S α).Certain := fun _ => trivial
@[simp] theorem certain_put (q : S.Query) : (put q).Certain := fun _ => trivial

theorem Certain.bind_out {t : Process S α} {k : α → Process S β} (h : t.Certain)
    (hk : ∀ a, t.CanReturn ⊤ a → (k a).Certain) :
    (t.bind k).Certain := by
  induction t with
  | ret => exact hk _ rfl
  | ask _ _ ih => exact fun a => ih a (h a) fun b o => hk b ⟨a, trivial, o⟩
  | draw => exact h

theorem Certain.bind {t : Process S α} {k : α → Process S β} (h : t.Certain) (hk : ∀ a, (k a).Certain) :
    (t.bind k).Certain := h.bind_out fun a _ => hk a

theorem Certain.foldlM {f : σ → α → Process S σ} (h : ∀ x a, (f x a).Certain) (s) (l : List α) :
    (l.foldlM f s).Certain := by
  induction l generalizing s with
  | nil => trivial
  | cons a l ih => exact (h s a).bind ih

theorem Certain.mapM {f : α → Process S β} (h : ∀ a, (f a).Certain) (l : List α) : (l.mapM f).Certain :=
  mapM_eq_foldlM f l ▸ .foldlM (fun _ a => (h a).bind fun _ => certain_ret _) ..

theorem Certain.out {t : Text silent α} (h : t.Certain) {A a} (o : t.CanReturn A a) : a = t.value := by
  induction t using text_induction with
  | ret => exact o
  | put q => exact q.elim
  | record v k ih => exact ih () (h ()) o.choose_spec.2
  | draw => exact h.elim

protected theorem Certain.traced {t : Text silent α} (h : t.Certain) : t.traced = .pure ((t.upTo []).1, t.value) := by
  induction t using text_induction with
  | ret => rfl
  | put q => exact q.elim
  | record v k ih => simp [Process.traced, upTo, value, ih () (h ()), PMF.pure_map]
  | draw => exact h.elim

theorem Certain.law {t : Text silent α} (h : t.Certain) : t.law = .pure t.value := by
  rw [← map_snd_traced, h.traced, PMF.pure_map]

/-- A text without queries that draws nothing returns its value. -/
theorem Certain.party_eq {t : Text silent α} (h : t.Certain) : t.party = ret t.value := by
  induction t using text_induction with
  | ret => rfl
  | put q => exact q.elim
  | record v k ih => exact ih () (h ())
  | draw => exact h.elim

namespace Always

variable {t : Text silent α} {a : α}

variable (h : t.Always a)
include h

protected theorem law : t.law = .pure a := h.value ▸ h.certain.law

end Always

end QL.Cryptography.Process
