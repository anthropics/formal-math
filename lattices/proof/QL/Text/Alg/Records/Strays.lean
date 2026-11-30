/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Records.Shown
public import QL.Text.Alg.Records.Events
public import QLStatement.Base.Tie.Run.Strays

/-! # Calls whose answers are allowed; executions of a text up to the first answer that is not -/

public section

open scoped ENNReal

namespace QL.Display

variable {S : Interface} {E : Type} {ans : AllowedAnswers S}

theorem answers_within (D : Display S E) : (D.within ans).Answers ans := fun _ _ _ h => h.2 _ rfl

theorem Closed.within {D : Display S E} (h : D.Closed) : (D.within ans).Closed :=
  ⟨fun q => ⟨⟨(h.call q).start, nofun⟩, fun run => ⟨(h.call q).whole run.1, nofun⟩⟩, h.note, h.records⟩

end QL.Display

namespace QL

open Alg

variable {S : Interface} {E α : Type} {D : Display S E} {t : Alg S α} {l : List E} {ans : AllowedAnswers S}
  {on : List E → Prop} {bad : S.Query → List E → Prop}

/-- The call at which the execution strays. -/
theorem Alg.Strays.exists_call (h : t.Strays D ans bad l) :
    ∃ l₁ l₂ q, l = l₁ ++ l₂ ∧ t.Asked ans q ∧ bad q l₂ := by
  induction t generalizing l with
  | pure | note => exact h.elim
  | ask q => exact ⟨[], l, q, rfl, rfl, h⟩
  | bind t k ih ih' =>
    obtain h | ⟨l₀, b, l, first, h, rfl⟩ := h
    · exact have ⟨l₁, l₂, q, e, o, rest⟩ := ih h; ⟨l₁, l₂, q, e, .inl o, rest⟩
    · obtain ⟨l₁, l₂, q, rfl, o, rest⟩ := ih' b h
      exact ⟨l₀ ++ l₁, l₂, q, by simp, .inr ⟨b, first.out (Display.answers_within _), o⟩, rest⟩
  | loop b s ih =>
    induction h with
    | here h => exact have ⟨l₁, l₂, q, e, o, rest⟩ := ih _ h; ⟨l₁, l₂, q, e, ⟨_, .refl, o⟩, rest⟩
    | more round _ rest =>
      obtain ⟨l₁, l₂, q, rfl, ⟨s, reach, o⟩, rest⟩ := rest
      exact ⟨_, l₂, q, (List.append_assoc ..).symm, ⟨s, reach.head (round.out (Display.answers_within _)), o⟩, rest⟩

variable (D ans bad on) in
/-- The calls, along events that are `on`; nothing is claimed if `bad` events may be seen there. -/
@[expose] noncomputable def Display.along : FnT S (List E) := fun q f μ =>
  ⨅ _ : on μ ∧ ∀ l, bad q l → ¬on (μ ++ l),
    ⨆ (a) (l) (_ : ans q a ∧ D.call q l (some a) ∧ on (μ ++ l)), f a (μ ++ l)

theorem Display.good_along : (D.along ans on bad).Good ans := .of_apply fun q f g c h μ => by
  simp only [along, ENNReal.add_iInf]
  exact iInf_mono fun _ => iSup₂_le fun a l => iSup_le fun o => (h a o.1 _).trans
    (add_le_add_right (le_iSup₂_of_le a l (le_iSup_of_le (f := fun _ => _) o le_rfl)) _)

/-- If `t` does not stray along events that are `on`, and `f` vanishes at the ends, the value is zero. -/
theorem Display.Closed.wp_along (hD : D.Closed) (notes : ∀ μ v l, on μ → D.note v l (some ()) → on (μ ++ l)) {μ}
    {f : α → List E → ℝ≥0∞} (start : on μ) (keeps : ∀ l, t.Strays D ans bad l → ¬on (μ ++ l))
    (whole : ∀ l a, t.Shown (D.within ans) l (some a) → on (μ ++ l) → f a (μ ++ l) = 0) :
    @Alg.wp _ _ _ _ (hD.marking ⊤) (D.along ans on bad) 0 _ t f μ = 0 := by
  let _ := hD.marking ⊤
  induction t generalizing μ with
  | pure a => simpa using whole [] a ⟨rfl, by simp⟩ (by simpa)
  | ask q =>
    refine le_zero_iff.1 (iInf_le_of_le ⟨start, keeps⟩ ?_)
    exact iSup₂_le fun a l => iSup_le fun o => (whole l a ⟨o.2.1, fun _ e => Option.some.inj e ▸ o.1⟩ o.2.2).le
  | note v =>
    refine le_zero_iff.1 (iSup₂_le fun _ l => iSup_le fun o => ?_)
    exact (add_eq_zero.2 ⟨fine_eq_zero.2 trivial, whole l () o.2 (notes μ v l start o.2)⟩).le
  | bind t k ih ih' =>
    refine ih start (fun l h => keeps l (.inl h)) fun l a h now => ih' a now (fun l' h' => ?_) fun l' b h' => ?_ <;>
      rw [List.append_assoc]
    exacts [keeps _ (.inr ⟨l, a, l', h, h', rfl⟩), whole _ b (h.bind h')]
  | loop b s ih =>
    let Safe s μ := on μ ∧ (∀ l, (loop b s).Strays D ans bad l → ¬on (μ ++ l)) ∧
      ∀ l a, (loop b s).Shown (D.within ans) l (some a) → on (μ ++ l) → f a (μ ++ l) = 0
    refine le_zero_iff.1 ((wp_loop_le_apply (fun s μ => fine (Safe s μ)) (fun s μ => ?_) s μ).trans_eq
      (fine_eq_zero.2 ⟨start, keeps, whole⟩))
    by_cases safe : Safe s μ
    · refine (zero_add _).trans_le (Eq.trans_le (ih s safe.1 (fun l h => safe.2.1 l (.here h)) ?_) zero_le)
      rintro l (s' | a) h now
      · refine fine_eq_zero.2 ⟨now, fun l' h' => ?_, fun l' a h' => ?_⟩ <;> rw [List.append_assoc]
        exacts [safe.2.1 _ (.more h h'), safe.2.2 _ a (h.more h')]
      · exact safe.2.2 l a h.last now
    · exact le_top.trans (fine_of_not safe).ge

end QL
