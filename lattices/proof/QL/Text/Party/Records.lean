/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Text
import QL.Prob.Distance.Rules

/-! # The records of a text -/

public section

namespace QL.Cryptography.Process

variable {S : Interface} {α β : Type} {ε : ℝ}

@[simp] theorem recorded_ret (a : α) : recorded (ret a : Text S α) = ret ([], a) := rfl

@[simp] theorem recorded_draw (μ : PMF β) (k : β → Text S α) :
    recorded (draw μ k) = draw μ fun b => recorded (k b) := rfl

theorem recorded_bind (t : Text S α) (k : α → Text S β) : recorded (t.bind k) =
    t.recorded.bind fun p => (recorded (k p.2)).bind fun p' => ret (p.1 ++ p'.1, p'.2) := by
  induction t using text_induction with
  | ret => simp
  | put q k ih => exact congrArg _ (funext ih)
  | record v k ih => exact (congrArg (Process.bind · _) (ih ())).trans (by simp [recorded])
  | draw μ k ih => exact congrArg _ (funext ih)

theorem recorded_snd (t : Text S α) : (t.recorded.bind fun p => ret p.2) = t.party := by
  induction t using text_induction with
  | ret => rfl
  | put q k ih => exact congrArg _ (funext ih)
  | record v k ih => simpa [recorded, party] using ih ()
  | draw μ k ih => exact congrArg _ (funext ih)

theorem traced_eq_call (t : Text silent α) : t.traced = t.recorded.call fun q : Empty => q.elim := by
  induction t using text_induction with
  | put q => exact q.elim
  | record v k ih => simp [traced, recorded, ih, PMF.map, Function.comp_def]
  | _ => simp [traced, *]

theorem map_snd_traced (t : Text silent α) : t.traced.map Prod.snd = t.law := by
  rw [traced_eq_call, law_eq_call, ← recorded_snd, call_bind]
  rfl

theorem traced_bind (t : Text silent α) (k : α → Text silent β) :
    traced (t.bind k) = t.traced.bind fun p => (k p.2).traced.map fun q => (p.1 ++ q.1, q.2) := by
  simp only [traced_eq_call, recorded_bind, call_bind]
  rfl

/-- The recorder as a challenger: it keeps the records, the latest first. -/
private noncomputable def keep (q : (silent ⊞ markSig).Query) (l : List BinaryTree) :
    PMF ((silent ⊞ markSig).Answer q × List BinaryTree) :=
  match q with | .inr v => .pure ((), v :: l)

private theorem run_keep (t : Text silent α) (l) :
    t.run keep l = t.traced.map fun p => (p.2, p.1.reverse ++ l) := by
  induction t using text_induction generalizing l with
  | ret => simp [traced, PMF.pure_map]
  | put q => exact q.elim
  | record v k ih => simp [keep, traced, ih, PMF.map_comp, Function.comp_def]
  | draw μ k ih => simp [traced, ih, PMF.map_bind]

private theorem traced_eq (t : Text silent α) : t.traced = (t.run keep []).map fun p => (p.2.reverse, p.1) := by
  simp [run_keep, PMF.map_comp, Function.comp_def, ← Function.id_def, PMF.map_id]

theorem mem_support_traced {t : Text silent α} {p} :
    p ∈ t.traced.support ↔ t.Next ⊤ (p.1.map fun v => ⟨.inr v, ()⟩) (.inr p.2) := by
  obtain ⟨l, a⟩ := p
  induction t using text_induction generalizing l with
  | ret => simp [traced, Next]
  | put q => exact q.elim
  | record v k ih =>
    rw [traced, PMF.mem_support_map_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨l, _⟩, h, ⟨⟩⟩
      exact .inr ⟨(), _, trivial, rfl, (ih () _).1 h⟩
    · rintro (⟨-, ⟨⟩⟩ | ⟨_, _, -, e, h⟩)
      obtain ⟨w, l, rfl, e, rfl⟩ := List.map_eq_cons_iff.1 e
      cases e
      exact ⟨(l, a), (ih () _).2 h, rfl⟩
  | draw μ k ih => simp [traced, Next, ih]

protected theorem Near.traced {u t : Text Cryptography.silent α}
    (h : Near (AllowedAnswers.add (S := Cryptography.silent) ⊤ ⊤) ε u t) :
    u.traced.support ⊆ t.traced.support ∧ u.traced.totalVariation t.traced ≤ ε := by
  have top : Near ⊤ ε u t := h.anti (by rintro (⟨⟨⟩⟩ | _) _ _; trivial)
  refine ⟨fun p hp => mem_support_traced.2 (top.next _ _ (mem_support_traced.1 hp)), ?_⟩
  rw [traced_eq, traced_eq]
  exact (PMF.tv_map_le ..).trans (top.close _ keep [])

end QL.Cryptography.Process
