/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Hosted.Basic

/-! # Calls that are answered by texts that may give up -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {σ α : Type} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {t : Alg S α}
  {u : ∀ q : S.Query, Alg S' (Option (S.Answer q))}

theorem serves_attempted (hu : ∀ q, t.Asked ans q → (u q).Sure ans' fun o => ∀ a ∈ o, ans q a) :
    Serves ans t ans' (fun q _ => (u q).bind fun o => pure (o.map (·, ()))) ⊤ := by
  rintro q _ o - _ ⟨_ | a, o', rfl⟩ _ ⟨⟩
  exact ⟨hu q o _ o' a rfl, trivial⟩

theorem sure_attempted (hu : ∀ q, t.Asked ans q → (u q).Sure ans' fun o => ∀ a ∈ o, ans q a) :
    (t.attempted u).Sure ans' fun o => ∀ a ∈ o, t.Out ans a := by
  rintro _ ⟨_ | r, o, rfl⟩ _ ⟨⟩
  exact (sure_hosted (serves_attempted hu) trivial _ o r rfl).1

theorem asks_attempted :
    (t.attempted u).Asks ans' fun q' => ∃ q, t.Asked (fun q a => (u q).Out ans' (some a)) q ∧ (u q).Asked ans' q' :=
  .bind (asks_hosted (serves_attempted fun _ _ _ o _ e => e ▸ o) trivial
    fun q _ asked _ => .bind (fun _ o => ⟨q, asked, o⟩) fun _ _ => .pure) fun _ _ => .pure

theorem out_attempted {a} : (t.attempted u).Out ans' (some a) ↔ t.Out (fun q a => (u q).Out ans' (some a)) a := by
  refine ⟨fun o => sure_attempted (fun _ _ _ o _ e => e ▸ o) _ o a rfl, fun o => ⟨some (a, ()), ?_, rfl⟩⟩
  induction t with
  | pure => exact o ▸ rfl
  | note => exact ⟨(), rfl, rfl⟩
  | ask q => exact ⟨_, o, rfl⟩
  | bind t k ih ih' => exact have ⟨x, o, o'⟩ := o; ⟨_, ih o, ih' x o'⟩
  | loop b s ih => exact o.loop_rec (fun _ o => .stop ⟨_, ih _ o, rfl⟩) fun _ _ o _ => .more ⟨_, ih _ o, rfl⟩

variable {W : Type} [CompleteLattice W] [HAdd ℝ≥0∞ W W] {m : Marking W}

/-- A call is worth what its trial is worth, a failure being worth `g none`. -/
theorem wp_attempted (E : Fn S' W) (τ) (t : Alg S α) (g : Option α → W) :
    (t.attempted u).wp E τ g = t.wp (fun q f => (u q).wp E τ fun o => o.elim (g none) f) τ fun a => g (some a) :=
  (wp_hosted rfl).trans ((wp_toT_marked m (fun q f => (u q).wp E τ fun o => (o.map (·, ())).elim (g none) (f ·.1))
    _).trans (congrArg (t.wp · τ _) (funext₂ fun q _ => congrArg _ (funext fun o => by cases o <;> rfl))))

end QL.Alg
