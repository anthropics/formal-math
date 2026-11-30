/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Wp

/-! # What the executions of a text show, as a value

The state of the oracles is the list of the events so far. An execution has the value `0` as long as the list passes a
test after each call and each record. -/

public section

open scoped ENNReal

namespace QL

open Alg

variable {S : Interface} {E α : Type} {D : Display S E} {t : Alg S α} {l : List E} {a : α} {ans : AllowedAnswers S}

/-- An execution that has not begun, and one that is complete, are initial parts of executions. -/
structure Behavior.Closed (B : Behavior E α) : Prop where
  start : B [] none
  whole : ∀ {l a}, B l (some a) → B l none

/-- The calls and the records are of this kind. -/
structure Display.Closed (D : Display S E) : Prop where
  call : ∀ q, (D.call q).Closed
  note : ∀ v, (D.note v).Closed
  records : ∀ v, ∃ l, D.note v l (some ())

theorem Display.Closed.shown (hD : D.Closed) (t : Alg S α) : (t.Shown D).Closed := by
  induction t with
  | pure => exact ⟨⟨rfl, nofun⟩, fun h => ⟨h.1, nofun⟩⟩
  | ask q => exact hD.call q
  | note v => exact hD.note v
  | bind t k ih ih' =>
    refine ⟨.inl ⟨ih.start, rfl⟩, ?_⟩
    rintro l b (⟨-, ⟨⟩⟩ | ⟨l₁, a, l₂, h₁, h₂, rfl⟩)
    exact .inr ⟨l₁, a, l₂, h₁, (ih' a).whole h₂, rfl⟩
  | loop b s ih =>
    refine ⟨.within (ih s).start, fun {l a} h => ?_⟩
    generalize some a = o at h
    induction h with
    | within h => exact .within h
    | last h => exact .within ((ih _).whole h)
    | ended h => exact .ended h
    | more h _ rest => exact .more h rest

/-- `0` if `p` holds, else `⊤`. -/
@[expose] noncomputable def fine (p : Prop) : ℝ≥0∞ := ⨆ _ : ¬p, ⊤

theorem fine_eq_zero {p : Prop} : fine p = 0 ↔ p := by simp [fine]

theorem fine_of_not {p : Prop} (h : ¬p) : fine p = ⊤ := by simp [fine, h]

/-- A procedure that behaves as `B` with outputs in `P`; the events must pass the test `ok`. -/
@[expose]
noncomputable def Behavior.worth (B : Behavior E α) (P : α → Prop) (ok : List E → Prop) (f : α → List E → ℝ≥0∞)
    (μ : List E) : ℝ≥0∞ := ⨆ (a) (l) (_ : P a ∧ B l (some a)), fine (ok (μ ++ l)) + f a (μ ++ l)

theorem Behavior.worth_le {B : Behavior E α} {P ok} {f g : α → List E → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a, P a → ∀ μ, f a μ ≤ c + g a μ) (μ) : B.worth P ok f μ ≤ c + B.worth P ok g μ :=
  iSup₂_le fun a l => iSup_le fun o => (add_le_add_right (h a o.1 _) _).trans ((add_left_comm ..).le.trans
    (add_le_add_right (le_iSup₂_of_le a l (le_iSup_of_le (f := fun _ => _) o le_rfl)) _))

variable (D ans) in
/-- The calls. -/
@[expose] noncomputable def Display.fn (ok : List E → Prop) : FnT S (List E) := fun q => (D.call q).worth (ans q) ok

theorem Display.good_fn {ok} : (D.fn ans ok).Good ans := ⟨fun _ _ _ _ => Behavior.worth_le⟩

theorem Behavior.add_worth_le {B : Behavior E α} {P ok} {f : α → List E → ℝ≥0∞} {c : ℝ≥0∞} (ha : P a)
    (run : B l (some a)) (μ) : c + B.worth P ok f μ ≤ B.worth P ok (fun a μ => c + f a μ) μ := by
  have each b l' (o : P b ∧ B l' (some b)) : c + (fine (ok (μ ++ l')) + f b (μ ++ l')) ≤
      B.worth P ok (fun a μ => c + f a μ) μ :=
    le_iSup₂_of_le b l' (le_iSup_of_le (f := fun _ => _) o (add_left_comm ..).le)
  by_cases top : c = ⊤
  · exact le_top.trans (le_trans (by simp [top]) (each a l ⟨ha, run⟩))
  rw [add_comm, ← ENNReal.le_sub_iff_add_le_right top (le_self_add.trans (each a l ⟨ha, run⟩))]
  exact iSup₂_le fun b l' => iSup_le fun o => ENNReal.le_sub_of_add_le_left top (each b l' o)

/-- The records. -/
@[expose, instance_reducible] noncomputable def Display.Closed.marking (hD : D.Closed) (ok : List E → Prop) :
    Marking (List E → ℝ≥0∞) :=
  ⟨fun v f => (D.note v).worth ⊤ ok fun _ => f, fun _ _ _ _ h => Behavior.worth_le fun _ _ => h,
    fun v _ _ => have ⟨_, run⟩ := hD.records v; Behavior.add_worth_le trivial run⟩

private theorem worth_eq_zero {B : Behavior E α} (hB : B.Closed) {P ok f μ} (part : ∀ l, B l none → ok (μ ++ l))
    (whole : ∀ l a, P a → B l (some a) → f a (μ ++ l) = 0) : B.worth P ok f μ = 0 := by
  simp only [Behavior.worth, ENNReal.iSup_eq_zero, add_eq_zero, fine_eq_zero]
  exact fun a l o => ⟨part l (hB.whole o.2), whole l a o.1 o.2⟩

/-- If the initial parts of the executions of `t` pass the test, and `f` vanishes at their ends, the value is zero. -/
theorem Display.Closed.wp_eq_zero (hD : D.Closed) {ok μ} {f : α → List E → ℝ≥0∞}
    (part : ∀ l, t.Shown D l none → ok (μ ++ l))
    (whole : ∀ l a, t.Out ans a → t.Shown D l (some a) → f a (μ ++ l) = 0) :
    @Alg.wp _ _ _ _ (hD.marking ok) (D.fn ans ok) 0 _ t f μ = 0 := by
  induction t generalizing μ with
  | pure a => simpa using whole [] a rfl ⟨rfl, by simp⟩
  | ask q => exact worth_eq_zero (hD.call q) part whole
  | note v => exact worth_eq_zero (hD.note v) part fun l _ _ => whole l () rfl
  | bind t k ih ih' =>
    refine ih (fun l h => part l (.inl ⟨h, rfl⟩)) fun l a o h => ih' a (fun l' h' => ?_) fun l' b o' h' => ?_ <;>
      rw [List.append_assoc]
    exacts [part _ (.inr ⟨l, a, l', h, h', rfl⟩), whole _ b ⟨a, o, o'⟩ (.inr ⟨l, a, l', h, h', rfl⟩)]
  | loop b s ih =>
    let Safe s μ := (∀ l, (loop b s).Shown D l none → ok (μ ++ l)) ∧
      ∀ l a, (loop b s).Out ans a → (loop b s).Shown D l (some a) → f a (μ ++ l) = 0
    refine le_zero_iff.1 ((wp_loop_le_apply (fun s μ => fine (Safe s μ)) (fun s μ => ?_) s μ).trans_eq
      (fine_eq_zero.2 ⟨part, whole⟩))
    by_cases safe : Safe s μ
    · refine (zero_add _).trans_le (Eq.trans_le (ih s (fun l h => safe.1 l (.within h)) ?_) zero_le)
      rintro l (s' | a) o h
      · refine fine_eq_zero.2 ⟨fun l' h' => ?_, fun l' a o' h' => ?_⟩ <;> rw [List.append_assoc]
        exacts [safe.1 _ (.more h h'), safe.2 _ a (o.more o') (.more h h')]
      · exact safe.2 l a o.stop (.last h)
    · exact le_top.trans (fine_of_not safe).ge

end QL
