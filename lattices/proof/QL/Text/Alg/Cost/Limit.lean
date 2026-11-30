/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Events

/-! # Texts whose answers have no bound in common

The answers lie in the union of an increasing sequence of sets `ans b`. -/

public section

open scoped ENNReal
open Filter Topology

namespace QL.Alg

variable {S : Interface} {α ω : Type} {t : Alg S α} {a : α} {ans : ℕ → AllowedAnswers S}

/-- An execution has finitely many answers. -/
theorem eventually_of_iSup (mono : Monotone ans) : (∀ a, t.Out (⨆ b, ans b) a → ∀ᶠ b in atTop, t.Out (ans b) a) ∧
    ∀ q, t.Asked (⨆ b, ans b) q → ∀ᶠ b in atTop, t.Asked (ans b) q := by
  induction t with
  | pure | note => exact ⟨fun _ out => .of_forall fun _ => out, nofun⟩
  | ask q =>
    refine ⟨fun a out => ?_, fun _ asked => .of_forall fun _ => asked⟩
    obtain ⟨b, allowed⟩ : ∃ b, ans b q a := by simpa using out
    exact (eventually_ge_atTop b).mono fun _ le => mono le q a allowed
  | bind t k ih ih' =>
    refine ⟨fun _ ⟨y, first, rest⟩ => ((ih.1 y first).and ((ih' y).1 _ rest)).mono fun _ both => ⟨y, both⟩, ?_⟩
    rintro q (asked | ⟨y, first, asked⟩)
    · exact (ih.2 q asked).mono fun _ => .inl
    · exact ((ih.1 y first).and ((ih' y).2 q asked)).mono fun _ both => .inr ⟨y, both⟩
  | loop c s ih =>
    have reach s' (r : Reach (⨆ b, ans b) c s s') : ∀ᶠ b in atTop, Reach (ans b) c s s' := by
      induction r with
      | refl => exact .of_forall fun _ => .refl
      | tail _ round earlier => exact (earlier.and ((ih _).1 _ round)).mono fun _ both => both.1.tail both.2
    exact ⟨fun a ⟨s', r, last⟩ => ((reach s' r).and ((ih s').1 _ last)).mono fun _ both => ⟨s', both⟩,
      fun q ⟨s', r, asked⟩ => ((reach s' r).and ((ih s').2 q asked)).mono fun _ both => ⟨s', both⟩⟩

/-- An execution makes no call, or it pays for one. -/
private theorem Out.silent_or {ans : AllowedAnswers S} (out : t.Out ans a) :
    t.Out ⊥ a ∨ ∀ f, 1 + f a ≤ t.wp ((Laws.on ans).fn 1) 0 f := by
  induction t with
  | pure | note => exact .inl out
  | ask q => exact .inr fun _ => Laws.le_fn_on (p := 1) out
  | bind t k ih ih' =>
    obtain ⟨y, first, rest⟩ := out
    obtain silent | pays := ih first
    · exact (ih' y rest).imp (⟨y, silent, ·⟩) fun pays f =>
        (pays f).trans (first.le_wp_on (f := fun a => (k a).wp _ 0 f))
    · exact .inr fun f => (add_le_add_right rest.le_wp_on 1).trans (pays fun a => (k a).wp _ 0 f)
  | loop c s ih =>
    obtain ⟨s', reach, last⟩ := out
    have unroll s f : (c s).wp ((Laws.on ans).fn 1) 0 (Sum.elim (fun s => (loop c s).wp ((Laws.on ans).fn 1) 0 f) f) ≤
        (loop c s).wp ((Laws.on ans).fn 1) 0 f := (zero_add _).ge.trans (le_wp_loop (good_on ..) c f s)
    induction reach using Relation.ReflTransGen.head_induction_on with
    | refl => exact (ih _ last).imp .stop fun pays f => (pays _).trans (unroll _ f)
    | head round reach rest =>
      obtain silent | pays := ih _ round
      · exact rest.imp silent.more fun pays f => (pays f).trans (round.le_wp_on.trans (unroll _ f))
      · exact .inr fun f => (add_le_add_right (out_loop.2 ⟨_, reach, last⟩).le_wp_on 1).trans
          ((pays (Sum.elim _ f)).trans (unroll _ f))

/-- The number of calls is bounded, and so is the number of events for the answers in each `ans b`. -/
structure Tame (t : Alg S α) (ans : ℕ → AllowedAnswers S) : Prop where
  calls : t.callCount (⨆ b, ans b) ≠ ⊤
  events : ∀ᶠ b in atTop, t.events (.on (ans b)) ≠ ⊤

private theorem Tame.first {β : Type} {k : α → Alg S β} (h : Tame (t.bind k) ans) : Tame t ans :=
  ⟨ne_top_of_le_ne_top h.calls (wp_mono (good_on ..) fun _ _ => zero_le),
    h.events.mono fun _ fin => ne_top_of_le_ne_top fin (wp_mono (good_on ..) fun _ _ => zero_le)⟩

private theorem Tame.rest {β : Type} {k : α → Alg S β} (mono : Monotone ans) (h : Tame (t.bind k) ans)
    (out : t.Out (⨆ b, ans b) a) : Tame (k a) ans :=
  ⟨ne_top_of_le_ne_top h.calls (out.le_wp_on (f := fun a => (k a).wp _ 0 0)),
    (h.events.and ((eventually_of_iSup mono).1 a out)).mono fun _ both =>
      ne_top_of_le_ne_top both.1 (both.2.le_wp_on (f := fun a => (k a).events _))⟩

private theorem Tame.round {σ : Type} {c : σ → Alg S (σ ⊕ α)} {s} (h : Tame (loop c s) ans) :
    Tame ((c s).bind (Sum.elim (loop c) pure)) ans := by
  have unroll {E : Fn S} {ans τ} (hE : E.Good ans) :
      ((c s).bind (Sum.elim (loop c) pure)).wp E τ 0 ≤ (loop c s).wp E τ 0 :=
    le_add_self.trans (wp_round hE).ge
  exact ⟨ne_top_of_le_ne_top h.calls (unroll (good_on ..)),
    h.events.mono fun _ fin => ne_top_of_le_ne_top fin (unroll (good_on ..))⟩

/-- If the values of the calls tend to zero with the values of what follows them, so does the value of the text. -/
theorem tendsto_wp {E : ℕ → FnT S ω} {J : ω → Prop} (mono : Monotone ans) (good : ∀ b, (E b).Good ⊤)
    (small : ∀ b q μ, E b q 1 μ ≤ 1) (tame : Tame t ans)
    (calls : ∀ q, t.Asked (⨆ b, ans b) q → ∀ (f : ℕ → S.Answer q → ω → ℝ≥0∞) μ, f ≤ 1 → J μ →
      (∀ a, (⨆ b, ans b) q a → ∀ μ, J μ → Tendsto (f · a μ) atTop (𝓝 0)) → Tendsto (fun b => E b q (f b) μ) atTop (𝓝 0))
    {f : ℕ → α → ω → ℝ≥0∞} (le : f ≤ 1)
    (ends : ∀ a, t.Out (⨆ b, ans b) a → ∀ μ, J μ → Tendsto (f · a μ) atTop (𝓝 0)) {μ} (start : J μ) :
    Tendsto (fun b => t.wp (E b) 0 (f b) μ) atTop (𝓝 0) := by
  have bounded b {β : Type} (u : Alg S β) {g} (le : g ≤ 1) : u.wp (E b) 0 g ≤ 1 := wp_le_one (good b) (small b) le
  induction t generalizing μ with
  | pure a => exact ends a rfl μ start
  | note => exact ends () rfl μ start
  | ask q => exact calls q rfl f μ le start ends
  | bind t k ih ih' =>
    exact ih tame.first (fun q o => calls q o.left) (fun b a => bounded b _ (le b)) (fun a o _ =>
      ih' a (tame.rest mono o) (fun q o' => calls q (o'.right o)) le fun y o' => ends y ⟨a, o, o'⟩) start
  | loop c s ih =>
    obtain ⟨Q, few⟩ := ENNReal.exists_nat_gt tame.calls
    induction Q generalizing s μ with
    | zero => simp at few
    | succ Q fewer =>
      obtain ⟨β, fin⟩ := tame.events.exists
      obtain ⟨n, soon⟩ := ENNReal.exists_nat_gt fin
      induction n generalizing s μ with
      | zero => simp at soon
      | succ n sooner =>
        simp only [wp_loop_eq_apply (good _) c _ s, zero_add]
        refine ih s tame.round.first (fun q o => calls q ⟨s, .refl, o⟩) ?_ ?_ start
        · rintro b (s' | a)
          exacts [bounded b _ (le b), le b a]
        rintro (s' | a) o μ now
        swap
        · exact ends a o.stop μ now
        have next := tame.round.rest mono o
        have later q (asked : (loop c s').Asked (⨆ b, ans b) q) : (loop c s).Asked (⨆ b, ans b) q :=
          asked_round.1 (.inr ⟨_, o, asked⟩)
        have paid {ans : AllowedAnswers S} {p τ} : _ ≤ (loop c s).wp ((Laws.on ans).fn p) τ 0 :=
          le_wp_loop (good_on ans p) c 0 s
        obtain silent | pays := o.silent_or
        · have lt : (loop c s').events (.on (ans β)) < n := by
            have lt := ((add_le_add_right (silent.mono fun _ _ => False.elim).le_wp_on 1).trans paid).trans_lt soon
            rwa [Nat.cast_succ, add_comm, ENNReal.add_lt_add_iff_right ENNReal.one_ne_top] at lt
          exact sooner s' next (fun q o => calls q (later q o)) (fun y o' => ends y (o.more o')) now
            ((o.le_wp_on.trans (le_add_self.trans paid)).trans_lt few) lt.ne_top lt
        · refine fewer s' next (fun q o => calls q (later q o)) (fun y o' => ends y (o.more o')) now ?_
          have lt := ((pays _).trans (le_add_self.trans paid)).trans_lt few
          rwa [Nat.cast_succ, add_comm, ENNReal.add_lt_add_iff_right ENNReal.one_ne_top] at lt

end QL.Alg
