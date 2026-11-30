/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Hosted.Basic
public import QL.Text.Alg.Records.Queries
public import QL.Text.Alg.Value.Det

/-! # Texts with the same queries and the same output under a host that gives the right answers -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {σ α : Type} {f : ∀ q, S.Answer q} {t t' : Alg S α} {l : List S.Query} {y : α}
  {h : Host S S' σ} {ans' : AllowedAnswers S'} {E : Fn S'}

variable (h E) in
/-- The host answers the queries `l` in turn; giving up is worth `z`, and the last memory `s` is worth `k s`. -/
private noncomputable def trail (z : ℝ≥0∞) (k : σ → ℝ≥0∞) : List S.Query → σ → ℝ≥0∞
  | [], s => k s
  | q :: l, s => (h q s).wp E 0 fun o => o.elim z fun r => trail z k l r.2

private theorem trail_append {z k} (l l' : List S.Query) :
    trail h E z k (l ++ l') = trail h E z (trail h E z k l') l := by
  induction l with
  | nil => rfl
  | cons q l ih => funext s; simp only [List.cons_append, trail, ih]

variable {I : σ → Prop}

variable (f h ans' I) in
/-- On the queries `l` and memories in `I`, the host gives up or returns the right answer and a memory in `I`. -/
@[expose] def RightReplies (l : List S.Query) : Prop :=
  ∀ q ∈ l, ∀ s, I s → (h q s).Sure ans' fun o => ∀ r ∈ o, r.1 = f q ∧ I r.2

variable (good : E.Good ans')
include good

private theorem trail_congr {z k k'} (replies : RightReplies f h ans' I l) (same : ∀ s, I s → k s = k' s) {s}
    (hs : I s) : trail h E z k l s = trail h E z k' l s := by
  induction l generalizing s with
  | nil => exact same s hs
  | cons q l ih =>
    have rest o (out : (h q s).Out ans' o) :
        (o.elim z fun r => trail h E z k l r.2) = o.elim z fun r => trail h E z k' l r.2 := by
      obtain _ | r := o
      exacts [rfl, ih (fun q mem => replies q (.tail _ mem)) (replies q (.head _) s hs _ out r rfl).2]
    exact wp_congr good rest

private theorem Shown.wp_hosted_eq (run : t.Shown (.queries (graph f)) l (some y)) (replies : RightReplies f h ans' I l)
    (g : Option (α × σ) → ℝ≥0∞) {s} (hs : I s) :
    (t.hosted h s).wp E 0 g = trail h E (g none) (fun s => g (some (y, s))) l s := by
  have left {l l'} (both : RightReplies f h ans' I (l ++ l')) : RightReplies f h ans' I l :=
    fun q mem => both q (List.mem_append_left _ mem)
  have right {l l'} (both : RightReplies f h ans' I (l ++ l')) : RightReplies f h ans' I l' :=
    fun q mem => both q (List.mem_append_right _ mem)
  induction run using Shown.induction generalizing s with
  | pure => rfl
  | note noted => exact (show _ = [] from noted) ▸ rfl
  | @ask q l a call =>
    obtain ⟨rfl, answer⟩ := call
    obtain rfl : a = f q := answer a rfl
    have same o (out : (h q s).Out ans' o) : g o = o.elim (g none) fun r => g (some (f q, r.2)) := by
      obtain _ | r := o
      exacts [rfl, (replies q (.head _) s hs _ out r rfl).1 ▸ rfl]
    exact wp_congr good same
  | bind _ _ first rest =>
    rw [trail_append]
    exact (first (left replies) _ hs).trans (trail_congr good (left replies) (fun _ => rest (right replies) g) hs)
  | last _ one => exact (wp_loop_eq good ..).trans ((zero_add _).trans (one replies _ hs))
  | more _ _ one rest =>
    rw [trail_append]
    refine (wp_loop_eq good ..).trans ((zero_add _).trans ?_)
    exact (one (left replies) _ hs).trans (trail_congr good (left replies) (fun _ => rest (right replies) g) hs)

/-- Two texts with the same queries and the same output are worth the same under a host that gives the right
answers. -/
theorem Shown.wp_hosted_congr (run : t.Shown (.queries (graph f)) l (some y))
    (run' : t'.Shown (.queries (graph f)) l (some y)) (replies : RightReplies f h ans' I l) {s} (hs : I s)
    (g : Option (α × σ) → ℝ≥0∞) : (t.hosted h s).wp E 0 g = (t'.hosted h s).wp E 0 g :=
  (run.wp_hosted_eq good replies g hs).trans (run'.wp_hosted_eq good replies g hs).symm

omit good

open Classical in
/-- They have the same outputs. -/
theorem Shown.out_hosted (run : t.Shown (.queries (graph f)) l (some y))
    (run' : t'.Shown (.queries (graph f)) l (some y)) (replies : RightReplies f h ans' I l) {s} (hs : I s) {o}
    (out : (t.hosted h s).Out ans' o) : (t'.hosted h s).Out ans' o := by
  by_contra never
  have zero : (t'.hosted h s).prob (.on ans') (· = o) = 0 :=
    prob_eq_zero fun _ out same => never (same ▸ out.mono fun _ _ => Laws.ans_on.1)
  have one : _ ≤ (t.hosted h s).prob (.on ans') (· = o) := out.le_wp_on
  simpa using one.trans_eq ((run.wp_hosted_congr (good_on ans' 0) run' replies hs _).trans zero)

end QL.Alg
