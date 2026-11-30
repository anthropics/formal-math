/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Records.Queries
public import QL.Text.Alg.Value.Det

/-! # A text whose calls have one answer each is known by the list of its queries and its output -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α : Type} {f : ∀ q, S.Answer q} {t : Alg S α} {l : List S.Query} {y : α}

/-- The queries are charged in turn, the last one first. -/
theorem Shown.foldr_le_wp (charge : S.Query → ℝ≥0∞ →o ℝ≥0∞) (run : t.Shown (.queries (graph f)) l (some y))
    (g : α → ℝ≥0∞) : l.foldr (charge · ·) (g y) ≤ t.wp (fun q k => charge q (k (f q))) 0 g := by
  have mono (l : List S.Query) : Monotone fun v => l.foldr (charge · ·) v := by
    induction l with
    | nil => exact monotone_id
    | cons q _ ih => exact (charge q).mono.comp ih
  induction t generalizing l with
  | pure a =>
    obtain ⟨rfl, rfl⟩ := shown_pure.1 run
    rfl
  | note v =>
    obtain rfl : l = [] := run
    rfl
  | ask q =>
    obtain ⟨rfl, answer⟩ := run
    obtain rfl : y = f q := answer y rfl
    rfl
  | bind t k first rest =>
    obtain ⟨l₁, a, l₂, one, two, rfl⟩ := shown_bind.1 run
    rw [List.foldr_append]
    exact (mono l₁ (rest a two g)).trans (first one fun a => (k a).wp _ 0 g)
  | loop b s round =>
    refine le_iInf₂ fun X fixed => ?_
    induction run using Shown.loop_induction with
    | last one => exact (round _ one (Sum.elim X g)).trans (le_add_self.trans (fixed _))
    | more one _ later =>
      rw [List.foldr_append]
      exact (mono _ later).trans ((round _ one (Sum.elim X g)).trans (le_add_self.trans (fixed _)))

/-- The cost is that of the queries. -/
theorem Shown.wp_det (run : t.Shown (.queries (graph f)) l (some y)) (p) (g : α → ℝ≥0∞) :
    t.wp (.det f p) 0 g = (l.map p).sum + g y := by
  induction run using Shown.induction with
  | pure => simp
  | note noted => simp [show _ = [] from noted]
  | @ask q l a call =>
    obtain ⟨rfl, answer⟩ := call
    simp [wp, show a = f q from answer a rfl]
  | bind _ _ first rest => simp [first, rest, add_assoc]
  | last _ one => rw [wp_loop_eq Fn.good_det, zero_add, one, Sum.elim_inr]
  | more _ _ one rest =>
    rw [wp_loop_eq Fn.good_det, zero_add, one, Sum.elim_inl, rest, List.map_append, List.sum_append, add_assoc]

/-- No other query is asked. -/
theorem Shown.mem_of_asked (run : t.Shown (.queries (graph f)) l (some y)) {q} (asked : t.Asked (graph f) q) :
    q ∈ l := by
  classical
  by_contra other
  have free := asked.le_wp_on (p := fun q => if q ∈ l then 0 else 1) (τ := 0) (f := 0)
  rw [Laws.fn_graph, run.wp_det, List.sum_eq_zero (List.forall_mem_map.2 fun _ mem => ite_eq_left mem)] at free
  simp [other] at free

theorem Shown.events_ne_top (run : t.Shown (.queries (graph f)) l (some y)) : t.events (.on (graph f)) ≠ ⊤ := by
  suffices ∀ g : α → ℝ≥0∞, g y ≠ ⊤ → t.wp (.det f 1) 1 g ≠ ⊤ by
    rw [events, Laws.fn_graph]
    exact this 0 ENNReal.zero_ne_top
  induction run using Shown.induction with
  | pure | note => exact fun _ => id
  | @ask q l a call =>
    exact fun _ finite => ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (show a = f q from call.2 a rfl) ▸ finite⟩
  | bind _ _ first rest => exact fun g finite => first _ (rest g finite)
  | last _ one =>
    exact fun g finite => wp_loop_eq Fn.good_det .. ▸ ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, one _ finite⟩
  | more _ _ one rest =>
    exact fun g finite => wp_loop_eq Fn.good_det .. ▸ ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, one _ (rest g finite)⟩

end QL.Alg
