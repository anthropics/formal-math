/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Events

/-! # Deterministic runs

The calls of a text are answered by a function `O`. Then the output is unique, and it exists if the cost is finite. -/

public section

open scoped ENNReal

namespace QL

open Alg

variable {S : Interface} {α : Type}

/-- The call `q` costs `p q` and is answered by `O q`. -/
@[expose] noncomputable def Fn.det (O : ∀ q, S.Answer q) (p : S.Query → ℝ≥0∞) : Fn S := fun q f => p q + f (O q)

variable {O : ∀ q, S.Answer q} {t : Alg S α} {a a' : α} {ans ans₁ : AllowedAnswers S} {p : S.Query → ℝ≥0∞} {τ : ℝ≥0∞}

@[simp] theorem Alg.graph_iff {q x} : graph O q x ↔ x = O q := .rfl

@[simp] theorem Fn.det_apply (q f) : Fn.det O p q f = p q + f (O q) := rfl

theorem Fn.good_det : (Fn.det O p).Good (graph O) :=
  ⟨fun _ _ _ _ e => (add_le_add_right (e _ rfl) _).trans_eq (add_left_comm ..)⟩

theorem Laws.fn_graph : (Laws.on (graph O)).fn p = Fn.det O p := by
  funext q f
  refine le_antisymm (Laws.fn_le_const fun a h => ?_) (Laws.le_fn_on (ans := graph O) rfl)
  exact (congrArg f (Laws.ans_on.1 h)).le

/-- The output is unique. -/
theorem Alg.Out.det (h : t.Out (graph O) a) (h' : t.Out (graph O) a') : a = a' :=
  (h'.abides fun _ _ _ e e' => e'.trans e.symm).sure a h

/-- An algorithm without oracles is deterministic. -/
theorem Alg.Out.unique [IsEmpty S.Query] (h : t.Out ans a) (h' : t.Out ans₁ a') : a = a' :=
  Out.det (O := isEmptyElim) (h.mono isEmptyElim) (h'.mono isEmptyElim)

theorem Alg.Out.value_eq [Nonempty α] (h : t.Out (graph O) a) : t.value O = a :=
  Out.det (Classical.epsilon_spec ⟨a, h⟩) h

@[simp] theorem Alg.value_pure [Nonempty α] : (Alg.pure a : Alg S α).value O = a := Out.value_eq rfl

/-- A text of finite cost whose calls have answers has an output. -/
theorem Alg.exists_out_on (hτ : τ ≠ 0) (total : ∀ q, t.Asked ans q → ∃ x, ans q x)
    (h : t.wp ((Laws.on ans).fn p) τ 0 ≠ ⊤) : ∃ a, t.Out ans a := by
  have allowed q x : (Laws.on ans).ans q x → ans q x := Laws.ans_on.1
  by_contra no
  refine h (top_le_iff.1 (le_wp_of_out hτ (fun q asked => ?_) fun a o => (no ⟨a, o.mono allowed⟩).elim))
  exact (total q (asked.mono allowed)).elim fun _ e => (Laws.ans_on.2 e).imp fun _ => And.left

theorem Alg.exists_out_det (hτ : τ ≠ 0) (h : t.wp (.det O p) τ 0 ≠ ⊤) : ∃ a, t.Out (graph O) a :=
  exists_out_on hτ (fun q _ => ⟨O q, rfl⟩) (Laws.fn_graph ▸ h)

theorem Alg.out_value [Nonempty α] (hτ : τ ≠ 0) (h : t.wp (.det O p) τ 0 ≠ ⊤) : t.Out (graph O) (t.value O) :=
  Classical.epsilon_spec (exists_out_det hτ h)

theorem Alg.Sure.out_det {n : ℕ} (sure : t.Sure (graph O) (· = a)) (h : t.wp (.det O p) 1 0 ≤ n) :
    t.Out (graph O) a := by
  obtain ⟨b, out⟩ := exists_out_det one_ne_zero (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) h)
  exact sure b out ▸ out

/-- All prices are multiplied by at most `c`. -/
theorem Alg.wp_det_le_mul {p' : S.Query → ℝ≥0∞} {c : ℝ≥0∞} (hτ : τ ≤ c) (hp : ∀ q, p' q ≤ c * p q) :
    t.wp (.det O p') τ 0 ≤ c * t.wp (.det O p) 1 0 := by
  rw [← Laws.fn_graph, ← Laws.fn_graph]
  exact wp_price_le_mul (by rwa [mul_one]) fun q _ => hp q

/-- An oracle whose answers are allowed costs at most what is bounded for all allowed answers. -/
theorem Alg.wp_det_le {f} (hO : ∀ q, t.Asked ans q → ans q (O q)) :
    t.wp (.det O p) τ f ≤ t.wp ((Laws.on ans).fn p) τ f :=
  wp_mono_fn (Alg.good_on _ p) le_rfl fun q o _ => Laws.le_fn_on (hO q o)

/-- With finitely many events for all allowed answers, the value is an output. -/
theorem Alg.value_spec [Nonempty α] (hO : ∀ q, t.Asked ans q → ans q (O q)) (h : t.events (.on ans) ≠ ⊤) :
    t.Out (graph O) (t.value O) ∧ t.Out ans (t.value O) :=
  have o := out_value one_ne_zero (ne_top_of_le_ne_top h (wp_det_le hO))
  ⟨o, (mono_of_asked fun q h _ e => e ▸ hO q h).1 _ o⟩

end QL
