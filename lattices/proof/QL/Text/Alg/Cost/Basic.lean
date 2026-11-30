/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Prob

/-! # Costs: they add along a text, and a loop pays for each round -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α β σ : Type} {ans : AllowedAnswers S} {E : Fn S} {L : Laws S} {p p' : S.Query → ℝ≥0∞}
  {τ τ' c r r' : ℝ≥0∞} {t : Alg S α} {f : α → ℝ≥0∞}

/-- The greatest number of calls in an execution with answers in `ans`. -/
noncomputable abbrev callCount (ans : AllowedAnswers S) (t : Alg S α) : ℝ≥0∞ := t.wp ((Laws.on ans).fn 1) 0 0

theorem wp_ask_le (L : Laws S) (p τ) (q : S.Query) : (ask q).wp (L.fn p) τ 0 ≤ p q := by simp [Laws.fn]

theorem wp_bind_le {k : α → Alg S β} (hE : E.Good ans) (h : t.wp E τ 0 ≤ r)
    (h' : ∀ a, t.Out ans a → (k a).wp E τ 0 ≤ r') : (t.bind k).wp E τ 0 ≤ r + r' :=
  calc (t.bind k).wp E τ 0 ≤ r' + t.wp E τ 0 := wp_le_add hE fun a out => (h' a out).trans le_self_add
    _ ≤ r' + r := by gcongr
    _ = r + r' := add_comm ..

/-- A loop whose rounds cost at most `r` and lower the number `m`. -/
theorem wp_loop_measure {b : σ → Alg S (σ ⊕ α)} {s : σ} (hE : E.Good ans) (I : σ → Prop) (m : σ → ℕ) (h₀ : I s)
    (hI : ∀ s s', I s → (b s).Out ans (.inl s') → I s' ∧ m s' < m s) (h : ∀ s, I s → (b s).wp E τ 0 ≤ r) :
    (loop b s).wp E τ 0 ≤ (m s + 1) * (τ + r) := by
  refine wp_loop_le_of_inv hE I (fun s => (m s + 1) * (τ + r)) h₀ (fun s s' inv out => (hI s s' inv out).1)
    fun s inv => ?_
  grw [wp_le_add (c := m s * (τ + r)) (g := 0) hE, h s inv]
  · exact le_of_eq (by ring)
  · rintro (s' | a) out
    · simp only [Sum.elim_inl, Pi.zero_apply, add_zero]
      gcongr
      exact_mod_cast (hI s s' inv out).2
    · simp

/-- The round for `x` raises the potential (`Φ` of the state, `ψ` of the output) and the cost by `T x` at most. -/
theorem wp_forEachUntil_le_sum {l : List β} {s : σ} {f : β → σ → Alg S (σ ⊕ α)} {Φ : σ → ℝ≥0∞} {ψ : α → ℝ≥0∞}
    {T : β → ℝ≥0∞} (hE : E.Good ans) (h : ∀ x ∈ l, ∀ s, (f x s).wp E τ (Sum.elim Φ ψ) ≤ Φ s + T x) :
    (forEachUntil l s f).wp E τ (Sum.elim Φ ψ) ≤ Φ s + (τ + (l.map (τ + T ·)).sum) := by
  refine wp_forEachUntil_le_potential hE ⊤ (fun v s => Φ s + (τ + (v.map (τ + T ·)).sum)) trivial
    (fun _ _ _ _ _ _ _ _ => trivial) (fun s => by simp [add_comm]) fun u x v s e _ => ?_
  grw [wp_le_add hE (g := Sum.elim Φ ψ) (c := τ + (v.map (τ + T ·)).sum) ?_, h x (by simp [e])]
  · exact le_of_eq (by simp only [List.map_cons, List.sum_cons]; ring)
  · rintro (s' | a) -
    exacts [(add_comm ..).le, le_add_self]

theorem wp_forEachUntil_le {l : List β} {s : σ} {k : β → σ → Alg S (σ ⊕ α)} {T : ℝ≥0∞} (hE : E.Good ans)
    (I : List β → σ → Prop) (h₀ : I [] s)
    (hI : ∀ u x v s s', l = u ++ x :: v → I u s → (k x s).Out ans (.inl s') → I (u ++ [x]) s')
    (h : ∀ u x v s, l = u ++ x :: v → I u s → (k x s).wp E τ 0 ≤ T) :
    (forEachUntil l s k).wp E τ 0 ≤ τ + l.length * (τ + T) := by
  refine wp_forEachUntil_le_potential hE I (fun v _ => τ + v.length * (τ + T)) h₀ hI (by simp) fun u x v s e hu => ?_
  grw [wp_le_add (c := τ + v.length * (τ + T)) (g := 0) hE (by rintro (_ | _) _ <;> simp), h u x v s e hu]
  exact le_of_eq (by simp only [List.length_cons]; push_cast; ring)

theorem wp_forEach_le {l : List β} {s : σ} {k : β → σ → Alg S σ} {T : ℝ≥0∞} (hE : E.Good ans)
    (I : List β → σ → Prop) (h₀ : I [] s)
    (hI : ∀ u x v s, l = u ++ x :: v → I u s → Sure ans (k x s) (I (u ++ [x])))
    (h : ∀ u x v s, l = u ++ x :: v → I u s → (k x s).wp E τ 0 ≤ T) :
    (forEach l s k).wp E τ 0 ≤ τ + l.length * (τ + T) := by
  rw [wp_forEach_eq hE, Sum.elim_zero_zero]
  exact wp_forEachUntil_le hE I h₀ (fun u x v s _ e hu ⟨_, o, e'⟩ => Sum.inl.inj e' ▸ hI u x v s e hu _ o) h

/-! ## Calls that are answered by texts -/

/-- An algorithm as an oracle: its outputs lie in `Out`, and it costs `t.wp E τ 0`. -/
theorem wp_le_on {h : ∀ q : S'.Query, Alg S (S'.Answer q)} {ans' : AllowedAnswers S'} {T : S'.Query → ℝ≥0∞}
    (hE : E.Good ans) {q : S'.Query} (hs : Sure ans (h q) (ans' q)) (hT : (h q).wp E τ 0 ≤ T q) (f) :
    (h q).wp E τ f ≤ (Laws.on ans').fn T q f := by
  refine (wp_le_add (c := ⨆ μ ∈ Laws.on ans' q, ∑' a, μ a * f a) (g := 0) hE fun a o => ?_).trans
    ((add_comm ..).le.trans (add_le_add_left hT _))
  simpa [Laws.fn] using Laws.le_fn_on (p := 0) (f := f) (hs a o)

/-- The calls are answered by algorithms that cost at most the prices of the calls. -/
theorem wp_subst_le_on {h : ∀ q : S.Query, Alg S' (S.Answer q)} {ans' : AllowedAnswers S'} {E' : Fn S'}
    {T : S.Query → ℝ≥0∞} (hE : E'.Good ans') (sure : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q))
    (hT : ∀ q, t.Asked ans q → (h q).wp E' τ 0 ≤ T q) (f) :
    (t.subst h).wp E' τ f ≤ t.wp ((Laws.on ans).fn T) τ f :=
  (wp_subst ..).trans_le
    (wp_mono_fn (good_on ans T) le_rfl fun q asked f => wp_le_on hE (sure q asked) (hT q asked) f)

/-- The calls to `S'`, made on inputs in `ok` only, are answered by algorithms that return correct answers at an
expected cost of at most `T`. -/
theorem wp_answer_le {t : Alg (S ⊞ S') α} {h : ∀ q : S'.Query, Alg S (S'.Answer q)} {ans' : AllowedAnswers S'}
    {T : S'.Query → ℝ≥0∞} {ok : S'.Query → Prop} (ht : Asks (L.ans.add ans') t (Sum.elim ⊤ ok))
    (hs : ∀ q, ok q → Sure L.ans (h q) (ans' q)) (hT : ∀ q, ok q → (h q).wp (L.fn p) τ 0 ≤ T q) :
    (t.answer h).wp (L.fn p) τ f ≤ t.wp ((L.add (.on ans')).fn (Sum.elim p fun q => τ + T q)) τ f := by
  rw [answer, wp_subst]
  refine wp_mono_fn (Laws.Within.good (ans := L.ans.add ans') _) le_rfl ?_
  rintro (q | q) o f
  · exact le_rfl
  · exact wp_tick_le.trans ((add_le_add_right (wp_le_on (L.good p) (hs q (ht _ o)) (hT q (ht _ o)) f) τ).trans_eq
      (add_assoc ..).symm)

/-! ## Other prices -/

/-- Wald's inequality (P01 (Wald), after Definition 9.7) for texts; with `p = 1` the calls are counted. If calls and
rounds cost at most `c` times their prices `p` and `τ` in expectation, whatever follows, the text costs at most `c`
times its cost. `Counting.wald` is the form for executions. -/
theorem wp_le_mul {E : Fn S} (good : (L.fn (c • p)).Good ans) (hτ : τ' ≤ c * τ)
    (hq : ∀ q, t.Asked ans q → ∀ f, E q f ≤ L.fn (c • p) q f) : t.wp E τ' 0 ≤ c * t.wp (L.fn p) τ 0 :=
  calc t.wp E τ' 0 ≤ t.wp (L.fn (c • p)) (c * τ) (c • 0) := by
        rw [smul_zero]
        exact wp_mono_fn good hτ hq
    _ ≤ c * t.wp (L.fn p) τ 0 := wp_smul_le

/-- The same for two systems of prices. -/
theorem wp_price_le_mul (hτ : τ' ≤ c * τ) (hp : ∀ q, t.Asked L.ans q → p' q ≤ c * p q) :
    t.wp (L.fn p') τ' 0 ≤ c * t.wp (L.fn p) τ 0 :=
  wp_le_mul (L.good _) hτ fun q asked _ => Laws.fn_mono le_rfl (hp q asked)

/-- At most `N` calls, each at the price `e`. -/
theorem wp_price_le {e N : ℝ≥0∞} (few : t.callCount ans ≤ N) :
    t.wp ((Laws.on ans).fn fun _ => e) 0 0 ≤ N * e :=
  (wp_price_le_mul zero_le fun _ _ => (mul_one e).ge).trans ((mul_le_mul_right few e).trans_eq (mul_comm ..))

/-- The numbers of calls multiply. -/
theorem wp_subst_le_mul {h : ∀ q : S.Query, Alg S' (S.Answer q)} {ok : S.Query → Prop} {e N : ℝ≥0∞}
    {ans' : AllowedAnswers S'} {p} (asks : t.Asks ans ok)
    (few : t.callCount ans ≤ N) (sure : ∀ q, ok q → (h q).Sure ans' (ans q))
    (cost : ∀ q, ok q → (h q).wp ((Laws.on ans').fn p) 0 0 ≤ e) :
    (t.subst h).wp ((Laws.on ans').fn p) 0 0 ≤ N * e :=
  (wp_subst_le_on (good_on ..) (fun q o => sure q (asks q o)) (fun q o => cost q (asks q o)) 0).trans
    (wp_price_le few)

end QL.Alg
