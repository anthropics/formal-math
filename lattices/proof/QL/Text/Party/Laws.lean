/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Near
import QL.Prob.Laws.Given

/-! # Laws of loops; union bounds and hybrid arguments against stateless oracles -/

public section

namespace QL.Cryptography.Process

variable {S : Interface} {α β σ : Type} {ans : AllowedAnswers S} {t : Process S α} {n : ℕ}

section
variable {K K' : ∀ q, PMF (S.Answer q)} {ε : ℝ}

/-- Only the answers to queries that are asked matter. -/
theorem call_congr_on (sure : ∀ q, ∀ a ∈ (K q).support, ans q a) (H : ∀ q, t.Asked ans q → K q = K' q) :
    t.call K = t.call K' := by
  rw [call_eq_run, call_eq_run, run_congr_of_arrives fun q _ arrives => congrArg _ (H q ?_)]
  refine (arrives.keeps (I := ⊤) trivial fun q _ _ _ _ hr => ⟨?_, trivial⟩).2
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact sure q a ha

/-- The union bound over the iterations. -/
theorem pr_iter_le {f : ℕ → σ → Process S σ} {s : σ} {N : ℕ} {A : Set σ} (hε : 0 ≤ ε) (I : ℕ → σ → Prop)
    (h₀ : I 0 s) (hs : s ∉ A)
    (hI : ∀ j x, j < N → I j x → ∀ y, (f j x).CanReturn ⊤ y → I (j + 1) y)
    (h : ∀ j x, j < N → I j x → x ∉ A → ((f j x).call K).prob A ≤ ε) : ((iter f s N).call K).prob A ≤ N * ε := by
  induction N with
  | zero => simp [iter, PMF.prob, hs]
  | succ N ih =>
    have lt := N.lt_succ_self
    have hI' j x (hj : j < N) := hI j x (hj.trans lt)
    rw [iter, call_bind, Nat.cast_succ, add_one_mul]
    exact PMF.pr_bind_le_add (ih hI' fun j x hj => h j x (hj.trans lt)) hε fun x hx =>
      h N x lt (out_iter I h₀ hI' (out_of_mem_support_call (fun _ _ _ _ => trivial) hx))

/-- The union bound over the members of a list. -/
theorem pr_mapM_le {f : α → Process S β} {l : List α} {P : α → β → Prop}
    (H : ∀ x ∈ l, ((f x).call K).prob {y | ¬P x y} ≤ ε) :
    ((l.mapM f).call K).prob {r | ¬l.Forall₂ P r} ≤ l.length * ε := by
  induction l with
  | nil => simp [PMF.prob]
  | cons a l ih =>
    have tail := ih fun x hx => H x (List.mem_cons_of_mem _ hx)
    simp only [List.mapM_cons, bind_eq, pure_eq, call_bind, call_ret, List.length_cons, Nat.cast_succ, add_one_mul]
    refine (PMF.pr_bind_le_add (H a (by simp)) ((PMF.pr_nonneg ..).trans tail) fun y _ hy =>
      le_of_eq_of_le ((PMF.pr_map _ (y :: ·) _).trans ?_) tail).trans_eq (add_comm ..)
    simp [not_not.1 hy]

/-- The second steps have to be close only after first steps that `ν` can take. -/
private theorem tv_bind_le_on {A : Type} {μ : PMF (A × σ)} {ν : PMF A} {f : A × σ → PMF α} {g : A → PMF α} {δ : ℝ}
    (h : ∀ r, r.1 ∈ ν.support → (f r).totalVariation (g r.1) ≤ δ) :
    (μ.bind f).totalVariation (ν.bind g) ≤ δ + (μ.map Prod.fst).totalVariation ν := by
  obtain ⟨W, -, split⟩ := (μ.map Prod.swap).exists_eq_bind_cond
  have in_turn : μ.bind f = (μ.map Prod.fst).bind fun a => (W a).bind fun s => f (a, s) := by
    simpa only [pmf] using! congrArg (PMF.bind · fun r => f r.swap) split
  rw [in_turn, PMF.tv_comm, add_comm, PMF.tv_comm _ ν]
  exact PMF.tv_bind_bind_le le_rfl fun a ha => (PMF.tv_comm ..).trans_le (PMF.tv_bind_const_le fun s _ => h (a, s) ha)

/-- The hybrid argument: a challenger with a memory against one without. Only the queries count that follow answers
which the latter can give. -/
theorem tv_run_call_le {g : ∀ q, σ → PMF (S.Answer q × σ)} (ht : t.Calls n) (hε : 0 ≤ ε)
    (e : ∀ q s, t.Asked (fun q a => a ∈ (K q).support) q → ((g q s).map Prod.fst).totalVariation (K q) ≤ ε) (s : σ) :
    ((t.run g s).map Prod.fst).totalVariation (t.call K) ≤ n * ε := by
  induction t generalizing n s with
  | ret => simpa [PMF.pure_map] using by positivity
  | ask q k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := ht.1; simp at this; omega⟩
    have later := tv_bind_le_on (μ := g q s) (ν := K q) (g := fun a => (k a).call K)
      fun r hr => ih r.1 (ht.2 r.1) (fun q' s hq => e q' s (.inr ⟨_, hr, hq⟩)) r.2
    rw [run_ask, PMF.map_bind, call_ask]
    refine later.trans ((add_le_add_right (e q s (.inl rfl)) _).trans_eq ?_)
    simp; ring
  | draw μ k ih =>
    rw [run_draw, PMF.map_bind, call_draw]
    exact PMF.tv_bind_le_of_forall fun b hb => ih b (ht b hb) (fun q s hq => e q s ⟨b, hb, hq⟩) s

end

/-- Each round turns the ideal law `ν j` into one that is close to `ν (j + 1)`. -/
theorem tv_iter_le {f : ℕ → σ → Process S σ} {K} {ν : ℕ → PMF σ} {ε : ℝ} (μ : PMF σ) (n : ℕ)
    (H : ∀ j < n, ((ν j).bind fun s => (f j s).call K).totalVariation (ν (j + 1)) ≤ ε) :
    (μ.bind fun s => (iter f s n).call K).totalVariation (ν n) ≤ μ.totalVariation (ν 0) + n * ε := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have before := ih fun j hj => H j (by omega)
    have step := PMF.tv_bind_left (μ.bind fun s => (iter f s n).call K) (ν n) fun s => (f n s).call K
    have triangle := PMF.tv_triangle ((μ.bind fun s => (iter f s n).call K).bind fun s => (f n s).call K)
      ((ν n).bind fun s => (f n s).call K) (ν (n + 1))
    simp only [iter, call_bind, ← PMF.bind_bind]
    push_cast
    linarith [H n (by omega)]

theorem call_times (n : ℕ) (t : Process S α) (K) : (times n t).call K = (t.call K).samples n := by
  induction n with
  | zero => exact (PMF.samples_zero _).symm
  | succ n ih =>
    rw [PMF.samples_succ, ← ih]
    simp [times, List.replicate_succ]
    rfl

end QL.Cryptography.Process
