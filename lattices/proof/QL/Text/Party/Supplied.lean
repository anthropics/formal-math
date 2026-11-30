/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Tape
import QL.Text.Party.Laws
import QL.Prob.Test.Planted
public import QL.Prob.Distance.Average

/-! # Parties that are supplied with samples, and repeated attempts -/

public section

namespace QL.Cryptography.Process

/-! ## A second oracle, for samples -/

variable {S : Interface} {α J V V' : Type}

/-- The oracles of both. -/
@[expose] def both {S' : Interface} (K : ∀ q, PMF (S.Answer q)) (K' : ∀ q, PMF (S'.Answer q)) :
    ∀ q, PMF ((S ⊞ S').Answer q) :=
  Sum.rec K K'

/-- The queries to the second oracle are counted. -/
@[expose] def onRight {S' : Interface} : (S ⊞ S').Query → ℕ := Sum.elim (fun _ => 0) fun _ => 1

/-- The queries `j` for samples are answered by the unused members of the list `ξ j`. -/
@[expose] def feed [DecidableEq J] [Zero V] (t : Process (S ⊞ functionInterface J V) α) (ξ : J → List V) :
    Process S α :=
  (t.simulate (S := S ⊞ functionInterface J V) (fun
    | .inl q, ξ => (query q).bind fun a => ret (a, ξ)
    | .inr j, ξ => ret ((ξ j).headD 0, Function.update ξ j (ξ j).tail)) ξ).bind fun r => ret r.1

/-- The samples for `t` are obtained by the transformation `f`. -/
@[expose] def through (t : Process (S ⊞ functionInterface Unit V) α) (f : V' → PMF V) :
    Process (S ⊞ functionInterface Unit V') α :=
  t.subst (S := S ⊞ functionInterface Unit V) fun
    | .inl y => query (S := S ⊞ functionInterface Unit V') (.inl y)
    | .inr _ => (query (S := S ⊞ functionInterface Unit V') (.inr ())).bind fun x => lift (f x)

theorem call_through (t : Process (S ⊞ functionInterface Unit V) α) (f : V' → PMF V) (K) (μ : PMF V') :
    (t.through f).call (both (S' := functionInterface Unit V') K fun _ => μ) =
      t.call (both (S' := functionInterface Unit V) K fun _ => μ.bind f) := by
  rw [through, call_subst]
  congr 1
  funext q
  cases q <;> simp [both]

theorem Costs.through_right {t : Process (S ⊞ functionInterface Unit V) α} {c} (h : t.Costs onRight c)
    (f : V' → PMF V) :
    (t.through f).Costs onRight c :=
  costs_subst h fun
    | .inl _ => .query le_rfl
    | .inr _ => (Costs.query (n := 1) le_rfl).bind (n := 0) fun _ _ => .lift

theorem tv_call_both_le {t : Process (S ⊞ functionInterface Unit V) α} {N} (h : t.Costs onRight N) (K) (μ ν : PMF V) :
    (t.call (both (S' := functionInterface Unit V) K fun _ => μ)).totalVariation
      (t.call (both (S' := functionInterface Unit V) K fun _ => ν)) ≤
      N * μ.totalVariation ν := by
  rw [call_eq_run, call_eq_run]
  refine (PMF.tv_map_le ..).trans (tv_run_le_costs h (μ.tv_nonneg ν) (fun q _ => (PMF.tv_map_le ..).trans ?_) _)
  cases q <;> simp [both, onRight]

private theorem pi_samples_succ [Fintype J] [DecidableEq J] (μ : J → PMF V) {c : J → ℕ} {j : J} (h : 1 ≤ c j) :
    (PMF.pi fun i => (μ i).samples (c i)) = (μ j).bind fun a =>
      (PMF.pi fun i => (μ i).samples (Function.update c j (c j - 1) i)).map fun ξ =>
        Function.update ξ j (a :: ξ j) := by
  rw [PMF.pi_eq_bind_pure _ j, PMF.pi_eq_bind_pure (fun i => (μ i).samples (Function.update c j (c j - 1) i)) j,
    ← Nat.sub_add_cancel h,
    PMF.samples_succ]
  same_draws [Function.update_self, Nat.add_sub_cancel] with a l
  have e (ξ : J → List V) :
      Function.update ξ j (a :: ξ j) = fun i => Function.update (fun _ => id) j (a :: ·) i (ξ i) := by
    funext i
    by_cases e : i = j <;> simp [e]
  simp only [e, PMF.map_pi]
  congr 1
  funext i
  rcases eq_or_ne i j with rfl | e
  · simp [PMF.pure_map]
  · simp [e, PMF.map_id]

private theorem call_feed_of_le [Fintype J] [DecidableEq J] [Zero V] {t : Process (S ⊞ functionInterface J V) α} {N : ℕ}
    (h : t.Costs onRight N) (K) (μ : J → PMF V) (c : J → ℕ) (hc : ∀ j, N ≤ c j) :
    ((PMF.pi fun j => (μ j).samples (c j)).bind fun ξ => (t.feed ξ).call K) =
      t.call (both (S' := functionInterface J V) K μ) := by
  induction t generalizing N c with
  | ret a => simp [feed, simulate]
  | draw ν k ih =>
    refine (PMF.bind_comm ..).trans (PMF.bind_congr_support fun a ha => ih a (h a ha) c hc)
  | ask q k ih =>
    rcases q with q | j
    · exact (PMF.bind_comm ..).trans (congrArg _ (funext fun a => ih a (h.2 a) c hc))
    · rw [pi_samples_succ μ (h.1.trans (hc j)), PMF.bind_bind]
      refine congrArg _ (funext fun a => ?_)
      rw [← ih a (h.2 a) (Function.update c j (c j - 1)) fun i => ?_, PMF.bind_map]
      · simp [feed, simulate, Function.comp_def]
      · have := hc i
        change N - 1 ≤ _
        grind

/-- Samples that are drawn beforehand are as good as fresh ones. -/
theorem call_feed [Fintype J] [DecidableEq J] [Zero V] {t : Process (S ⊞ functionInterface J V) α} {N : ℕ}
    (h : t.Costs onRight N) (K) (μ : J → PMF V) :
    ((PMF.pi fun j => (μ j).samples N).bind fun ξ => (t.feed ξ).call K) =
      t.call (both (S' := functionInterface J V) K μ) :=
  call_feed_of_le h K μ _ fun _ => le_rfl

/-! ## Images of results -/

theorem pr_call_map {β : Type} (t : Process S α) (g : α → β) (K) (A : Set β) :
    ((t.bind fun a => ret (g a)).call K).prob A = (t.call K).prob (g ⁻¹' A) := by
  rw [call_bind]
  exact PMF.pr_map _ g _

theorem pr_run_map {β σ : Type} (t : Process S α) (g : α → β) (O : ∀ q, σ → PMF (S.Answer q × σ)) (s : σ)
    (P : β → Prop) : ((t.bind fun a => ret (g a)).run O s).prob {r | P r.1} = (t.run O s).prob {r | P (g r.1)} := by
  rw [run_bind]
  exact PMF.pr_map _ (fun r : α × σ => (g r.1, r.2)) _

/-- All results lie in `A` only if the one for `x` does. -/
theorem pr_run_mapM_le {β σ : Type} {f : α → Process S β} {l : List α} {x} (hx : x ∈ l)
    {O : ∀ q, σ → PMF (S.Answer q × σ)} {A : Set β} {c : ℝ} (h : ∀ s, ((f x).run O s).prob {r | r.1 ∈ A} ≤ c) (s) :
    ((l.mapM f).run O s).prob {r | ∀ y ∈ r.1, y ∈ A} ≤ c := by
  induction l generalizing s with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.mapM_cons, bind_eq, pure_eq, run_bind, run_ret]
    have e (r : β × σ) :
        (((l.mapM f).run O r.2).bind fun r' => PMF.pure (r.1 :: r'.1, r'.2)).prob {r | ∀ y ∈ r.1, y ∈ A} =
        ((l.mapM f).run O r.2).prob {r' | r.1 ∈ A ∧ ∀ y ∈ r'.1, y ∈ A} :=
      (PMF.pr_map _ (fun r' : List β × σ => (r.1 :: r'.1, r'.2)) _).trans (by simp)
    obtain rfl | hx := List.mem_cons.1 hx
    · refine (PMF.pr_bind_le _ _ (b := 1) (c := 0) (S := {r | r.1 ∈ A}) (fun r _ => by simpa using PMF.pr_le_one ..)
        fun r hr => ?_).trans (by simpa using h s)
      simp [e, show r.1 ∉ A from hr]
    · simpa using PMF.pr_bind_le _ _ (b := 0) (c := c) (S := ∅) nofun fun r _ =>
        (e r).trans_le ((PMF.pr_mono _ fun _ h => h.2).trans (ih hx r.2))

/-! ## Repeated attempts -/

/-- Repetition until the first acceptance. -/
theorem acc_iter_accept (t : Process S Bool) (K) (j : ℕ) :
    acceptProbability ((iter (fun _ b => if b then ret true else t) false j).call K) =
      1 - (1 - acceptProbability (t.call K)) ^ j := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    have two_values (μ : PMF Bool) (f : Bool → ℝ) :
        μ.expectation f = acceptProbability μ * f true + (1 - acceptProbability μ) * f false := by
      have rejects := μ.pr_compl {true}
      rw [Bool.compl_singleton] at rejects
      simp_all [PMF.expectation, acceptProbability]
    rw [iter, call_bind, acc_bind, two_values, ih]
    simp [pow_succ]
    ring

section
variable {X : Type} {κ : ℕ} {f : ℕ → Option X → Process S (Option X)} {K : ∀ q, PMF (S.Answer q)}
  (hf : ∀ t x, f t (some x) = ret (some x))
include hf

/-- Attempts until one succeeds: the result lies in `A` only if that of some attempt does. -/
theorem pr_iter_le_of_attempts {A : Set (Option X)} {δ : ℝ} (hA : none ∉ A)
    (h : ∀ t, ((f t none).call K).prob A ≤ δ) (T : ℕ) : ((iter f none T).call K).prob A ≤ T * δ := by
  have hδ := (PMF.pr_nonneg ..).trans (h 0)
  refine pr_iter_le hδ ⊤ trivial hA (fun _ _ _ _ _ _ => trivial) ?_
  rintro t (_ | x) - - hx
  exacts [h t, by simpa [hf, PMF.pr_pure, hx]]

private theorem pr_iter_succ_le (T : ℕ) :
    ((iter f none (T + 1)).call K).prob {none} ≤ ((f T none).call K).prob {none} * ((iter f none T).call K).prob
      {none} := by
  rw [iter, call_bind]
  refine (PMF.pr_bind_le (S := {none}) (c := 0) _ _ (fun _ e => e ▸ (zero_add _).ge) ?_).trans_eq (zero_add _)
  rintro (_ | x) hx
  exacts [(hx rfl).elim, by simp [hf, PMF.real]]

/-- All attempts fail only if `κ` consecutive ones do. -/
theorem pr_iter_none_le {t₀ T : ℕ} (h : ∀ i < κ, ((f (t₀ + i) none).call K).prob {none} ≤ 1 / 2)
    (le : t₀ + κ ≤ T) :
    ((iter f none T).call K).prob {none} ≤ 1 / 2 ^ κ := by
  refine (antitone_nat_of_succ_le (f := fun T => ((iter f none T).call K).prob {none})
    (fun T => (pr_iter_succ_le hf T).trans
    (mul_le_of_le_one_left (PMF.pr_nonneg ..) (PMF.pr_le_one ..))) le).trans ?_
  clear le
  induction κ with
  | zero => exact (PMF.pr_le_one ..).trans_eq (by simp)
  | succ κ ih =>
    refine (pr_iter_succ_le hf _).trans ((mul_le_mul (h κ (by omega)) (ih fun i hi => h i (by omega)) (PMF.pr_nonneg ..)
      (by norm_num)).trans_eq (by ring))

end

end QL.Cryptography.Process
