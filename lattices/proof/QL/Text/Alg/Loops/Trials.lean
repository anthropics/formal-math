/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Tail.Growth
public import QL.Prob.Coupling.Lifts
public import QL.Text.Alg.Law.Lawful
import QL.Text.Alg.Loops.Lists
import QL.Text.Alg.Loops.Attempts
import QL.Prob.Pmf.Bits

/-! # Loops as sequences of trials, for every upper expectation -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α β σ : Type}
  {E : Fn S} {ans : AllowedAnswers S} {t : Alg S α} {P Q : α → Prop} {x : ℝ≥0∞} {k : α → Alg S β}
  {μ : PMF α} {l : List β}

namespace Upper

variable (hE : Upper E ans)
include hE

theorem wp_mapA_cons (y : β) (f : β → Alg S α) (g : List α → ℝ≥0∞) :
    (mapA (y :: l) f).wp E 0 g = (f y).wp E 0 fun a => (mapA l f).wp E 0 fun u => g (a :: u) :=
  (Alg.wp_mapA_cons hE.good y g).trans (zero_add _)

theorem wp_mapA_nil (f : β → Alg S α) (g : List α → ℝ≥0∞) : (mapA [] f).wp E 0 g = g [] :=
  (Alg.wp_mapA_nil hE.good g).trans (zero_add _)

theorem wp_mapA_ofFn {N : ℕ} (x : Fin N → β) (f : β → Alg S α) :
    (mapA (List.ofFn x) f).wp E 0 = fun g => Expect.seq (fun j => (f (x j)).wp E 0) (g ∘ List.ofFn) := by
  funext g
  induction N generalizing g with
  | zero => exact hE.wp_mapA_nil f g
  | succ N ih =>
    simp only [List.ofFn_succ, hE.wp_mapA_cons, ih, Expect.seq, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    rfl

theorem wp_tab {ι : Type} [Enumeration ι] [DecidableEq ι] {N : ℕ} (e : Fin N ≃ ι) (he : Enumeration.list = List.ofFn e)
    (f : ι → Alg S α) : (tab f).wp E 0 = fun g => Expect.seq (fun j => (f (e j)).wp E 0) (g ∘ (· ∘ e.symm)) := by
  funext g
  have idx (i : ι) : (List.ofFn e).idxOf i = e.symm i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    simpa using (he ▸ Enumeration.nodup : (List.ofFn e).Nodup).idxOf_getElem j (by simp)
  rw [tab, wp_bind]
  refine (congrFun (he ▸ hE.wp_mapA_ofFn e f) _).trans (congrArg _ (funext fun a => ?_))
  simp [Enumeration.card, he, idx, Function.comp_def]

theorem wp_tries_zero (t : Alg S (Option α)) (g : Option α → ℝ≥0∞) : (tries 0 t).wp E 0 g = g none := by
  simp [tries, wp_forEachUntil_nil hE.good]

theorem wp_tries_succ (N : ℕ) (t : Alg S (Option α)) (g : Option α → ℝ≥0∞) :
    (tries (N + 1) t).wp E 0 g = t.wp E 0 fun o => o.elim ((tries N t).wp E 0 g) fun a => g (some a) :=
  wp_firstSome_cons hE.good () g

theorem wp_forEach_eq (k : β → σ → Alg S σ) (l : List β) (s : σ) :
    (forEach l s k).wp E 0 = Expect.rounds (fun x s => (k x s).wp E 0) l s := by
  funext g
  induction l generalizing s with
  | nil => exact (wp_forEach_nil hE.good g).trans (zero_add _)
  | cons x l ih => simp only [wp_forEach_cons hE.good, zero_add, Expect.rounds, ih]

theorem grows {t : Alg S σ} {I : σ → Prop} {len : σ → ℕ} {D : Set ℕ} {s : σ}
    (keep : t.Sure ans fun s' => I s' ∧ len s ≤ len s') (grow : len s ∈ D → (pr E t fun s' => ¬len s < len s') ≤ x) :
    Expect.Grows I len D x s (t.wp E 0) :=
  ⟨hE.affine, fun _ _ le => wp_mono hE.good fun s' o => le s' (keep s' o).1 (keep s' o).2, grow⟩

/-- The count `len` does not fall, and while it is in `D` it grows with conditional probability at least `p`, given the
earlier rounds: the comparison with independent trials. -/
theorem pr_forEach_le_successes {k : β → σ → Alg S σ} {I : σ → Prop} {len : σ → ℕ} {D : Set ℕ} {p : ℝ}
    (hD : IsLowerSet D) (hp : p ∈ Set.Icc 0 1)
    (keep : ∀ x ∈ l, ∀ s, I s → (k x s).Sure ans fun s' => I s' ∧ len s ≤ len s')
    (grow : ∀ x ∈ l, ∀ s, I s → len s ∈ D → (pr E (k x s) fun s' => ¬len s < len s') ≤ .ofReal (1 - p)) {s : σ}
    (hs : I s) :
    pr E (forEach l s k) (len · ∈ D) ≤ .ofReal (((PMF.bernoulliReal p).successes l.length).prob {j | len s + j ∈ D}) :=
  (congrFun (hE.wp_forEach_eq k l s) _).trans_le (Expect.pr_rounds_le hD
    (fun x hx s hs => (PMF.real_bernoulliReal hp).1.symm ▸ hE.grows (keep x hx s hs) (grow x hx s hs)) hs)

end Upper

/-! ## Choices that are made in advance may be made when they are needed -/

variable {O : ∀ x, PMF (S'.Answer x)} {run : ∀ x, Alg S (S'.Answer x)} (hE : Upper E ans)
  (hr : ∀ x, Law E (run x) (O x))
include hE hr

theorem Upper.wp_swap_subst {u : Alg S β} {t : Alg S' α} (h : Lawful (.one O) t) (g : β → α → ℝ≥0∞) :
    u.wp E 0 (fun b => (t.subst run).wp E 0 (g b)) ≤ (t.subst run).wp E 0 fun a => u.wp E 0 (g · a) :=
  have ⟨_, h⟩ := h
  hE.wp_swap (h.subst fun x _ => hr x) g

theorem Upper.wp_mapA_ahead {γ : Type} {l : List γ} {draw : γ → Alg S β} {f : β → Alg S' α} {now : γ → Alg S α}
    (ends : ∀ w, Lawful (.one O) (f w))
    (h : ∀ x g, (draw x).wp E 0 (fun w => ((f w).subst run).wp E 0 g) ≤ (now x).wp E 0 g) (g : List α → ℝ≥0∞) :
    (mapA l draw).wp E 0 (fun ω => ((mapA ω f).subst run).wp E 0 g) ≤ (mapA l now).wp E 0 g := by
  have hE' := hE.subst (h := run)
  induction l generalizing g with
  | nil => simp only [hE.wp_mapA_nil, wp_subst, hE'.wp_mapA_nil, le_refl]
  | cons x l ih =>
    simp only [hE.wp_mapA_cons, wp_subst, hE'.wp_mapA_cons] at ih h ⊢
    refine le_trans (wp_mono hE.good fun w _ => ?_) (h x _)
    refine le_trans ?_ (wp_mono hE'.good fun a _ => ih _)
    simpa only [wp_subst] using hE.wp_swap_subst hr (ends w) _

theorem Upper.wp_forEach_ahead {draw : ℕ → Alg S β} {f : β × ℕ → σ → Alg S' σ}
    (ends : ∀ x s, Lawful (.one O) (f x s)) (N a : ℕ) (s : σ) (g : σ → ℝ≥0∞) :
    (mapA (List.range' a N) draw).wp E 0 (fun ω => ((forEach (ω.zipIdx a) s f).subst run).wp E 0 g) ≤
      (forEach (List.range' a N) s fun i s => (draw i).bind fun w => (f (w, i) s).subst run).wp E 0 g := by
  have hE' := hE.subst (h := run)
  induction N generalizing a s with
  | zero => simp [hE.wp_mapA_nil, wp_subst, wp_forEach_nil hE.good, wp_forEach_nil hE'.good]
  | succ N ih =>
    simp only [List.range'_succ, hE.wp_mapA_cons, wp_forEach_cons hE.good, wp_bind, wp_subst, List.zipIdx_cons,
      wp_forEach_cons hE'.good, zero_add] at ih ⊢
    refine wp_mono hE.good fun w _ => le_trans ?_ (wp_mono hE'.good fun s' _ => ih _ s')
    simpa only [wp_subst] using hE.wp_swap_subst hr (ends (w, a) s) _

end QL.Alg
