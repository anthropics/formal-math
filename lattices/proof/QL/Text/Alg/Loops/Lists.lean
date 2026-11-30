/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Basic
public import QL.Text.Alg.Cost.Spends
public import QL.Comb.List.Related
import QL.Comb.List.Fold

/-! # One call for each member of a list -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β : Type} {ans : AllowedAnswers S} {L : Laws S} {E : Fn S} {ok : S.Query → Prop}
  {p : S.Query → ℝ≥0∞} {τ T : ℝ≥0∞} {l : List α} {f : α → Alg S β}

theorem Out.forEach {σ : Type} {s : σ} {f : α → σ → Alg S σ} {g : σ → α → σ}
    (h : ∀ x ∈ l, ∀ s, (f x s).Out ans (g s x)) : (forEach l s f).Out ans (l.foldl g s) := by
  induction l generalizing s with
  | nil => exact .stop rfl
  | cons x l ih => exact .more ⟨_, h x (by simp) s, rfl⟩ (ih fun y hy => h y (by simp [hy]))

theorem Out.mapA {g : α → β} (h : ∀ x ∈ l, (f x).Out ans (g x)) : (mapA l f).Out ans (l.map g) :=
  (List.foldl_concat_map g l []).trans (List.nil_append _) ▸ .forEach fun x hx _ => ⟨_, h x hx, rfl⟩

theorem out_mapA {y} (h : (mapA l f).Out ans y) : List.Forall₂ (fun x y => (f x).Out ans y) l y :=
  Sure.forEach (ans := ans) (f := fun x acc => (f x).bind fun y => pure (acc ++ [y]))
    (List.Forall₂ fun x y => (f x).Out ans y) .nil
    (fun _ _ _ _ _ h _ ⟨_, o, e⟩ => e ▸ List.rel_append h (.cons o .nil)) y h

theorem out_mapA_iff {y} : (mapA l f).Out ans y ↔ List.Forall₂ (fun x y => (f x).Out ans y) l y := by
  refine ⟨out_mapA, fun h => ?_⟩
  suffices ∀ acc, (forEach l acc fun x acc => (f x).bind fun y => pure (acc ++ [y])).Out ans (acc ++ y) from this []
  induction h with
  | nil => exact fun acc => .stop (congrArg _ (List.append_nil _))
  | cons o _ ih => exact fun acc => List.append_cons .. ▸ .more ⟨_, ⟨_, o, rfl⟩, rfl⟩ (ih _)

theorem Sure.mapA {P : α → β → Prop} (h : ∀ x ∈ l, (f x).Sure ans (P x)) :
    (mapA l f).Sure ans (List.Forall₂ P l) := by
  intro y o
  replace o := out_mapA o
  induction o with
  | nil => exact .nil
  | cons o _ ih => exact .cons (h _ (by simp) _ o) (ih fun x hx => h x (by simp [hx]))

theorem mem_mapA {y b} (h : (mapA l f).Out ans y) (hb : b ∈ y) : ∃ x ∈ l, (f x).Out ans b := by
  replace h := out_mapA h
  induction h with
  | nil => cases hb
  | cons o _ ih =>
    obtain rfl | hb := List.mem_cons.1 hb
    exacts [⟨_, .head _, o⟩, (ih hb).imp fun _ h => ⟨.tail _ h.1, h.2⟩]

theorem Sure.mapA_forall {P : β → Prop} (h : ∀ x ∈ l, (f x).Sure ans P) :
    (Alg.mapA l f).Sure ans fun y => y.length = l.length ∧ ∀ b ∈ y, P b :=
  fun _ o => ⟨(out_mapA o).length_eq.symm, fun _ hb => have ⟨x, hx, out⟩ := mem_mapA o hb; h x hx _ out⟩

theorem Asks.mapA (h : ∀ x ∈ l, (f x).Asks ans ok) : (mapA l f).Asks ans ok :=
  .forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    fun _ x _ _ e _ => (h x (by simp [e])).bind fun _ _ => .pure

theorem wp_mapA_nil (hE : E.Good ans) (F) : (mapA [] f).wp E τ F = τ + F [] := wp_forEach_nil hE F

theorem wp_mapA_cons (hE : E.Good ans) (x) (F) :
    (mapA (x :: l) f).wp E τ F = τ + (f x).wp E τ fun y => (mapA l f).wp E τ fun u => F (y :: u) := by
  have from_ (s : List β) (F) : (forEach l s fun x acc => (f x).bind fun y => pure (acc ++ [y])).wp E τ F =
      (mapA l f).wp E τ fun u => F (s ++ u) := by
    unfold mapA
    induction l generalizing s F with
    | nil => simp only [wp_forEach_nil hE, List.append_nil]
    | cons x l ih =>
      simp only [wp_forEach_cons hE, wp_bind, wp_pure, List.nil_append, ih (s ++ [_]), ih [_], List.append_assoc]
  simp only [mapA.eq_1 (x :: l), wp_forEach_cons hE, wp_bind, wp_pure, from_, List.nil_append, List.singleton_append]

theorem prob_mapA {P : α → β → Prop} {r : α → ℝ≥0∞} (h : ∀ x ∈ l, (f x).prob L (¬P x ·) ≤ r x) :
    (mapA l f).prob L (¬List.Forall₂ P l ·) ≤ (l.map r).sum :=
  prob_forEach_le (List.Forall₂ P) r .nil fun _ x _ _ e hu => (prob_bind_pure _).le.trans
    ((prob_mono fun _ _ n hy => n (List.rel_append hu (.cons hy .nil))).trans (h x (by simp [e])))

theorem Law.mapA {κ : α → PMF β} (h : ∀ x ∈ l, (f x).Dist L (κ x)) :
    (mapA l f).Dist L (l.mapM κ : PMF (List β)) := by
  induction l with
  | nil => exact fun F => (wp_mapA_nil (L.good 0) F).trans ((zero_add _).trans (Law.pure (E := L.fn 0) [] F))
  | cons x l ih =>
    have both := (h x (by simp)).bind fun y _ => (ih fun x hx => h x (by simp [hx])).map (y :: ·)
    exact fun F => (wp_mapA_cons (L.good 0) x F).trans ((zero_add _).trans (PMF.mapM_cons κ x l ▸ both F))

namespace Spends

variable {B : Type} [CommSemiring B] [PartialOrder B] [CanonicallyOrderedAdd B] [IsOrderedRing B]
  {p : S.Query → B} {τ r M : B} {P : α → β → Prop}

theorem mapA_sum (c : α → B) (h : ∀ x ∈ l, Spends ans ok L p τ (f x) (c x) (P x)) :
    Spends ans ok L p τ (mapA l f) ((l.map (c · + τ)).sum + τ) (List.Forall₂ P l) :=
  forEach_sum (List.Forall₂ P) c .nil fun _ x _ _ e hu =>
    (h x (by simp [e])).map fun _ hy => List.rel_append hu (.cons hy .nil)

theorem mapA (h : ∀ x ∈ l, Spends ans ok L p τ (f x) r (P x)) (hN : l.length ≤ M := by count_rounds) :
    Spends ans ok L p τ (mapA l f) (M * (r + τ) + τ) (List.Forall₂ P l) :=
  forEach (List.Forall₂ P) .nil
    (fun _ x _ _ e hu => (h x (by simp [e])).map fun _ hy => List.rel_append hu (.cons hy .nil)) hN

end Spends

theorem wp_mapA (h : ∀ x ∈ l, (f x).wp (L.fn p) τ 0 ≤ T) :
    (mapA l f).wp (L.fn p) τ 0 ≤ l.length * (T + τ) + τ := (Spends.mapA (ans := ⊤) fun x hx => .of_cost (h x hx)).cost

end QL.Alg
