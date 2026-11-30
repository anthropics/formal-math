/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Lists
public import QL.Prob.Tail.Rare
import QL.Prob.Measure.Pi

/-! # One call for each value of a counter -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β : Type} {ans : AllowedAnswers S} {L : Laws S} {E : Fn S} {ok : S.Query → Prop}
  {p : S.Query → ℝ≥0∞} {τ T r : ℝ≥0∞} {n : ℕ} {f : ℕ → Alg S β} {P : ℕ → β → Prop}

/-- The counter runs through `List.range n`. -/
theorem wp_collect (hE : E.Good ans) (F) : (collect n f).wp E τ F = (mapA (List.range n) f).wp E τ F := by
  have from_ (m c : ℕ) (l : List β) (e : c + m = n) : (loop (fun p : ℕ × List β => if p.1 < n then
      (f p.1).bind fun b => pure (.inl (p.1 + 1, b :: p.2)) else pure (.inr p.2.reverse)) (c, l)).wp E τ F =
        (mapA (List.range' c m) f).wp E τ fun u => F (l.reverse ++ u) := by
    induction m generalizing c l with
    | zero =>
      rw [wp_loop_eq hE, ite_eq_right (by omega), List.range'_zero, wp_mapA_nil hE, List.append_nil]
      rfl
    | succ m ih =>
      rw [wp_loop_eq hE, ite_eq_left (by omega), List.range'_succ, wp_mapA_cons hE]
      simp only [wp_bind, wp_pure, Sum.elim_inl, ih (c + 1) _ (by omega), List.reverse_cons, List.append_assoc,
        List.singleton_append]
  exact List.range_eq_range' ▸ from_ n 0 [] (zero_add n)

theorem Sure.collect (h : ∀ c < n, Sure ans (f c) (P c)) :
    Sure ans (collect n f) fun l => l.length = n ∧ ∀ c (hc : c < l.length), P c l[c] :=
  ((Sure.mapA fun c hc => h c (List.mem_range.1 hc)).of_wp_le fun _ => (wp_collect (good_on ..) _).le).mono
    fun l all => ⟨by simpa using all.length_eq.symm, fun c hc => by simpa using all.get (all.length_eq ▸ hc) hc⟩

theorem length_collect {l} (h : (collect n f).Out ans l) : l.length = n :=
  (Sure.collect (P := fun _ _ => True) (fun _ _ _ _ => trivial) l h).1

theorem mem_collect {l b} (h : (collect n f).Out ans l) (hb : b ∈ l) : ∃ c < n, (f c).Out ans b := by
  obtain ⟨length, outs⟩ := Sure.collect (P := fun c => (f c).Out ans) (fun _ _ _ => id) l h
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hb
  exact ⟨c, length ▸ hc, outs c hc⟩

theorem Asks.collect (h : ∀ c < n, Asks ans (f c) ok) : Asks ans (collect n f) ok :=
  (Asks.mapA fun c hc => h c (List.mem_range.1 hc)).of_wp_le fun _ => (wp_collect (good_on ..) _).le

theorem Abides.collect (h : ∀ c < n, Abides ans ok (f c) (P c)) :
    Abides ans ok (collect n f) fun l => l.length = n ∧ ∀ c (hc : c < l.length), P c l[c] :=
  ⟨.collect fun c hc => (h c hc).sure, .collect fun c hc => (h c hc).asks⟩

/-- The union bound over the rounds. -/
theorem prob_collect_le_sum {r : ℕ → ℝ≥0∞} (h : ∀ c < n, (f c).prob L (¬P c ·) ≤ r c) :
    ((collect n f).prob L fun l => ¬∀ c (hc : c < l.length), P c l[c]) ≤ ∑ c ∈ .range n, r c := by
  calc _ = (mapA (List.range n) f).prob L fun l => ¬∀ c (hc : c < l.length), P c l[c] := wp_collect (L.good 0) _
    _ ≤ (mapA (List.range n) f).prob L (¬List.Forall₂ P (List.range n) ·) :=
        prob_mono fun l _ bad good => bad fun c hc => by simpa using good.get (good.length_eq ▸ hc) hc
    _ ≤ ((List.range n).map r).sum := prob_mapA fun c hc => h c (List.mem_range.1 hc)
    _ = _ := by rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- Only the round `j` matters. -/
theorem prob_collect_at {j : ℕ} {Q : β → Prop} (h : (f j).prob L Q ≤ r) :
    ((collect n f).prob L fun l => ∃ y, l[j]? = some y ∧ Q y) ≤ r := by
  refine (prob_mono ?_).trans ((prob_collect_le_sum (P := fun c y => c = j → ¬Q y)
    (r := fun c => if c = j then r else 0) fun c _ => ?_).trans ?_)
  · rintro l - ⟨y, e, bad⟩ good
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact good j lt rfl bad
  · split_ifs with e
    · simpa [e]
    · exact (prob_eq_zero fun _ _ => by simp [e]).le
  · rw [Finset.sum_ite_eq']
    split_ifs
    exacts [le_rfl, zero_le]

theorem prob_collect_le (h : ∀ c < n, (f c).prob L (¬P c ·) ≤ r) :
    ((collect n f).prob L fun l => ¬∀ c (hc : c < l.length), P c l[c]) ≤ n * r :=
  (prob_collect_le_sum h).trans_eq (by simp)

/-- A map may be applied to each result at once, or to the list at the end. -/
theorem wp_collect_map (hE : E.Good ans) (g : α → β) (n : ℕ) (f : ℕ → Alg S α) (F : List β → ℝ≥0∞) :
    (collect n fun j => (f j).bind fun y => .pure (g y)).wp E τ F ≤ (collect n f).wp E τ fun l => F (l.map g) := by
  rw [wp_collect hE, wp_collect hE]
  induction List.range n generalizing F with
  | nil => simp [wp_mapA_nil hE]
  | cons c l ih =>
    rw [wp_mapA_cons hE, wp_mapA_cons hE]
    exact add_le_add_right (wp_mono hE fun y _ => ih _) τ

theorem Law.collect {κ : ℕ → PMF β} (h : ∀ c < n, (f c).Dist L (κ c)) :
    (collect n f).Dist L ((PMF.pi fun c : Fin n => κ c).map List.ofFn) := fun F =>
  (wp_collect (L.good 0) F).trans (PMF.mapM_range κ n ▸ Law.mapA (fun c hc => h c (List.mem_range.1 hc)) F)

theorem Law.samples {t : Alg S β} {μ : PMF β} (h : t.Dist L μ) : (Alg.collect n fun _ => t).Dist L (μ.samples n) :=
  collect (κ := fun _ => μ) fun _ _ => h

section
variable {B : Type} [CommSemiring B] [PartialOrder B] [CanonicallyOrderedAdd B] [IsOrderedRing B]
  {p : S.Query → B} {τ r M : B}

theorem Spends.collect (h : ∀ i < n, Spends ans ok L p τ (f i) r (P i)) (hN : n ≤ M := by count_rounds) :
    Spends ans ok L p τ (collect n f) (M * (r + τ) + τ) fun l => l.length = n ∧ ∀ i (hi : i < l.length), P i l[i] :=
  ⟨.collect fun i hi => (h i hi).toAbides, (wp_collect (L.good _) _).trans_le
    (mapA (fun i hi => h i (List.mem_range.1 hi)) (by simpa)).reading⟩

end

theorem wp_collect_le (h : ∀ c < n, (f c).wp (L.fn p) τ 0 ≤ T) :
    (collect n f).wp (L.fn p) τ 0 ≤ n * (T + τ) + τ := (Spends.collect (ans := ⊤) fun c hc => .of_cost (h c hc)).cost

open MeasureTheory in
/-- From a supermartingale to repeated calls. -/
theorem prob_collect_le_of_rare {q : S.Query} {J : ℕ} {Ω : Type} [MeasurableSpace Ω] {φ : S.Answer q → Ω}
    {law : PMF (S.Answer q) → Measure Ω} (hlaw : ∀ ν f, Measurable f → ∫⁻ o, f o ∂law ν = ∑' a, ν a * f (φ a)) {A c}
    (h : Rare (law '' L q) J A c) {P : List (S.Answer q) → Prop} (hP : ∀ (ν : Fin J → PMF (S.Answer q)) x,
      (∀ j, ν j ∈ L q ∧ ν j (x j) ≠ 0) → P (List.ofFn x).reverse → A (law ∘ ν) (φ ∘ x)) :
    (collect J fun _ => .ask q).prob L P ≤ c := by
  obtain ⟨F, m, step, z, last⟩ := h
  let I (k) (l : List (S.Answer q)) (y : (Fin k → PMF (S.Answer q)) × (Fin k → S.Answer q)) :=
    l = .ofFn y.2 ∧ ∀ j, y.1 j ∈ L q ∧ y.1 j (y.2 j) ≠ 0
  let X (p : ℕ × List (S.Answer q)) := ⨅ (y) (_ : I p.1 p.2 y), F p.1 (law ∘ y.1) (φ ∘ y.2)
  refine (wp_loop_le_of_inv (L.good 0) (·.1 ≤ J) X J.zero_le ?_ ?_).trans
    ((iInf₂_le (finZeroElim, finZeroElim) ⟨rfl, finZeroElim⟩).trans (z ..))
  · rintro ⟨k, x⟩ _ - o
    split_ifs at o with lt
    exacts [have ⟨_, _, e⟩ := o; by cases e; exact lt, nomatch o]
  rintro ⟨k, _⟩ le
  rw [zero_add, wp_ite]
  refine le_iInf₂ fun ⟨μ, x⟩ ⟨e, ok⟩ => ?_
  split_ifs with lt
  · refine (Laws.fn_le fun ν hν => le_trans (ENNReal.tsum_le_tsum fun a => ?_) ((hlaw ν _
      ((m ..).comp (measurable_finCons _))).ge.trans (step k _ _ _ ⟨ν, hν, rfl⟩))).trans_eq (zero_add _)
    by_cases ha : ν a = 0
    · simp [ha]
    exact mul_le_mul_right ((iInf₂_le (Fin.cons ν μ, Fin.cons a x) ⟨by simpa using e, Fin.cases ⟨hν, ha⟩ ok⟩).trans_eq
      (by simp only [Fin.comp_cons, Function.comp_apply])) _
  · obtain rfl : k = J := le.antisymm (not_lt.1 lt)
    simp only [wp_pure, Sum.elim_inr]
    split_ifs with bad
    exacts [last _ _ (hP μ x ok (e ▸ bad)), zero_le]

end QL.Alg
