/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Sym.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QL.Tactic.Small
import Mathlib.Data.Fintype.CardEmbedding

/-! # Shapes of even cycles [BvH16, Lemmas 2.5, 2.6 and Section 3.1]

A cycle in the complete graph is its vertex sequence. The vertices are colored; one color gives the symmetric case, two
colors give the complete bipartite graph of the rectangular case. -/

public section

namespace QL.Cycles

open Finset

variable {α β C I E : Type} {q : ℕ}

/-- The `q + 1` edges of the cycle `u` in the complete graph with loops. -/
@[expose] def loop (u : Fin (q + 1) → α) (k : Fin (q + 1)) : Sym2 α := s(u (k - 1), u k)

/-- The product, over all edges, of `γ` at the number of visits of the edge. -/
@[expose] def weight [Fintype I] [Fintype E] [DecidableEq E] (γ : ℕ → ℝ) (e : I → E) : ℝ :=
  ∏ x, γ #{i | e i = x}

/-- The shape of a vertex sequence: for each time, the first time at which the same vertex is visited. -/
private def shape [DecidableEq α] (u : Fin (q + 1) → α) (k : Fin (q + 1)) : Fin (q + 1) :=
  (univ.filter (u · = u k)).min' ⟨k, by simp⟩

section Shape
variable [DecidableEq α] [DecidableEq β] {u : Fin (q + 1) → α} {j k : Fin (q + 1)}

private theorem shape_le (h : u j = u k) : shape u k ≤ j := min'_le _ _ (by simpa)

private theorem apply_shape (u : Fin (q + 1) → α) (k) : u (shape u k) = u k :=
  (mem_filter.1 (min'_mem (univ.filter (u · = u k)) ⟨k, by simp⟩)).2

private theorem shape_congr {v : Fin (q + 1) → β} (h : ∀ i j, u i = u j ↔ v i = v j) : shape u = shape v := by
  funext k; simp only [shape, h]

private theorem shape_eq_iff : shape u j = shape u k ↔ u j = u k :=
  ⟨fun h => by rw [← apply_shape u j, h, apply_shape u k], fun h => by simp only [shape, h]⟩

private theorem shape_idem (u : Fin (q + 1) → α) (k) : shape u (shape u k) = shape u k :=
  shape_eq_iff.2 (apply_shape u k)

/-- Lemma 2.6: a sequence of given shape and colors is defined by its distinct vertices of each color. -/
private theorem card_shape [Fintype β] [Fintype C] [DecidableEq C] (col : α → C) (col' : β → C) (u : Fin (q + 1) → α) :
    ∏ c, (#{j | col' j = c}).descFactorial (#{k | shape u k = k ∧ col (u k) = c}) ≤
      #{w : Fin (q + 1) → β | (shape w, col' ∘ w) = (shape u, col ∘ u)} := by
  let T := ∀ c, {k // shape u k = k ∧ col (u k) = c} ↪ {j // col' j = c}
  have card : Fintype.card T = ∏ c, (#{j | col' j = c}).descFactorial (#{k | shape u k = k ∧ col (u k) = c}) := by
    simp [T, Fintype.card_subtype]
  have eq_iff (f : T) {c c'} (a b) : (f c a).1 = (f c' b).1 ↔ a.1 = b.1 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl : c = c' := by rw [← (f c a).2, h, (f c' b).2]
      rw [(f c).injective (Subtype.ext h)]
    · obtain rfl : c = c' := by rw [← a.2.2, h, b.2.2]
      rw [Subtype.ext h]
  rw [← card, ← card_univ]
  refine card_le_card_of_injOn (fun f k => f (col (u k)) ⟨shape u k, shape_idem u k, congrArg col (apply_shape u k)⟩)
    (fun f _ => ?_) fun f _ g _ h => ?_
  · simpa using ⟨shape_congr fun i j => by simp [eq_iff, shape_eq_iff], funext fun k => (f _ _).2⟩
  · ext c ⟨k, hk, rfl⟩
    simpa [hk] using congrFun h k

private theorem pow_le_descFactorial {C : ℝ} (hC : 0 ≤ C) {n m : ℕ} (h : C + m ≤ n + 1) :
    C ^ m ≤ n.descFactorial m := by
  have hm : m ≤ n + 1 := by exact_mod_cast (le_add_of_nonneg_left hC).trans h
  refine le_trans (b := ((n + 1 - m : ℕ) : ℝ) ^ m) (pow_le_pow_left₀ hC ?_ m)
    (mod_cast Nat.pow_sub_le_descFactorial n m)
  push_cast [hm]; linarith

/-- The end of the proof of Proposition 2.1: `r (r - 1) ⋯ (r - m + 1) ≥ r A^(m - 1)`, for each color. -/
private theorem mul_prod_le_card_shape [Fintype β] [Fintype C] [DecidableEq C] (col : α → C) (col' : β → C) {A : C → ℝ}
    (hA : ∀ c, 0 ≤ A c) (u : Fin (q + 1) → α) (hr : ∀ c, A c + #{k | k ≠ 0 ∧ shape u k = k} ≤ #{j | col' j = c}) :
    #{j | col' j = col (u 0)} * ∏ k with k ≠ 0 ∧ shape u k = k, A (col (u k)) ≤
      #{w : Fin (q + 1) → β | (shape w, col' ∘ w) = (shape u, col ∘ u)} := by
  refine le_trans ?_ (Nat.cast_le.2 (card_shape col col' u))
  rw [← prod_fiberwise' _ (col <| u ·), ← Fintype.prod_ite_eq (col (u 0)) fun c => (#{j | col' j = c} : ℝ),
    ← prod_mul_distrib, Nat.cast_prod]
  refine prod_le_prod₀ (fun c _ => by have := hA c; positivity) fun c _ => ?_
  have first : shape u 0 = 0 := Fin.le_zero_iff.1 (shape_le rfl)
  have few : A c + #{k ∈ {k | k ≠ 0 ∧ shape u k = k} | col (u k) = c} ≤ #{j | col' j = c} :=
    le_trans (by gcongr; exact filter_subset ..) (hr c)
  have times : #{k | shape u k = k ∧ col (u k) = c} =
      #{k ∈ {k | k ≠ 0 ∧ shape u k = k} | col (u k) = c} + if col (u 0) = c then 1 else 0 := by
    simp only [card_filter, sum_filter, Fin.sum_univ_succ]
    simp [first, add_comm, ite_and]
  rw [prod_const, times]
  generalize #{j | col' j = c} = r at few
  split_ifs
  · obtain _ | r := r
    · simp
    rw [Nat.succ_descFactorial_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_descFactorial (hA c) (mod_cast few)) (by positivity)
  · simpa using pow_le_descFactorial (hA c) (few.trans (le_add_of_nonneg_right zero_le_one))

end Shape

private theorem weight_eq [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] {γ : ℕ → ℝ} (h0 : γ 0 = 1)
    (e : I → E) :
    weight γ e = ∏ A ∈ univ.image fun i => univ.filter (e · = e i), γ #A := by
  rw [weight, ← prod_subset (subset_univ (univ.image e)) fun x _ hx => by
    rw [card_eq_zero.2 (by simpa [filter_eq_empty_iff] using hx), h0]]
  refine prod_nbij (fun x => univ.filter (e · = x)) (by simp) ?_ ?_ (by simp)
  · rintro _ hx y - h
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    simpa using Finset.ext_iff.1 h i
  · intro A hA
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    exact ⟨e i, by simp, rfl⟩

/-- Only even cycles count. -/
private theorem even_of_weight_ne_zero [Fintype I] [Fintype E] [DecidableEq E] {γ : ℕ → ℝ}
    (hodd : ∀ i, Odd i → γ i = 0) {e : I → E} (h : weight γ e ≠ 0) (x : E) : Even #{i | e i = x} :=
  Nat.not_odd_iff_even.1 fun odd => h (prod_eq_zero (mem_univ x) (hodd _ odd))

/-- Two sums whose weights depend only on the shape are compared shape by shape. -/
private theorem sum_le_of_shapes {X Y S : Type} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S] {p : X → S}
    {p' : Y → S} {W : S → ℝ} (hW : ∀ s, 0 ≤ W s) {f : X → ℝ} {r n : ℝ} (hn : 0 ≤ n)
    (h : ∀ x₀, W (p x₀) ≠ 0 → r * ∑ x with p x = p x₀, f x ≤ n * #{y | p' y = p x₀}) :
    r * ∑ x, f x * W (p x) ≤ n * ∑ y, W (p' y) := by
  rw [← sum_fiberwise univ p, ← sum_fiberwise univ p', mul_sum, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [sum_congr rfl fun x hx => congrArg (f x * W ·) (mem_filter.1 hx).2,
    sum_congr rfl fun y hy => congrArg W (mem_filter.1 hy).2, ← sum_mul, sum_const, nsmul_eq_mul, ← mul_assoc,
    ← mul_assoc]
  rcases eq_or_ne (W s) 0 with zero | ne
  · simp [zero]
  refine mul_le_mul_of_nonneg_right ?_ (hW s)
  obtain empty | ⟨x₀, mem⟩ := (univ.filter (p · = s)).eq_empty_or_nonempty
  · rw [empty, sum_empty, mul_zero]
    positivity
  obtain rfl := (mem_filter.1 mem).2
  exact h x₀ ne

/-- In an even cycle each edge is visited at least twice. -/
private theorem two_le_visits [Fintype I] [DecidableEq E] {e : I → E} (he : ∀ x, Even #{i | e i = x}) (i : I) :
    2 ≤ #{j | e j = e i} := by
  obtain ⟨m, hm⟩ := he (e i)
  have : 0 < #{j | e j = e i} := card_pos.2 ⟨i, by simp⟩
  omega

/-- Lemma 2.5, the first estimate, for a set `J` of times at which distinct edges are visited. -/
private theorem prod_le_sq [Fintype I] [Fintype E] [DecidableEq E] {e : I → E} (he : ∀ x, Even #{i | e i = x})
    {b : E → ℝ} (hb : ∀ x, |b x| ≤ 1) {J : Finset I} (hJ : Set.InjOn e J) : ∏ i, b (e i) ≤ ∏ i ∈ J, b (e i) ^ 2 := by
  have h1 (x k) : |b x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (hb x)
  calc _ ≤ ∏ x, |b x| ^ #{i | e i = x} := by
        rw [← prod_fiberwise' univ e]
        simpa [abs_prod] using le_abs_self (∏ x, b x ^ #{i | e i = x})
    _ ≤ ∏ x ∈ J.image e, |b x| ^ #{i | e i = x} :=
        prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun _ _ => by positivity) fun x _ _ => h1 _ _
    _ ≤ ∏ x ∈ J.image e, b x ^ 2 := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun x hx => ?_
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        rw [← sq_abs]
        exact pow_le_pow_of_le_one (abs_nonneg _) (hb _) (two_le_visits he i)
    _ = _ := prod_image hJ

/-- Summing a product whose `k`-th factor reads only the times up to `k`, from the last time backward. -/
private theorem sum_prod_le [Fintype E] [Nonempty E] : ∀ {N : ℕ} (h : Fin N → (Fin N → E) → E → ℝ) (S : Fin N → ℝ),
    (∀ k w w', (∀ j < k, w j = w' j) → h k w = h k w') → (∀ k w c, 0 ≤ h k w c) → (∀ k w, ∑ c, h k w c ≤ S k) →
    ∑ w : Fin N → E, ∏ k, h k w (w k) ≤ ∏ k, S k
  | 0, _, _, _, _, _ => by simp
  | N + 1, h, S, hp, h0, hS => by
    obtain ⟨c₀⟩ := ‹Nonempty E›
    have key (k w c) : h k (Fin.snoc w c) = h k (Fin.snoc w c₀) := hp _ _ _ fun j hj => by
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans_le k.le_last).ne
      simp
    have ih := sum_prod_le (fun k w => h k.castSucc (Fin.snoc w c₀)) (fun k => S k.castSucc)
      (fun k w w' hw => hp _ _ _ fun j hj => by
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans k.castSucc_lt_last).ne
        simpa using hw j (by simpa using hj)) (fun _ _ => h0 _ _) fun _ _ => hS _ _
    rw [← (Fin.snocEquiv fun _ => E).sum_comp, Fintype.sum_prod_type_right, Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, key, ← mul_sum]
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hS _ _) (prod_nonneg fun _ _ => h0 _ _ _)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right ih ((sum_nonneg fun _ _ => h0 _ _ _).trans (hS _ fun _ => c₀))

/-! ## The comparison -/

variable [DecidableEq α] {b : Sym2 α → ℝ}

/-- The edges that lead to a new vertex are distinct. -/
private theorem injOn_loop (u : Fin (q + 1) → α) : Set.InjOn (loop u) ({k | k ≠ 0 ∧ shape u k = k} : Finset _) := by
  have pred_lt {k : Fin (q + 1)} (h : k ≠ 0) : k - 1 < k := Fin.sub_one_lt_iff.2 (Fin.pos_iff_ne_zero.2 h)
  intro j hj k hk h
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj hk
  obtain ⟨-, h⟩ | ⟨h₁, h₂⟩ := Sym2.eq_iff.1 h
  · rw [← hj.2, ← hk.2, shape_eq_iff.2 h]
  · have k_lt : k < j := (hk.2 ▸ shape_le h₁ : k ≤ j - 1).trans_lt (pred_lt hj.1)
    have j_lt : j < k := (hj.2 ▸ shape_le h₂.symm : j ≤ k - 1).trans_lt (pred_lt hk.1)
    exact absurd k_lt j_lt.not_gt

/-- An even cycle of length `2p` visits at most `p + 1` distinct vertices. -/
private theorem two_mul_card_le {u : Fin (q + 1) → α} (he : ∀ y, Even #{i | loop u i = y}) :
    2 * #{k | k ≠ 0 ∧ shape u k = k} ≤ q + 1 := by
  calc _ = 2 * #(image (loop u) {k | k ≠ 0 ∧ shape u k = k}) := by rw [card_image_of_injOn (injOn_loop u)]
    _ ≤ 2 * #(univ.image (loop u)) := by gcongr; exact subset_univ _
    _ ≤ #(univ : Finset (Fin (q + 1))) := mul_card_image_le_card _ 2 fun y hy => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hy
        exact two_le_visits he i
    _ = q + 1 := card_fin _

variable [Fintype α]

/-- The edge counts depend only on the shape. -/
private theorem weight_loop {γ : ℕ → ℝ} (h0 : γ 0 = 1) (u : Fin (q + 1) → α) :
    weight γ (loop u) = weight γ (loop (shape u)) := by
  simp only [weight_eq h0, loop, Sym2.eq_iff, shape_eq_iff]

variable [Nonempty α] [DecidableEq C] {col : α → C} {A : C → ℝ}

/-- Lemma 2.5, the second estimate. -/
private theorem sum_new_le (hA : ∀ i c, ∑ j with col j = c, b s(i, j) ^ 2 ≤ A c) {s : Fin (q + 1) → Fin (q + 1)}
    (hs : ∀ k, s k ≤ k) (κ : Fin (q + 1) → C) :
    ∑ u : Fin (q + 1) → α with (shape u, col ∘ u) = (s, κ), ∏ k with k ≠ 0 ∧ s k = k, b (loop u k) ^ 2 ≤
      #{i | col i = κ 0} * ∏ k with k ≠ 0 ∧ s k = k, A (κ k) := by
  let h (k : Fin (q + 1)) (w : Fin (q + 1) → α) (c : α) : ℝ :=
    if k = 0 then if col c = κ 0 then 1 else 0
    else if s k = k then if col c = κ k then b s(w (k - 1), c) ^ 2 else 0 else if c = w (s k) then 1 else 0
  have h0 (k w c) : 0 ≤ h k w c := by simp only [h]; positivity
  have H := sum_prod_le h (fun k => if k = 0 then (#{i | col i = κ 0} : ℝ) else if s k = k then A (κ k) else 1)
    (fun k w w' hw => ?_) h0 fun k w => ?_
  · refine le_trans ?_ (H.trans_eq ?_)
    · refine (sum_le_sum fun u hu => le_of_eq ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => h0 _ _ _)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.1 hu).2
      rw [prod_filter]
      refine prod_congr rfl fun k _ => ?_
      by_cases k = 0 <;> simp [h, loop, apply_shape, *]
    · simp [Fin.prod_univ_succ, prod_filter]
  · funext c
    have h1 : k ≠ 0 → w (k - 1) = w' (k - 1) := fun h => hw _ (Fin.sub_one_lt_iff.2 (Fin.pos_iff_ne_zero.2 h))
    have h2 : s k ≠ k → w (s k) = w' (s k) := fun h => hw _ ((hs k).lt_of_ne h)
    simp only [h]; split_ifs <;> simp_all
  · simp only [h]; split_ifs <;> simp [← sum_filter, hA]

/-- The comparison of [BvH16, Proposition 2.1 and Section 3.1], for the sums over the cycles of length `2p` that start
at the color `c₀`; `γ i` stands for the `i`-th moment of the entries, and `ϖ` is `1` at the pairs of colors that
occur. -/
theorem sum_loops_le [Fintype β] [DecidableEq β] [Fintype C] {col' : β → C} {ϖ : Sym2 C → ℝ} {γ : ℕ → ℝ}
    (h0 : γ 0 = 1) (hγ : ∀ i, 0 ≤ γ i) (hodd : ∀ i, Odd i → γ i = 0) (hb : ∀ x, |b x| ≤ 1) (hϖ : ∀ x, 0 ≤ ϖ x)
    (occurs : ∀ x, b x * ϖ (x.map col) = b x) (hA : ∀ i c, ∑ j with col j = c, b s(i, j) ^ 2 ≤ A c) {p : ℕ}
    (hp : q + 1 = 2 * p) (hr : ∀ c, A c + p ≤ #{j | col' j = c}) (c₀ : C) :
    #{j | col' j = c₀} * ∑ u : Fin (q + 1) → α with col (u 0) = c₀, (∏ i, b (loop u i)) * weight γ (loop u) ≤
      #{i | col i = c₀} *
        ∑ u : Fin (q + 1) → β with col' (u 0) = c₀, (∏ i, ϖ ((loop u i).map col')) * weight γ (loop u) := by
  have A0 (c) : 0 ≤ A c := (sum_nonneg fun _ _ => sq_nonneg _).trans (hA (Classical.arbitrary α) c)
  have colors {δ : Type} (c : δ → C) (u : Fin (q + 1) → δ) (i) : loop (c ∘ u) i = (loop u i).map c := rfl
  let W (s : (Fin (q + 1) → Fin (q + 1)) × (Fin (q + 1) → C)) :=
    if s.2 0 = c₀ then (∏ i, ϖ (loop s.2 i)) * weight γ (loop s.1) else 0
  have W0 (s) : 0 ≤ W s := by
    simp only [W, weight]
    split_ifs
    exacts [mul_nonneg (prod_nonneg fun _ _ => hϖ _) (prod_nonneg fun _ _ => hγ _), le_rfl]
  have shapes := sum_le_of_shapes (p := fun u => (shape u, col ∘ u)) (p' := fun w => (shape w, col' ∘ w)) W0
    (f := fun u => ∏ i, b (loop u i)) (r := #{j | col' j = c₀}) (n := #{i | col i = c₀}) (by positivity) fun u₀ ne => ?_
  · simp only [W, mul_ite, mul_zero, ← sum_filter, ← weight_loop h0, ← mul_assoc, ← prod_mul_distrib] at shapes
    simpa only [colors, occurs] using! shapes
  obtain ⟨(rfl : col (u₀ 0) = c₀), weight_ne⟩ := ite_ne_right_iff.1 ne
  have even {u : Fin (q + 1) → α} (hu : shape u = shape u₀) : ∀ y, Even #{i | loop u i = y} :=
    even_of_weight_ne_zero hodd (by rw [weight_loop h0, hu]; exact right_ne_zero_of_mul weight_ne)
  have vertices : (#{k | k ≠ 0 ∧ shape u₀ k = k} : ℝ) ≤ p :=
    Nat.cast_le.2 (Nat.le_of_mul_le_mul_left ((two_mul_card_le (even rfl)).trans_eq hp) two_pos)
  calc _ ≤ #{j | col' j = col (u₀ 0)} * ∑ u with (shape u, col ∘ u) = (shape u₀, col ∘ u₀),
          ∏ k with k ≠ 0 ∧ shape u₀ k = k, b (loop u k) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (by positivity)
        have same := (Prod.mk.inj (mem_filter.1 hu).2).1
        exact same ▸ prod_le_sq (even same) hb (injOn_loop u)
    _ ≤ #{j | col' j = col (u₀ 0)} * (#{i | col i = col (u₀ 0)} * ∏ k with k ≠ 0 ∧ shape u₀ k = k, A (col (u₀ k))) := by
        gcongr
        exact sum_new_le hA (fun _ => shape_le rfl) _
    _ ≤ _ := by
        rw [mul_left_comm]
        gcongr
        exact mul_prod_le_card_shape col col' A0 u₀ fun c => by linarith [hr c]

end QL.Cycles
