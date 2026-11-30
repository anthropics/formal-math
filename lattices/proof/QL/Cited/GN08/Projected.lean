/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.GN08.Flag
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Routines
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QL.Algo.Lattice.Rat.Poly
import QL.Data.ZModule.Vectors
public import QL.Run.Short.Basic
import QL.Num.Logs.Basic
public import QL.Text.Alg.Value.NoCalls

/-! # ProjectedLLL [GN08, Appendix A, Lemma 2] -/

public section

namespace QL.Slide

open Matrix Module Submodule RatLat Alg

/-! ## How often a potential can fall by the factor `3/4` -/

/-- `⌊log_(4/3) x⌋` -/
@[expose] noncomputable def falls (x : ℚ) : ℕ := ⌊Real.logb (4 / 3) x⌋₊

theorem falls_mono {x y : ℚ} (pos : 0 < x) (le : x ≤ y) : falls x ≤ falls y :=
  Nat.floor_mono (Real.logb_le_logb_of_le (by norm_num) (mod_cast pos) (mod_cast le))

theorem falls_lt {x y : ℚ} (one : 1 ≤ x) (le : 4 * x ≤ 3 * y) : falls x < falls y := by
  have step : Real.logb (4 / 3) x + 1 ≤ Real.logb (4 / 3) y := by logs
  exact (Nat.floor_add_one (by logs)).ge.trans (Nat.floor_mono step)

theorem falls_le {x : ℚ} {d : ℕ} (pos : 0 < x) (le : x ≤ 2 ^ d) : falls x ≤ 3 * d := by
  have bound : (x : ℝ) ≤ (4 / 3) ^ (3 * d) :=
    calc (x : ℝ) ≤ 2 ^ d := mod_cast le
      _ ≤ ((4 / 3) ^ 3) ^ d := by gcongr; norm_num
      _ = _ := (pow_mul ..).symm
  refine Nat.floor_le_of_le ((Real.logb_le_logb_of_le (by norm_num) (mod_cast pos) bound).trans_eq ?_)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ## The potential of a family that may be linearly dependent -/

variable {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ} {N L : Submodule ℤ (Fin n → ℤ)} {b c x : Fin n → ℤ}
  {head kept rest l l' : List (Fin n → ℤ)} {C R m : ℚ}

/-- The partial determinant at a member `x` that raises the rank; the other members count by their place. -/
private noncomputable def weight (Q : Matrix (Fin n) (Fin n) ℚ) (N : Submodule ℤ (Fin n → ℤ)) (x : Fin n → ℤ) : ℚ :=
  if distSq Q N x = 0 then (4 / 3) ^ finrank ℤ N else detSq Q (N ⊔ ℤ ∙ x)

variable (Q) in
/-- The product of the weights of the members of a family that follows a basis of `N`. -/
private noncomputable def familyPot : Submodule ℤ (Fin n → ℤ) → List (Fin n → ℤ) → ℚ
  | _, [] => 1
  | N, x :: l => weight Q N x * familyPot (N ⊔ ℤ ∙ x) l

private theorem familyPot_append : familyPot Q N (l ++ l') = familyPot Q N l * familyPot Q (N ⊔ listSpan ℤ l) l' := by
  induction l generalizing N with
  | nil => simp [familyPot]
  | cons x l ih => simp [familyPot, ih, mul_assoc, sup_assoc]

private theorem one_le_familyPot (int : ∀ N : Submodule ℤ (Fin n → ℤ), 1 ≤ detSq Q N) : 1 ≤ familyPot Q N l := by
  induction l generalizing N with
  | nil => rfl
  | cons x l ih =>
    refine one_le_mul_of_one_le_of_one_le ?_ ih
    unfold weight
    split
    exacts [one_le_pow₀ (by norm_num), int _]

variable (hQ : Q.PosDef)
include hQ

private theorem distSq_eq_zero_iff : distSq Q N x = 0 ↔ finrank ℤ ↥(N ⊔ ℤ ∙ x) = finrank ℤ N :=
  ⟨finrank_sup hQ, fun e => by_contra fun ne => by have := (detSq_sup hQ ne).2; omega⟩

private theorem weight_pos : 0 < weight Q N x := by
  unfold weight
  split
  exacts [by positivity, detSq_pos hQ (Submodule.FG.of_finite)]

private theorem familyPot_pos : 0 < familyPot Q N l := by
  induction l generalizing N with
  | nil => exact one_pos
  | cons x l ih => exact mul_pos (weight_pos hQ) ih

/-- An exchange where Lovász's condition fails. -/
private theorem weight_swap (hc : distSq Q N c ≠ 0) (viol : 4 * distSq Q N b < 3 * distSq Q N c) :
    4 * (weight Q N b * weight Q (N ⊔ ℤ ∙ b) c) ≤ 3 * (weight Q N c * weight Q (N ⊔ ℤ ∙ c) b) := by
  obtain ⟨det_c, rank_c⟩ := detSq_sup hQ hc
  have both : N ⊔ (ℤ ∙ b) ⊔ (ℤ ∙ c) = N ⊔ (ℤ ∙ c) ⊔ ℤ ∙ b := sup_right_comm ..
  by_cases hb : distSq Q N b = 0
  · have dependent : distSq Q (N ⊔ ℤ ∙ c) b = 0 :=
      ((distSq_anti hQ le_sup_left).trans hb.le).antisymm (distSq_nonneg hQ ..)
    have rank_both := finrank_sup hQ dependent
    have raises : distSq Q (N ⊔ ℤ ∙ b) c ≠ 0 := fun zero => by
      have := finrank_sup hQ zero
      rw [both, finrank_sup hQ hb] at this
      omega
    have smaller := detSq_le_of_le hQ (le_sup_left : N ⊔ (ℤ ∙ c) ≤ N ⊔ (ℤ ∙ c) ⊔ ℤ ∙ b) rank_both.symm
    simp only [weight, hb, hc, dependent, raises, ite_true, ite_false, both, rank_c, pow_succ]
    calc _ = 3 * (detSq Q (N ⊔ (ℤ ∙ c) ⊔ ℤ ∙ b) * ((4 / 3) ^ finrank ℤ N * (4 / 3))) := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨det_b, rank_b⟩ := detSq_sup hQ hb
    have same : weight Q (N ⊔ ℤ ∙ b) c = weight Q (N ⊔ ℤ ∙ c) b := by
      simp only [weight, distSq_eq_zero_iff hQ, rank_b, rank_c]
      rw [both]
    rw [same, show weight Q N b = _ from ite_eq_right hb, show weight Q N c = _ from ite_eq_right hc, det_b, det_c]
    have rest := mul_pos (detSq_pos hQ (.of_finite (N := N))) (weight_pos hQ (N := N ⊔ ℤ ∙ c) (x := b))
    calc _ = 4 * distSq Q N b * (detSq Q N * weight Q (N ⊔ ℤ ∙ c) b) := by ring
      _ ≤ 3 * distSq Q N c * (detSq Q N * weight Q (N ⊔ ℤ ∙ c) b) := by gcongr
      _ = _ := by ring

private theorem detSq_le_pow (one : 1 ≤ C) (low : Each (distSq Q · · ≤ C) ⊥ l) :
    detSq Q (listSpan ℤ l) ≤ C ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [detSq_bot]
  | append_singleton l x ih =>
    obtain ⟨front, last, -⟩ := each_append.1 low
    rw [bot_sup_eq] at last
    rw [listSpan_append, listSpan_cons, listSpan_nil, sup_bot_eq, List.length_append, List.length_singleton, pow_succ]
    by_cases zero : distSq Q (listSpan ℤ l) x = 0
    · exact (detSq_le_of_le hQ le_sup_left (finrank_sup hQ zero).symm).trans
        ((ih front).trans (le_mul_of_one_le_right (by positivity) one))
    · rw [(detSq_sup hQ zero).1]
      exact mul_le_mul (ih front) last (distSq_nonneg hQ ..) (by positivity)

private theorem familyPot_le (one : 1 ≤ C) (low : Each (distSq Q · · ≤ C) ⊥ (head ++ l)) :
    familyPot Q (listSpan ℤ head) l ≤ (2 ^ n * C ^ (head ++ l).length) ^ l.length := by
  induction l generalizing head with
  | nil => simp [familyPot]
  | cons x l ih =>
    have shifted : head ++ x :: l = head ++ [x] ++ l := by simp
    have next := ih (shifted ▸ low)
    have det := detSq_le_pow hQ one (each_append.1 (shifted ▸ low)).1
    have big : (1 : ℚ) ≤ C ^ (head ++ x :: l).length := one_le_pow₀ one
    have first : weight Q (listSpan ℤ head) x ≤ 2 ^ n * C ^ (head ++ x :: l).length := by
      unfold weight
      split
      · calc (4 / 3 : ℚ) ^ finrank ℤ (listSpan ℤ head) ≤ 2 ^ finrank ℤ (listSpan ℤ head) := by gcongr; norm_num
          _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two ((listSpan ℤ head).finrank_le.trans_eq (by simp))
          _ ≤ _ := le_mul_of_one_le_right (by positivity) big
      · calc detSq Q (listSpan ℤ head ⊔ ℤ ∙ x) ≤ C ^ (head ++ [x]).length := by simpa using det
          _ ≤ C ^ (head ++ x :: l).length := pow_le_pow_right₀ one (by simp)
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
    rw [← shifted, listSpan_append, listSpan_cons, listSpan_nil, sup_bot_eq] at next
    rw [familyPot, List.length_cons, pow_succ']
    exact mul_le_mul first next (familyPot_pos hQ).le (by positivity)

/-! ## The states -/

variable (Q head L C R m) in
/-- What holds of the state `(kept, rest)`: `C` bounds the squared Gram-Schmidt norms, `R` the squared norms of the
vectors that wait, and `m` that of the first projection that is not zero. -/
private structure Working (s : List (Fin n → ℤ) × List (Fin n → ℤ)) : Prop where
  free : Free Q (head ++ s.1.reverse)
  span : listSpan ℤ (head ++ s.1.reverse) ⊔ listSpan ℤ s.2 = L
  low : Each (distSq Q · · ≤ C) ⊥ (head ++ s.1.reverse ++ s.2)
  first : ∀ x ∈ (s.1.reverse ++ s.2).find? (distSq Q (listSpan ℤ head) · ≠ 0), distSq Q (listSpan ℤ head) x ≤ m
  kept_le : ∀ x ∈ s.1, quadZ Q x ≤ (n + 1) * C
  rest_le : ∀ x ∈ s.2, quadZ Q x ≤ R

variable (Q head) in
/-- A bound for the rounds that remain. -/
private noncomputable def remaining (s : List (Fin n → ℤ) × List (Fin n → ℤ)) : ℕ :=
  2 * falls (familyPot Q (listSpan ℤ head) (s.1.reverse ++ s.2)) + s.2.length

variable (Q head L C m) in
/-- What Theorems 2 and 4 use of the output in [GN08, Lemma 2]: `head` is unchanged, the new vectors and their
Gram-Schmidt vectors are short, and the first of them has a projection of squared norm at most `m`. -/
structure Inserted (out : List (Fin n → ℤ)) : Prop where
  free : Free Q out
  span : listSpan ℤ out = L
  low : Each (distSq Q · · ≤ C) ⊥ out
  new : ∃ v, out = head ++ v ∧ (∀ x ∈ v, quadZ Q x ≤ (n + 1) * C) ∧ ∀ x ∈ v.head?, distSq Q (listSpan ℤ head) x ≤ m

omit hQ in
private theorem Free.first (h : Free Q (head ++ c :: l)) : distSq Q (listSpan ℤ head) c ≠ 0 :=
  bot_sup_eq (listSpan ℤ head) ▸ (each_append.1 h).2.1

omit hQ in
private theorem Working.mem (h : Working Q L head C R m (kept, b :: rest)) : b ∈ L :=
  h.span.le (mem_sup_right (Submodule.subset_span (.head _)))

omit hQ in
private theorem Working.output (h : Working Q L head C R m (kept, [])) :
    Inserted Q L head C m (head ++ kept.reverse) where
  free := h.free
  span := by simpa using h.span
  low := by simpa using h.low
  new := ⟨_, rfl, by simpa using h.kept_le, fun x hx => h.first x <| by
    obtain ⟨v, e⟩ := List.head?_eq_some_iff.1 hx
    simp [e, Free.first (e ▸ h.free :)]⟩

/-- Line 4: a vector with the projection zero is left out. -/
private theorem Working.drop (h : Working Q L head C R m ([], b :: rest)) (mem : b ∈ listSpan ℤ head) :
    Working Q L head C R m ([], rest) ∧
      familyPot Q (listSpan ℤ head) rest ≤ familyPot Q (listSpan ℤ head) (b :: rest) := by
  have same : listSpan ℤ head ⊔ (ℤ ∙ b) = listSpan ℤ head := sup_eq_left.2 ((span_singleton_le_iff_mem ..).2 mem)
  have zero := distSq_of_mem hQ mem
  refine ⟨⟨h.free, ?_, ?_, ?_, h.kept_le, fun x hx => h.rest_le x (.tail _ hx)⟩, ?_⟩
  · simpa [← sup_assoc, same] using h.span
  · simpa [each_append, Each, same, zero] using (by simpa [each_append, Each, same] using h.low :).imp_right And.right
  · simpa [zero] using h.first
  · rw [familyPot, same, weight, ite_eq_left zero]
    exact le_mul_of_one_le_left (familyPot_pos hQ).le (one_le_pow₀ (by norm_num))

/-- Line 6: size reduction changes neither the lattices nor the projections, and makes the vector short. -/
private theorem Working.reduce (h : Working Q L head C R m (kept, b :: rest)) (hR : (n + 1) * C ≤ R)
    (hb : kept = [] → distSq Q (listSpan ℤ head) b ≠ 0) :
    let b' := sizeReduce Q (head ++ kept.reverse) b
    Working Q L head C R m (kept, b' :: rest) ∧ quadZ Q b' ≤ (n + 1) * C ∧
      (kept = [] → distSq Q (listSpan ℤ head) b' ≠ 0) ∧
      familyPot Q (listSpan ℤ head) (kept.reverse ++ b' :: rest) =
        familyPot Q (listSpan ℤ head) (kept.reverse ++ b :: rest) := by
  intro b'
  obtain ⟨low, near, low'⟩ : _ ∧ _ ∧ _ := each_append.1 h.low
  rw [bot_sup_eq] at near low'
  have short : quadZ Q b' ≤ (n + 1) * C := by
    have len : ((head ++ kept.reverse).length : ℚ) ≤ n :=
      mod_cast (h.free.finrank_listSpan hQ).ge.trans ((finrank_le _).trans_eq (by simp))
    have C_nonneg : 0 ≤ C := (distSq_nonneg hQ ..).trans near
    calc quadZ Q b' ≤ _ := quadZ_sizeReduce_le hQ h.free low b
      _ ≤ C + n * C := by gcongr; linarith [n.cast_nonneg (α := ℚ)]
      _ = (n + 1) * C := by ring
  obtain ⟨y, hy, e⟩ : ∃ y ∈ _, b' = _ := sizeReduce_sub_mem (head ++ kept.reverse) b
  have dist := distSq_add hQ (x := b) hy
  have sup := sup_span_add (x := b) hy
  rw [← e] at dist sup
  have at_head (nil : kept = []) : distSq Q (listSpan ℤ head) b' = distSq Q (listSpan ℤ head) b := by
    simpa [nil] using dist
  refine ⟨⟨h.free, ?_, ?_, fun x hx => ?_, h.kept_le, ?_⟩, short, fun nil => at_head nil ▸ hb nil, ?_⟩
  · simpa only [listSpan_cons, ← sup_assoc, sup] using h.span
  · exact each_append.2 ⟨low, by simpa only [bot_sup_eq, dist] using near, by simpa only [bot_sup_eq, sup] using low'⟩
  · rcases kept.eq_nil_or_concat' with rfl | ⟨front, c, rfl⟩
    · obtain rfl : b' = x := by simpa [at_head, hb] using hx
      exact at_head rfl ▸ h.first b (by simp [hb])
    · have free : distSq Q (listSpan ℤ head) c ≠ 0 := Free.first (l := front.reverse) (by simpa using h.free)
      exact h.first x (by simpa [free] using hx)
  · exact List.forall_mem_cons.2 ⟨short.trans hR, fun x hx => h.rest_le x (.tail _ hx)⟩
  · rw [listSpan_append] at dist sup
    simp only [familyPot_append, familyPot, weight, dist, sup]

omit hQ in
/-- Lines 8 and 19: the vector is accepted. -/
private theorem Working.accept (h : Working Q L head C R m (kept, b :: rest)) (short : quadZ Q b ≤ (n + 1) * C)
    (free : distSq Q (listSpan ℤ (head ++ kept.reverse)) b ≠ 0) : Working Q L head C R m (b :: kept, rest) where
  free := by
    rw [List.reverse_cons, ← List.append_assoc]
    exact each_append.2 ⟨h.free, by simpa using free, trivial⟩
  span := by simpa [sup_assoc] using h.span
  low := by simpa using h.low
  first := by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h.first
  kept_le := List.forall_mem_cons.2 ⟨short, h.kept_le⟩
  rest_le x hx := h.rest_le x (.tail _ hx)

/-- Lines 12 and 17: the exchange. -/
private theorem Working.swap (h : Working Q L head C R m (c :: kept, b :: rest)) (hR : (n + 1) * C ≤ R)
    (viol : 4 * distSq Q (listSpan ℤ (head ++ kept.reverse)) b < 3 * distSq Q (listSpan ℤ (head ++ kept.reverse)) c) :
    Working Q L head C R m (kept, b :: c :: rest) ∧ 4 * familyPot Q (listSpan ℤ head) (kept.reverse ++ b :: c :: rest) ≤
      3 * familyPot Q (listSpan ℤ head) (kept.reverse ++ c :: b :: rest) := by
  obtain ⟨free, hc, -⟩ : _ ∧ _ ∧ _ := each_append.1 (show Free Q (head ++ kept.reverse ++ [c]) by simpa using h.free)
  obtain ⟨low, near, -, low'⟩ : _ ∧ _ ∧ _ ∧ _ :=
    each_append.1 (show Each _ ⊥ (head ++ kept.reverse ++ c :: b :: rest) by simpa using h.low)
  rw [bot_sup_eq] at hc near low'
  have nonneg := distSq_nonneg hQ (listSpan ℤ (head ++ kept.reverse)) b
  have shorter : distSq Q (listSpan ℤ (head ++ kept.reverse)) b ≤ distSq Q (listSpan ℤ (head ++ kept.reverse)) c := by
    linarith
  refine ⟨⟨free, ?_, each_append.2 ⟨low, ?_⟩, fun x hx => ?_, fun x hx => h.kept_le x (.tail _ hx), ?_⟩, ?_⟩
  · simpa [sup_assoc, sup_left_comm] using h.span
  · rw [bot_sup_eq]
    exact ⟨shorter.trans near, (distSq_anti hQ le_sup_left).trans near, sup_right_comm _ (ℤ ∙ c) _ ▸ low'⟩
  · rcases kept.eq_nil_or_concat' with rfl | ⟨front, d, rfl⟩
    · simp only [List.reverse_nil, List.append_nil] at hc shorter
      have first := h.first c (by simp [hc])
      by_cases zero : distSq Q (listSpan ℤ head) b = 0
      · obtain rfl : c = x := by simpa [zero, hc] using hx
        exact first
      · obtain rfl : b = x := by simpa [zero] using hx
        exact shorter.trans first
    · have free : distSq Q (listSpan ℤ head) d ≠ 0 := Free.first (l := front.reverse) (by simpa [Free] using free)
      exact h.first x (by simpa [free] using hx)
  · exact List.forall_mem_cons.2 ⟨h.rest_le b (.head _), List.forall_mem_cons.2
      ⟨(h.kept_le c (.head _)).trans hR, fun x hx => h.rest_le x (.tail _ hx)⟩⟩
  · have exchange := weight_swap hQ hc viol
    rw [listSpan_append] at exchange
    simp only [familyPot_append, familyPot, sup_right_comm _ (ℤ ∙ b)]
    have others := mul_pos (familyPot_pos hQ (N := listSpan ℤ head) (l := kept.reverse))
      (familyPot_pos hQ (N := listSpan ℤ head ⊔ listSpan ℤ kept.reverse ⊔ (ℤ ∙ c) ⊔ ℤ ∙ b) (l := rest))
    linarith [mul_le_mul_of_nonneg_left exchange others.le]

section
variable {S : Interface} {ans : AllowedAnswers S} {Q : Matrix (Fin n) (Fin n) ℚ} {l : List (Fin n → ℤ)} {x : Fin n → ℤ}
omit hQ

private theorem sure_sizeReduceText : Sure ans (sizeReduceText Q l x) (· = sizeReduce Q l x) :=
  .step_bind (sure_planeText.bind fun _ e => .step (e ▸ rfl))

end

variable {S : Interface} {ans : AllowedAnswers S} (int : ∀ N : Submodule ℤ (Fin n → ℤ), 1 ≤ detSq Q N)
  (hR : (n + 1) * C ≤ R) (sat : ∀ x ∈ L, distSq Q (listSpan ℤ head) x = 0 → x ∈ listSpan ℤ head)
include int hR sat

private theorem Working.round {s} (h : Working Q L head C R m s) :
    Sure ans (projectedRound Q head (projMat Q (listSpan ℤ head)) s) (Sum.elim
      (fun s' => Working Q L head C R m s' ∧ remaining Q head s' < remaining Q head s ∧
        s'.1.length + s'.2.length ≤ s.1.length + s.2.length) (Inserted Q L head C m)) := by
  obtain ⟨kept, _ | ⟨b, rest⟩⟩ := s
  · exact .bind' (.step (.pure h.output))
  obtain _ | ⟨c, kept⟩ := kept
  · walk [projectedRound, sure_sizeReduceText] <;> subst_vars <;> rename_i test <;> rw [projSq_projMat] at test
    · obtain ⟨next, le⟩ := h.drop hQ (sat b h.mem (by simpa using test))
      have := falls_mono (familyPot_pos hQ) le
      exact ⟨next, by simp [remaining]; omega, by simp⟩
    · obtain ⟨h', short, free, same⟩ := h.reduce hQ hR fun _ => by simpa using test
      exact ⟨h'.accept short (by simpa using free rfl), by simp [remaining] at same ⊢; simp [same], by simp; omega⟩
  obtain ⟨h', short, -, same⟩ := h.reduce hQ hR nofun
  have free : Free Q (head ++ kept.reverse ++ [c]) := by simpa [Free] using h.free
  have pos := (distSq_nonneg hQ ..).lt_of_ne' (Free.first free)
  have lovasz := distSq_sizeReduce_le hQ free (x := b)
  rw [List.append_assoc, ← List.reverse_cons] at lovasz
  have swap (viol) := (h'.swap hQ hR viol).imp_right fun le => falls_lt (one_le_familyPot int) le
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at same
  walk [projectedRound, sure_sizeReduceText] <;> subst_vars <;> rename_i test
  · simp_all
  · obtain ⟨next, lt⟩ := swap (by rw [of_decide_eq_true test, distSq_of_mem hQ (zero_mem _)]; linarith)
    exact ⟨next, by simp [remaining, ← same] at lt ⊢; omega, by simp; omega⟩
  · obtain ⟨next, lt⟩ := swap (of_decide_eq_true test)
    exact ⟨next, by simp [remaining, ← same] at lt ⊢; omega, by simp; omega⟩
  · refine ⟨h'.accept short fun zero => test (decide_eq_true ?_), by simp [remaining, ← same], by simp; omega⟩
    rw [projSq_projMat, projSq_projMat]
    linarith [lovasz zero]

/-! ## The algorithm -/

variable (Q head L C R m) in
/-- [GN08, Lemma 2], the input. -/
structure Insertable (family : List (Fin n → ℤ)) : Prop where
  free : Free Q head
  span : listSpan ℤ head ⊔ listSpan ℤ family = L
  low : Each (distSq Q · · ≤ C) ⊥ (head ++ family)
  first : ∀ x ∈ family.head?, distSq Q (listSpan ℤ head) x ≠ 0 ∧ distSq Q (listSpan ℤ head) x ≤ m
  ne : family ≠ []
  norm_le : ∀ x ∈ family, quadZ Q x ≤ R

omit hQ int hR sat in
private theorem Insertable.working (h : Insertable Q L head C R m l) : Working Q L head C R m ([], l) where
  free := by simpa using h.free
  span := by simpa using h.span
  low := by simpa using h.low
  first x hx := by
    obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil h.ne
    obtain ⟨ne, le⟩ := h.first y rfl
    obtain rfl : y = x := by simpa [ne] using hx
    exact le
  kept_le := nofun
  rest_le := h.norm_le

/-- [GN08, Lemma 2], the output, as far as it is used. -/
theorem sure_projectedLLL (h : Insertable Q L head C R m l) :
    Sure ans (projectedLLL Q head l) (Inserted Q L head C m) :=
  .step_bind <| .loop (Working Q L head C R m) h.working fun _ w =>
    (w.round hQ int hR sat).mono (by rintro (_ | _) p; exacts [p.1, p])

omit hQ int hR sat in
instance : NoCalls (projectedLLL Q head l : Alg S _) := by walk !

end QL.Slide

namespace QL.Slide

open Matrix RatLat Alg Poly
open P02 (rowsOf)

variable {Γ : Ctx} {n : Γ.ι → ℕ} {Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {l head : ∀ i, List (Fin (n i) → ℤ)}
  {x : ∀ i, Fin (n i) → ℤ} (places : PolyEnum Γ fun i => Fin (n i)) (hQ : Poly Γ Q)
include places hQ

@[poly] private theorem poly_projection (hl : Poly Γ l) : Poly Γ fun i => projMat (Q i) (listSpan ℤ (l i)) :=
  have span := Poly.intSpan_list places hl
  poly_projMat hQ (poly_toQ_int .var) span (span.enum_zrank (.pi_zero places (.const 0)))

@[poly] private theorem poly_projSq {π : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hπ : Poly Γ π) (hx : Poly Γ x) :
    Poly Γ fun i => projSq (Q i) (π i) (x i) :=
  (Poly.mulVec (.const 1) hπ (poly_toQ_int hx)).share fun projected => hQ.weaken.quad projected

/-- The reduced vector is not much longer than the given vectors. -/
private theorem small_sizeReduce (hp : ∀ i, (Q i).PosDef) (hl : Poly Γ l) (hx : Poly Γ x)
    (free : ∀ i, Free (Q i) (l i)) : Small Γ _ fun i y => y = sizeReduce (Q i) (l i) (x i) := by
  obtain ⟨c, hc, norms⟩ := (Small.mem (hx.cons hl)).image (f := fun i y => quadZ (Q i) y) (by poly)
  have length := PBd.length hl
  refine (Small.shortInt places.un.bd (.inv_of_poly hQ) hp (r := fun i => 2 ^ c i + (l i).length / 4 * 2 ^ c i)
    (by poly)).mono ?_
  rintro i _ rfl
  have short {y} (hy : y ∈ x i :: l i) : quadZ (Q i) y ≤ 2 ^ c i :=
    (le_two_pow_leafCount _).trans (pow_le_pow_right₀ one_le_two (norms i _ ⟨y, hy, rfl⟩))
  refine (quadZ_sizeReduce_le (hp i) (free i) (each_iff.2 fun j hj => (distSq_le_quadZ (hp i) ..).trans
    (short (.tail _ (List.getElem_mem hj)))) _).trans ?_
  grw [distSq_le_quadZ (hp i), short (.head _)]

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {L : ∀ i, Submodule ℤ (Fin (n i) → ℤ)} {C R m : Γ.ι → ℚ} [Pace]

@[poly] theorem feas_sizeReduceText (hp : ∀ i, (Q i).PosDef) (hl : Poly Γ l) (hx : Poly Γ x)
    (free : ∀ i, Free (Q i) (l i)) : Feas Γ ans fun i => sizeReduceText (Q i) (l i) (x i) := by
  have few i : leafCount (List.finRange (l i).length) ≤ leafCount (List.finRange (n i)) := leafCount_finRange_mono
    (((free i).finrank_listSpan (hp i)).ge.trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℤ)))
  have hF : PolyEnum Γ fun i => Fin (l i).length := (PolyEnum.fin hl.un_length).resize (places.leafCount.of_le few)
  have hR : Poly Γ fun i => rowsOf (l i) := hl.list_get.resize ((hF.leafCount.add hl.leafCount).of_le fun i => by
    have parts := leafCount_fin_fun (l i).get
    rw [List.ofFn_get] at parts
    exact Nat.le_of_succ_le parts.le)
  refine .resize_sure ?_ (small_sizeReduce places hQ hp hl hx free) fun _ => sure_sizeReduceText
  refine .share hR ?_
  keep hR
  have hV : Poly Γ fun i => ratM (rowsOf (l i)) := by poly
  refine .share hV ?_
  keep hV
  unfold sizeReduceText
  keep gram := poly_gramQ hQ hV
  have inverse := Poly.matrix_inv gram
  exact .bind (feas_planeText gram
    (fun i => gsSq_ne_zero (posDef_gramQ (hp i) ((free i).linearIndependent (hp i)))) (by poly))
    (.step _ (by poly))

/-- [GN08, Lemma 2], the time. The bounds `C` and `R` are not computed. -/
theorem feas_projectedLLL (hp : ∀ i, (Q i).PosDef) (int : ∀ i (N : Submodule ℤ (Fin (n i) → ℤ)), 1 ≤ detSq (Q i) N)
    (one : ∀ i, 1 ≤ C i) (hR : ∀ i, (n i + 1) * C i ≤ R i)
    (sat : ∀ i, ∀ x ∈ L i, distSq (Q i) (listSpan ℤ (head i)) x = 0 → x ∈ listSpan ℤ (head i))
    (h : ∀ i, Insertable (Q i) (L i) (head i) (C i) (R i) (m i) (l i)) (hh : Poly Γ head) (hl : Poly Γ l)
    (hC : PBd Γ fun i => leafCount (C i)) (pR : PBd Γ fun i => leafCount (R i)) (count : PBd Γ fun i => (l i).length) :
    Feas Γ ans fun i => projectedLLL (Q i) (head i) (l i) := by
  unfold projectedLLL
  keep projection := poly_projection places hQ hh
  let I i (s : List (Fin (n i) → ℤ) × List (Fin (n i) → ℤ)) :=
    Working (Q i) (L i) (head i) (C i) (R i) (m i) s ∧ s.1.length + s.2.length ≤ (l i).length
  have short := (Small.shortInt places.un.bd (.inv_of_poly hQ) hp ⟨_, pR, fun _ => .of_leafCount _⟩).list count
  refine .loop_measure I (fun i => remaining (Q i) (head i)) (Poly.nil.mk hl) ?_ ?_ ?_
    (fun i => ⟨(h i).working, by simp⟩) fun i s s' ⟨w, few⟩ o => ?_
  · have free (p : (Γ.ext _ I).ι) := p.2.2.1.free
    have zero : Poly Γ fun i => (0 : Fin (n i) → ℤ) := .pi_zero places (.const 0)
    poly [projectedRound]
  · exact (short.prod short).mono fun i s ⟨w, few⟩ =>
      ⟨⟨by omega, fun x hx => (w.kept_le x hx).trans (hR i)⟩, by omega, w.rest_le⟩
  · have bound : PBd Γ fun i => 2 * (3 * ((n i + leafCount (C i) * (head i ++ l i).length) * (l i).length)) +
      (l i).length := by poly
    refine bound.of_le fun i => ?_
    have start := familyPot_le (hp i) (one i) (h i).low
    refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (falls_le (familyPot_pos (hp i)) (start.trans ?_))) _
    rw [pow_mul, pow_add, pow_mul]
    have := one i
    gcongr
    exact le_two_pow_leafCount _
  · obtain ⟨w', lt, le⟩ := w.round (hp i) (int i) (hR i) (sat i) _ o
    exact ⟨⟨w', le.trans few⟩, lt⟩

end QL.Slide
