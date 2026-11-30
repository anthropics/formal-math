/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MP13.Fine
import QL.Num.Round.Log
import QL.Lattice.Geometry.Transference
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Reduce.Reduced

/-! # [MP13] Lemmas 3.5 and 3.7 -/

public section

namespace QL.MP13

open InnerProductSpace (gramSchmidt)
open P02 Euclid Real Draw Alg Set

variable {P : Par} {O : ∀ x, PMF (P.Sg.Answer x)} {B : QMat P.n} {δ ε : ℝ} {e R : ℚ} {w : List ℚ}

/-! ## Lemma 3.5 -/

private theorem dist_narrow (B : QMat P.n) (R l) : (narrow P B R l).Dist (.one O)
    (if P.n ^ 2 ≤ (l.filter (·.2 ≤ R / (P.n * omegaSq P.n))).length then
      (independent ((l.filter (·.2 ≤ R / (P.n * omegaSq P.n))).map (·.1))).elim (.pure none) fun U =>
        (O (.inl (.inr (basisFrom (cols B) U, R, 0)))).map fun y => some (y, R)
    else .pure (some (subsetSum R (l.filter (R / (P.n * omegaSq P.n) < ·.2))))) := by
  refine .step_bind (.ite (fun _ => .step_bind ?_) fun _ => .step _)
  cases independent _
  exacts [.pure _, .step_bind ((Law.ask rfl).map_step _)]

theorem halts_narrow (B : QMat P.n) (R l) : (narrow P B R l).HasLaw O := (dist_narrow B R l).halts

/-- The samples that `sumUpTo` adds to `(y, a)` are the first `k`, and `k` depends on the widths only. -/
private theorem exists_prefix {n : ℕ} (hw : ∀ s ∈ w, s ≤ R) {a : ℚ} (ha : a ≤ 2 * R) :
    ∃ k, (R ≤ a + (w.take k).sum ∨ w.take k = w) ∧ a + (w.take k).sum ≤ 2 * R ∧
      ∀ (l : List (Sample n)) y, l.map (·.2) = w →
        l.foldl (fun a x => if a.2 < R then (a.1 + x.1, a.2 + x.2) else a) (y, a) =
          (y + ((l.take k).map (·.1)).sum, a + (w.take k).sum) := by
  induction w generalizing a with
  | nil => exact ⟨0, by simp, by simpa, fun l y hl => by simp [List.map_eq_nil_iff.1 hl]⟩
  | cons s w ih =>
    by_cases lt : a < R
    · obtain ⟨k, reached, bounded, sum⟩ := ih (fun s hs => hw s (by simp [hs])) (a := a + s)
        (by linarith [hw s (by simp)])
      refine ⟨k + 1, by simpa [add_assoc] using reached, by simpa [add_assoc] using bounded, fun l y hl => ?_⟩
      obtain ⟨x, l, rfl, rfl, tail⟩ := List.map_eq_cons_iff.1 hl
      simp [lt, sum l _ tail, add_assoc]
    · refine ⟨0, .inl (by simpa using lt), by simpa, fun l y _ => ?_⟩
      simpa using List.foldl_fixed' (fun x => ite_eq_right lt) l

/-- The squared width is compared with the square of `‖S̃‖`. -/
private theorem kleinOk_of_gsMaxSq {n : ℕ} {S : List (QVec n)} {s : ℚ} (h : Indep S) (pos : 0 < s) {a : ℝ}
    (ha : log (2 * S.length + 4) / π ≤ a) (le : a * gsMaxSq S ≤ s) : KleinOk S s 0 := by
  have log_nonneg : 0 ≤ log (2 * S.length + 4) / π :=
    div_nonneg (log_nonneg (by linarith [S.length.cast_nonneg (α := ℝ)])) pi_pos.le
  refine ⟨h, zero_mem _, pos, le_sqrt_of_sq_le ?_⟩
  grw [mul_pow, sq_sqrt log_nonneg, ha, ← le, h.gsMaxSq_eq, mul_comm]

section
variable [NeZero P.q]

/-- The sampler is accurate if `s ≥ ‖S̃‖ ω_n`. -/
theorem Ok.gauss (h : Ok P O δ ε) (hB : Indep (cols B)) {S : List (QVec P.n)} (hS : Basis B S) {s : ℚ} (hs : 0 < s)
    (wide : gsMaxSq S * omegaSq P.n ≤ s) : O (.inl (.inr (S, s, 0))) = exact (cols B) √s 0 := by
  have large : (16 : ℝ) ≤ P.n := mod_cast h.large
  have log_le : log (2 * P.n + 4) ≤ π * (P.n / 4) :=
    calc log (2 * P.n + 4) ≤ log 8 + ((2 * P.n + 4) / 8 - 1) := log_le_log_add (by positivity) (by norm_num)
      _ ≤ 0.694 * (3 : ℕ) + ((2 * P.n + 4) / 8 - 1) := by gcongr; exact log_le_of_le_two_pow (by norm_num) (by norm_num)
      _ ≤ 3 * (P.n / 4) := by push_cast; linarith
      _ ≤ π * (P.n / 4) := by gcongr; exact pi_gt_three.le
  have accurate : KleinOk S s 0 := by
    refine kleinOk_of_gsMaxSq hS.indep hs (a := omegaSq P.n) ?_ (mod_cast (mul_comm ..).trans_le wide)
    rw [hS.len, omegaSq, div_le_iff₀' pi_pos]
    push_cast
    exact log_le
  exact (h.draws (.inr (S, s, 0)) ⟨accurate, wide⟩).trans (exact_congr hS.indep hB hS.span (sqrt_pos.2 (mod_cast hs)) 0)

/-- Lemma 3.5, first case: `n²` samples of small width give a basis on which the sampler has the parameter `R η`. -/
private theorem mixed_resample (h : Ok P O δ ε) (hB : Fit B ε e) (R0 : 0 < R) (len : P.n ^ 2 ≤ w.length)
    (hw : ∀ s ∈ w, s ∈ Icc (2 * e) (R / (P.n * omegaSq P.n))) :
    Mixed B (Icc R (2 * R)) ((w.length + P.n) * 0.9 ^ P.n) ((gaussList B w).bind fun l =>
      (independent (l.map (·.1))).elim (.pure none) fun U =>
        (O (.inl (.inr (basisFrom (cols B) U, R, 0)))).map fun y => some (y, R)) := by
  have e_pos : 0 < e := hB.pos h
  have ω_pos : 0 < omegaSq P.n := omegaSq_pos h.n_pos
  have n_pos : (0 : ℚ) < P.n := mod_cast h.n_pos
  have R_mem : R ∈ Icc R (2 * R) := ⟨le_rfl, by linarith⟩
  have short (s) (hs : s ∈ w) : P.n * s ≤ R / omegaSq P.n := by
    rw [← le_div_iff₀' n_pos, div_div, mul_comm]
    exact (hw s hs).2
  refine (PMF.NearMix.bind_add_pr (S := {l | ¬Spanning (R / omegaSq P.n) l}) R_mem le_rfl
    fun l hl good => ?_).mono ?_
  · replace good := not_not.1 good
    obtain ⟨U, hU⟩ := Option.ne_none_iff_exists'.1 good.2
    have full : Full B U := .of_independent hU (List.forall_mem_map.2
      (mem_of_mem_gaussList hB.indep (fun s hs => by linarith [(hw s hs).1]) hl))
    have basis_short : gsMaxSq (basisFrom (cols B) U) ≤ R / omegaSq P.n :=
      full.gsMaxSq_basisFrom_le hB.indep (by positivity) (good.short hU)
    simp only [hU, Option.elim, h.gauss hB.indep (full.basis hB.indep) R0 ((le_div_iff₀ ω_pos).1 basis_short)]
    simpa only [Mixed, gaussS, PMF.map_map] using mixed_gaussS (B := B) R_mem
  · rw [add_zero]
    exact pr_not_spanning h.n_pos hB.indep h.ε_pos (h.ε_le.trans (by norm_num)) len fun s hs =>
      ⟨hB.two_mul_le (hw s hs).1, short s hs⟩

/-- The samples that `subsetSum` adds depend on the widths only, and the width of the sum is in the desired range. -/
private theorem exists_subset {n : ℕ} (R0 : 0 < R) (enough : R ≤ w.sum) (hw : ∀ s ∈ w, s ≤ 2 * R) :
    ∃ (p : ℚ → Bool) (k : ℕ), ((w.filter p).take k).sum ∈ Icc R (2 * R) ∧ ∀ l : List (Sample n), l.map (·.2) = w →
      subsetSum R l = ((((l.filter (p ·.2)).take k).map (·.1)).sum, ((w.filter p).take k).sum) := by
  rcases found : w.find? (R ≤ ·) with _ | s
  · obtain ⟨k, reached, upper, sum⟩ := exists_prefix (n := n)
      (fun s hs => le_of_not_ge (by simpa using List.find?_eq_none.1 found s hs)) (a := 0) (by linarith)
    rw [zero_add] at reached upper
    refine ⟨fun _ => true, k, by simpa using ⟨reached.elim id fun all => by rwa [all], upper⟩, fun l hl => ?_⟩
    have none_wide : l.find? (R ≤ ·.2) = none := by simpa [← hl, List.find?_map] using found
    simpa [subsetSum, none_wide, sumUpTo] using sum l 0 hl
  · have alone : (w.filter (R ≤ ·)).take 1 = [s] := by rw [List.take_one, List.head?_filter, found, Option.toList]
    have wide : R ≤ s := by simpa using List.find?_some found
    refine ⟨(R ≤ ·), 1, by simpa [alone] using ⟨wide, hw s (List.mem_of_find?_eq_some found)⟩, fun l hl => ?_⟩
    rw [← hl, List.find?_map, Option.map_eq_some_iff] at found
    obtain ⟨x, hx, rfl⟩ := found
    replace hx : l.find? (R ≤ ·.2) = some x := hx
    simp [subsetSum, alone, List.take_one, List.head?_filter, hx]

/-- Lemma 3.5, second case: the sum of an appropriate subset of the samples, by the convolution theorem. -/
private theorem mixed_subsetSum (h : Ok P O δ ε) (hB : Fit B ε e) (R0 : 0 < R) (enough : R ≤ w.sum)
    (hw : ∀ s ∈ w, s ∈ Icc (2 * e) (2 * R)) :
    Mixed B (Icc R (2 * R)) (4 * P.n * w.length * ε) ((gaussList B w).map fun l => some (subsetSum R l)) := by
  obtain ⟨p, k, range, sum⟩ := exists_subset (n := P.n) R0 enough fun s hs => (hw s hs).2
  have subset : ((w.filter p).take k).Sublist w := (List.take_sublist ..).trans List.filter_sublist
  have law : ((gaussList B w).map fun l => some (subsetSum R l)) = (((gaussList B ((w.filter p).take k)).map
      fun l => (l.map (·.1)).sum).map (·, ((w.filter p).take k).sum)).map some := by
    rw [gaussList, gaussList, ← PMF.map_take_mapM, ← gaussList, ← gaussList, ← map_filter_gaussList]
    simp only [PMF.map_map]
    exact PMF.map_congr_support fun l hl => congrArg some (sum l (map_snd_of_mem_gaussList hl))
  have close := tv_sum_gaussList h.n_pos hB.indep h.ε_pos (w := (w.filter p).take k)
    (fun nil => by simp [nil, R0.not_ge] at range) fun s hs => hB.two_mul_le (hw s (subset.subset hs)).1
  refine ⟨.pure ((w.filter p).take k).sum, by simpa using range, ?_⟩
  rw [law, PMF.pure_bind]
  refine (PMF.tv_map_le ..).trans ((PMF.tv_map_le ..).trans (close.trans ?_))
  gcongr
  exact subset.length_le

/-- [MP13] Lemma 3.5, in the wider range `s_i ∈ [√2, √2 R] η`, which covers the samples of Lemma 3.7 in the proof of
Theorem 3.8. The variables `e` and `R` of this file are `η²` and `(R η)²`. -/
theorem mixed_narrow (h : Ok P O δ ε) (hB : Fit B ε e) (len : w.length = 2 * P.n ^ 2)
    (hw : ∀ s ∈ w, s ∈ Icc (2 * e) (2 * R)) :
    Mixed B (Icc R (2 * R)) (8 * P.n ^ 3 * P.unit ε) ((gaussList B w).bind fun l => (narrow P B R l).law (.one O)) := by
  have ε_pos : 0 < ε := h.ε_pos
  obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_length_pos (l := w) (by rw [len]; positivity)
  have R0 : 0 < R := by linarith [hB.pos h, (hw s₀ hs₀).1, (hw s₀ hs₀).2]
  have same_length (p : ℚ → Bool) {l} (hl : l ∈ (gaussList B w).support) :
      (l.filter fun x => p x.2).length = (w.filter p).length := by
    rw [← map_snd_of_mem_gaussList hl, List.filter_map, List.length_map]
    rfl
  have few (p : ℚ → Bool) : ((w.filter p).length : ℝ) ≤ 2 * P.n ^ 2 := mod_cast len ▸ List.length_filter_le p w
  simp only [(dist_narrow B R _).law_eq]
  set t := R / (P.n * omegaSq P.n) with ht
  by_cases many : P.n ^ 2 ≤ (w.filter (· ≤ t)).length
  · have small := mixed_resample h hB R0 many fun s hs =>
      ⟨(hw s (List.mem_of_mem_filter hs)).1, of_decide_eq_true (List.mem_filter.1 hs).2⟩
    rw [← map_filter_gaussList, PMF.bind_map'] at small
    rw [PMF.bind_congr_support fun l hl => ite_eq_left ((same_length (· ≤ t) hl).symm ▸ many)]
    refine small.mono ?_
    have count : ((w.filter (· ≤ t)).length + P.n : ℝ) ≤ 8 * P.n ^ 3 :=
      calc _ ≤ (2 * P.n ^ 2 + P.n ^ 1 : ℝ) := by gcongr; exacts [few _, (pow_one _).ge]
        _ ≤ 2 * P.n ^ 3 + P.n ^ 3 := by gcongr <;> num
        _ ≤ _ := by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) P.n) 3]
    exact mul_le_mul count (le_add_of_nonneg_left ε_pos.le) (by positivity) (by positivity)
  · have count : P.n ^ 2 ≤ (w.filter (t < ·)).length := by
      have total := List.length_eq_length_filter_add (l := w) (· ≤ t)
      simp only [← decide_not, not_le] at total
      omega
    have wide : R / (P.n * P.n) ≤ t := by
      rw [ht, omegaSq]
      gcongr
      linarith [Nat.cast_nonneg (α := ℚ) P.n]
    have enough : R ≤ (w.filter (t < ·)).sum :=
      calc R = (P.n ^ 2 : ℕ) * (R / (P.n * P.n)) := by push_cast; field_simp
        _ ≤ (w.filter (t < ·)).length * t := by gcongr
        _ ≤ _ := nsmul_eq_mul _ t ▸ List.length_nsmul_le_sum _ _ fun s hs =>
          (of_decide_eq_true (List.mem_filter.1 hs).2).le
    have large := mixed_subsetSum h hB R0 enough fun s hs => hw s (List.mem_of_mem_filter hs)
    rw [← map_filter_gaussList, PMF.map_map] at large
    rw [PMF.bind_congr_support fun l hl => ite_eq_right ((same_length (· ≤ t) hl).symm ▸ many)]
    refine large.mono ?_
    calc _ ≤ 4 * P.n * (2 * P.n ^ 2) * P.unit ε := by
          gcongr
          exacts [few _, le_add_of_nonneg_right (by positivity)]
      _ = _ := by ring

end

/-! ## Lemma 3.7 -/

/-- A bound for the number of basic steps of the main procedure. -/
@[expose] def Par.N₁ (P : Par) : ℕ := (3 * P.n + 1) * (6 * P.c * P.n ^ 3 * P.M ^ P.c + 2 * P.n ^ 2)

/-- The same for Lemma 3.7. -/
@[expose] def Par.N₂ (P : Par) : ℕ := P.M * (2 * P.n ^ 2 * P.N₁ + 8 * P.n ^ 3) + 6 * P.n * P.M

/-- The end of a sub-phase: a sample with `s' ≤ √2 q β_∞ η` ends the main procedure, else all are passed on. -/
private def Par.sift (P : Par) (e : ℚ) (l : List (Sample P.n)) : List (Sample P.n) ⊕ Option (Sample P.n) :=
  (l.find? (·.2 ≤ P.hi e)).elim (.inl l) fun x => .inr (some x)

/-- The law of the output after the sub-phases `js`, followed by `κ` if none of them ends the procedure. -/
private noncomputable def after (O : ∀ x, PMF (P.Sg.Answer x)) (B : QMat P.n) (e : ℚ)
    (κ : List (Sample P.n) → PMF (Option (Sample P.n))) (js : List ℕ) (l : List (Sample P.n)) :
    PMF (Option (Sample P.n)) :=
  (PMF.upto js l fun _ l => (subphase P B e l).law (.one O)).bind (Sum.elim κ .pure)

private theorem dist_subphase (B : QMat P.n) (e l) : (subphase P B e l).Dist (.one O)
    (((chunks (l.length / P.M) P.M l).mapM fun v => (combine P B v).law (.one O) : PMF (List _)).map fun r =>
      (allSome r).elim (.inr none) (P.sift e)) :=
  (Law.mapA fun _ _ => halts_combine B _).map_step _

private theorem dist_phase (B : QMat P.n) (e S) : (phase P B e S).Dist (.one O)
    (if gsMaxSq S * omegaSq P.n ≤ P.hi e then
      (O (.inl (.inr (S, P.width e S, 0)))).map fun y => .inr (some (y, P.width e S))
    else ((List.range (P.n ^ 2 * P.M ^ P.c)).mapM fun _ => O (.inl (.inr (S, P.width e S, 0))) : PMF (List _)).bind
      fun ys => (PMF.upto (List.range P.c) (ys.map (·, P.width e S)) fun _ l => (subphase P B e l).law (.one O)).map
        (·.elim (fun l => P.next B S (independent (l.map (·.1)))) .inr)) :=
  .step_bind <| .ite (fun _ => (Law.ask rfl).map_step _) fun _ => .bind (.mapA fun _ _ => .ask rfl) fun _ _ =>
    (Law.upto (fun _ l => (dist_subphase B e l).halts) _).bind
      fun | .inl _, _ => .step_bind (.step _) | .inr _, _ => .pure _

private theorem after_cons {κ j js} :
    after O B e κ (j :: js) = fun l => ((subphase P B e l).law (.one O)).bind (Sum.elim (after O B e κ js) .pure) := by
  funext l
  same_draws [after, PMF.upto] with r
  cases r <;> simp [after]

private theorem map_sift_of_none (h : w.find? (· ≤ P.hi e) = none) :
    (gaussList B w).map (P.sift e) = (gaussList B w).map .inl := by
  refine PMF.map_congr_support fun l hl => ?_
  rw [← map_snd_of_mem_gaussList hl, List.find?_map, Option.map_eq_none_iff] at h
  simp only [Par.sift, Option.elim, show l.find? (·.2 ≤ P.hi e) = none from h]

private theorem map_sift_of_some {s : ℚ} (h : w.find? (· ≤ P.hi e) = some s) :
    (gaussList B w).map (P.sift e) = ((gaussS B s).map some).map .inr := by
  same_draws [← map_find_gaussList h] with l
  rw [← map_snd_of_mem_gaussList hl, List.find?_map, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, -⟩ := h
  simp only [Par.sift, Option.elim, show l.find? (·.2 ≤ P.hi e) = some x from hx]

/-- Short samples that include `n` independent vectors give a basis with `‖B̃_(i+1)‖ ≤ ‖B̃_i‖/2`. -/
private theorem next_of_spanning (hB : Indep (cols B)) {S : List (QVec P.n)} (G0 : 0 ≤ gsMaxSq S) {l}
    (mem : ∀ x ∈ l, x.1 ∈ listSpan ℤ (cols B)) (h : Spanning (gsMaxSq S / 4) l) :
    ∃ S', P.next B S (independent (l.map (·.1))) = .inl S' := by
  obtain ⟨U, hU⟩ := Option.ne_none_iff_exists'.1 h.2
  have halved : gsMaxSq (basisFrom (cols B) U) ≤ gsMaxSq S / 4 :=
    (Full.of_independent hU (List.forall_mem_map.2 mem)).gsMaxSq_basisFrom_le hB (by positivity) (h.short hU)
  exact ⟨basisFrom (cols B) U, by simp only [Par.next, hU, halved, ite_true]⟩

variable [NeZero P.q]

private theorem Par.hi_div (P : Par) [NeZero P.q] (e : ℚ) : P.hi e / P.q ^ 2 = P.lo e := by
  rw [Par.lo, Par.hi]
  field_simp

/-- One sub-phase: Lemma 3.6 on `k` groups of `M` samples gives `k` new samples. -/
private theorem exists_subphase (h : Ok P O δ ε) (hB : Fit B ε e) {k : ℕ} {b : ℚ} (len : w.length = k * P.M)
    (hw : ∀ s ∈ w, s ∈ Icc (P.hi e) b) :
    ∃ ν : PMF (List ℚ), (∀ v ∈ ν.support, v.length = k ∧ ∀ s ∈ v, s ∈ Icc (P.lo e) (P.b2 * b / P.q ^ 2)) ∧
      ((gaussList B w).bind fun l => (subphase P B e l).law (.one O)).totalVariation
        (ν.bind fun v => (gaussList B v).map (P.sift e)) ≤
        k * (6 * P.n * P.M * P.unit ε) := by
  obtain ⟨ν, widths, near⟩ := Mixed.each (B := B) (l := chunks k P.M w)
    (f := fun v => (gaussList B v).bind fun l => (combine P B l).law (.one O)) fun v hv =>
      mixed_combine h hB (List.length_of_mem_chunks len.ge hv) le_rfl fun s hs => hw s (List.subset_of_mem_chunks hv hs)
  have groups : ((gaussList B w).bind fun l => (subphase P B e l).law (.one O)) =
      (((chunks k P.M w).mapM fun v => (gaussList B v).bind fun l => (combine P B l).law (.one O)).map allSome).map
        (·.elim (.inr none) (P.sift e)) := by
    rw [← PMF.bind_mapM, show List.mapM (gaussList B) _ = _ from (PMF.map_chunks_mapM ..).symm, PMF.bind_map',
      PMF.map_map, PMF.map_bind]
    refine PMF.bind_congr_support fun l hl => ?_
    rw [(dist_subphase B e l).law_eq, PMF.length_of_mem_support_mapM hl, len, Nat.mul_div_cancel _ h.M_pos]
  refine ⟨ν, by simpa [P.hi_div] using widths, ?_⟩
  have sifted := (PMF.tv_map_le _ _ (·.elim (.inr none) (P.sift e))).trans near
  rw [PMF.map_map (ν.bind _), PMF.map_bind ν, List.length_chunks] at sifted
  exact groups ▸ sifted

/-- The sub-phases, followed by `κ` if none of them ends the procedure. -/
private theorem mixed_after (h : Ok P O δ ε) (hB : Fit B ε e) {κ : List (Sample P.n) → PMF (Option (Sample P.n))}
    {r : ℝ} (hr : 0 ≤ r) (js : List ℕ) {b : ℚ} (len : w.length = P.n ^ 2 * P.M ^ js.length)
    (hw : ∀ s ∈ w, s ∈ Icc (P.hi e) b)
    (hκ : ∀ v : List ℚ, v.length = P.n ^ 2 → (∀ s ∈ v, s ∈ Icc (P.hi e) ((P.b2 / P.q ^ 2) ^ js.length * b)) →
      Mixed B (Icc (P.lo e) (P.hi e)) r ((gaussList B v).bind κ)) :
    Mixed B (Icc (P.lo e) (P.hi e)) (6 * js.length * P.n ^ 3 * P.M ^ js.length * P.unit ε + r)
      ((gaussList B w).bind (after O B e κ js)) := by
  induction js generalizing w b with
  | nil =>
    rw [show after O B e κ [] = κ from funext fun _ => PMF.pure_bind ..]
    simpa using hκ w (by simpa using len) (by simpa using hw)
  | cons j js ih =>
    obtain ⟨ν, widths, near⟩ := exists_subphase h hB (k := P.n ^ 2 * P.M ^ js.length)
      (by rw [len, List.length_cons, pow_succ P.M, mul_assoc]) hw
    have rest (v) (hv : v ∈ ν.support) :
        Mixed B (Icc (P.lo e) (P.hi e)) (6 * js.length * P.n ^ 3 * P.M ^ js.length * P.unit ε + r)
          (((gaussList B v).map (P.sift e)).bind (Sum.elim (after O B e κ js) .pure)) := by
      obtain ⟨length, range⟩ := widths v hv
      cases found : v.find? (· ≤ P.hi e) with
      | none =>
        have wide (s) (hs : s ∈ v) : P.hi e ≤ s := le_of_not_ge (by simpa using List.find?_eq_none.1 found s hs)
        rw [map_sift_of_none found, PMF.bind_map']
        refine ih length (fun s hs => ⟨wide s hs, (range s hs).2⟩) fun v' length' range' => hκ v' length' ?_
        rwa [List.length_cons, pow_succ, mul_assoc, div_mul_eq_mul_div]
      | some s =>
        have s_mem : s ∈ Icc (P.lo e) (P.hi e) :=
          ⟨(range s (List.mem_of_find?_eq_some found)).1, by simpa using List.find?_some found⟩
        rw [map_sift_of_some found, PMF.bind_map']
        simp only [Sum.elim_inr, PMF.bind_pure]
        exact (mixed_gaussS s_mem).mono (by positivity)
    have close := (PMF.tv_bind_left _ _ (Sum.elim (after O B e κ js) .pure)).trans near
    rw [PMF.bind_bind, PMF.bind_bind] at close
    rw [after_cons]
    refine ((PMF.NearMix.bind rest).of_tv close).mono ?_
    simp only [List.length_cons, Nat.cast_succ, Nat.cast_mul (P.n ^ 2), Nat.cast_pow]
    calc _ = 6 * P.n ^ 3 * (P.M ^ (js.length + 1) + js.length * P.M ^ js.length) * P.unit ε + r := by ring
      _ ≤ 6 * P.n ^ 3 * (P.M ^ (js.length + 1) + js.length * P.M ^ (js.length + 1)) * P.unit ε + r := by
          gcongr
          exacts [mod_cast h.M_pos, Nat.le_succ _]
      _ = _ := by ring

/-- After `c` sub-phases the parameters are at most `(β/q)^c s_i ≤ s_i/n`. -/
private theorem Ok.shrunk (h : Ok P O δ ε) {s b : ℚ} (b0 : 0 ≤ b) (hs : s ≤ (P.b2 / P.q ^ 2) ^ P.c * b) :
    P.n * s ≤ b / P.n := by
  have n_pos : (0 : ℚ) < P.n := mod_cast h.n_pos
  have gap : (P.n ^ 2 * P.b2 ^ P.c : ℚ) ≤ (P.q ^ 2) ^ P.c := by
    rw [← pow_mul]
    exact_mod_cast h.gap
  rw [le_div_iff₀ n_pos]
  calc P.n * s * P.n = P.n ^ 2 * s := by ring
    _ ≤ P.n ^ 2 * ((P.b2 / P.q ^ 2) ^ P.c * b) := by gcongr
    _ = P.n ^ 2 * P.b2 ^ P.c / (P.q ^ 2) ^ P.c * b := by rw [div_pow]; ring
    _ ≤ 1 * b := by gcongr; exact (div_le_one (by positivity)).2 gap
    _ = b := one_mul b

/-- With overwhelming probability the `n²` samples after the last sub-phase are short and span the space. -/
private theorem pr_not_spanning_shrunk (h : Ok P O δ ε) (hB : Fit B ε e) {G : ℚ} (G0 : 0 ≤ G) (len : w.length = P.n ^ 2)
    (hw : ∀ s ∈ w, s ∈ Icc (P.hi e) ((P.b2 / P.q ^ 2) ^ P.c * (G * omegaSq P.n))) :
    (gaussList B w).prob {l | ¬Spanning (G / 4) l} ≤ 2 * P.n ^ 2 * P.unit ε := by
  have n_pos : 1 ≤ P.n := h.n_pos
  obtain ⟨le_lo, lo_le⟩ := h.lo_mem (hB.pos h)
  have short (s) (hs : s ∈ w) : P.n * s ≤ G / 4 :=
    calc P.n * s ≤ G * omegaSq P.n / P.n := h.shrunk (mul_nonneg G0 (omegaSq_pos n_pos).le) (hw s hs).2
      _ = G / 4 := by rw [omegaSq]; field_simp
  calc _ ≤ (w.length + P.n) * (0.9 : ℝ) ^ P.n := pr_not_spanning n_pos hB.indep h.ε_pos (h.ε_le.trans (by norm_num))
        len.ge fun s hs => ⟨hB.two_mul_le (le_lo.trans (lo_le.trans (hw s hs).1)), short s hs⟩
    _ ≤ (P.n ^ 2 + P.n ^ 2) * P.unit ε := by
        gcongr
        exacts [mod_cast len.le, le_self_pow₀ (mod_cast n_pos) two_ne_zero, le_add_of_nonneg_left h.ε_pos.le]
    _ = _ := by ring

/-- One phase, then the remaining ones. -/
private theorem law_loop (h : Ok P O δ ε) (hB : Fit B ε e) {S : List (QVec P.n)} (hS : Stage B S)
    (few : P.left e S ≤ 3 * P.n) : (Alg.loop (phase P B e) S).law (.one O) =
      if gsMaxSq S * omegaSq P.n ≤ P.hi e then (gaussS B (P.width e S)).map some
      else (gaussList B ((List.range (P.n ^ 2 * P.M ^ P.c)).map fun _ => P.width e S)).bind (after O B e
        (fun l => (P.next B S (independent (l.map (·.1)))).elim
          (fun S' => (Alg.loop (phase P B e) S').law (.one O)) .pure)
        (List.range P.c)) := by
  have e_pos : 0 < e := hB.pos h
  have halts (S') (reached : (phase P B e S).Out (Laws.one O).ans (.inl S')) :
      (Alg.loop (phase P B e) S').HasLaw O := by
    obtain ⟨stage, fewer⟩ := (fine_phase h.valid hB.indep h.sound e_pos hS).sure _ reached
    exact (fine_loop h.valid hB.indep h.sound e_pos stage (fewer.le.trans few)).halts
  rw [((dist_phase B e S).unroll fun S' hS' => halts S' ((dist_phase B e S).out hS')).law_eq,
    h.gauss hB.indep hS.toBasis (h.valid.width_pos e_pos S) (le_max_left ..)]
  split_ifs
  · same_draws [Sum.elim_inr, gaussS]
  · same_draws [gaussList, PMF.mapM_map, gaussS, ← PMF.map_mapM, after] with ys r
    cases r <;> rfl

/-- The phases from the basis `S` on, if at most `k` of them remain. -/
private theorem mixed_loop (h : Ok P O δ ε) (hB : Fit B ε e) {k : ℕ} (hk : k ≤ 3 * P.n + 1) {S : List (QVec P.n)}
    (hS : Stage B S) (few : P.left e S < k) :
    Mixed B (Icc (P.lo e) (P.hi e)) (k * ((6 * P.c * P.n ^ 3 * P.M ^ P.c + 2 * P.n ^ 2) * P.unit ε))
      ((Alg.loop (phase P B e) S).law (.one O)) := by
  have e_pos : 0 < e := hB.pos h
  have lo_le : P.lo e ≤ P.hi e := (h.lo_mem e_pos).2
  induction k generalizing S with
  | zero => exact absurd few (Nat.not_lt_zero _)
  | succ k ih => ?_
  rw [law_loop h hB hS (by omega)]
  split_ifs with narrow
  · exact (mixed_gaussS (mem_Icc.2 ⟨le_max_right .., max_le narrow lo_le⟩)).mono (by positivity)
  replace narrow := not_le.1 narrow
  have G0 : 0 < gsMaxSq S := gsMaxSq_pos hS.indep (h.n_pos.trans_eq hS.len.symm)
  have width : P.width e S = gsMaxSq S * omegaSq P.n := max_eq_left (lo_le.trans narrow.le)
  refine (mixed_after h hB (b := gsMaxSq S * omegaSq P.n)
    (r := 2 * P.n ^ 2 * P.unit ε + k * ((6 * P.c * P.n ^ 3 * P.M ^ P.c + 2 * P.n ^ 2) * P.unit ε)) (by positivity) _
    (by simp) (by simp +contextual [width, narrow.le]) fun w len hw => ?_).mono (le_of_eq (by simp; ring))
  rw [List.length_range] at hw
  refine (PMF.NearMix.bind_add_pr (S := {l | ¬Spanning (gsMaxSq S / 4) l}) (left_mem_Icc.2 lo_le) (by positivity)
    fun l hl good => ?_).mono (add_le_add_left (pr_not_spanning_shrunk h hB G0.le len hw) _)
  have mem := mem_of_mem_gaussList hB.indep (fun s hs => (h.valid.hi_pos e_pos).trans_le (hw s hs).1) hl
  obtain ⟨S', next⟩ := next_of_spanning hB.indep G0.le mem (not_not.1 good)
  obtain ⟨stage, halved⟩ := hS.next h.n_pos hB.indep mem next
  have fewer : P.left e S' < P.left e S := Par.left_lt (h.valid.hi_pos e_pos) h.n_pos narrow halved
  simpa only [next, Sum.elim_inl] using ih (by omega) stage (by omega)

/-- [MP13] Lemma 3.7, the main procedure. -/
theorem gives_phases (h : Ok P O δ ε) (hB : Fit B ε e) (hG : gsMaxSq (cols B) ≤ 4 ^ P.n * e) :
    Gives O B (Icc (P.lo e) (P.hi e)) (P.N₁ * P.unit ε) (phases P B e) := by
  have e_pos : 0 < e := hB.pos h
  have start : Stage B (cols B) := stage_cols h.n_pos hB.indep
  have few : P.left e (cols B) ≤ 3 * P.n := h.valid.left_le e_pos hG
  exact ⟨(fine_loop h.valid hB.indep h.sound e_pos start few).halts,
    (mixed_loop h hB le_rfl start (Nat.lt_succ_of_le few)).mono (le_of_eq (by simp [Par.N₁]; ring))⟩

omit [NeZero P.q] in
/-- `λ_n ≤ n / λ_1(Λ^*) ≤ n η`, by transference and [Reg09, Claim 2.13]. -/
private theorem lam_le_eta_mul {n : ℕ} {L : Submodule ℤ (Vec (Fin n))} (h : IsDiscreteLattice L) (h0 : L ≠ ⊥)
    (ε_pos : 0 < ε) (ε_le : ε ≤ 1 / 100) :
    successiveMinimum L (latticeRank L) ≤ smoothingParameter ε L * latticeRank L := by
  have one_le := one_le_sqrt_log (x := 1 / ε) (by rw [le_div_iff₀ ε_pos]; linarith)
  have claim : 1 ≤ smoothingParameter ε L * successiveMinimum (dual L) 1 := one_le.trans
    ((div_le_iff₀ (lam_one_pos h.isLat_dual (h.dual_ne_bot h0))).1 (sqrt_div_lam_dual_le_eta h ε_pos))
  calc _ ≤ successiveMinimum L (latticeRank L) * (smoothingParameter ε L * successiveMinimum (dual L) 1) :=
    le_mul_of_one_le_right (lam_nonneg ..) claim
    _ = smoothingParameter ε L * (successiveMinimum L (latticeRank L) * successiveMinimum (dual L) 1) :=
      mul_left_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (lam_mul_lam_one_dual_le h) (eta_nonneg ..)

/-- `‖B̃‖ ≤ √2^n λ_n ≤ √2^n n η` for an LLL-reduced basis. -/
theorem gsMaxSq_reduced_le (h : Ok P O δ ε) (hB : Indep (cols B)) :
    gsMaxSq (cols (reduced B)) ≤ 2 ^ P.n * P.n ^ 2 * smoothingParameter ε (latB B) ^ 2 := by
  obtain ⟨indep, len, span⟩ := basis_reduced hB
  obtain ⟨-, -, -, red, -⟩ := hB.lll
  rw [← cols_reduced hB] at red
  have minimum : successiveMinimum (latB B) P.n ≤ smoothingParameter ε (latB B) * P.n := by
    simpa only [(spans_latB hB).rk_eq_fin] using lam_le_eta_mul hB.isLat (latB_ne_bot h.n_pos hB) h.ε_pos h.ε_le
  have gs_le (i) : ‖gramSchmidt ℝ (fam (cols (reduced B))) i‖ ≤ √2 ^ P.n * (smoothingParameter ε (latB B) * P.n) :=
    calc _ ≤ √2 ^ ((cols (reduced B)).length - (i + 1)) * successiveMinimum (latB B) (i + 1) := by
          rw [← inv_mul_le_iff₀ (by positivity), ← span]
          exact (red.lam_mem indep.isBasis i).1
      _ ≤ √2 ^ P.n * successiveMinimum (latB B) P.n := by
          gcongr
          exacts [one_le_sqrt.2 one_le_two, (Nat.sub_le ..).trans len.le,
            lam_mono hB.isLat (i.2.trans_eq len) (spans_latB hB).rk_eq_fin.ge]
      _ ≤ _ := by gcongr
  calc (gsMaxSq (cols (reduced B)) : ℝ) = maxGramSchmidtNorm (fam (cols (reduced B))) ^ 2 := indep.gsMaxSq_eq
    _ ≤ (√2 ^ P.n * (smoothingParameter ε (latB B) * P.n)) ^ 2 := by
        gcongr
        exact maxGramSchmidtNorm_le (by positivity [eta_nonneg ε (latB B)]) gs_le
    _ = _ := by
        rw [mul_pow, ← pow_mul, mul_comm P.n 2, pow_mul, sq_sqrt zero_le_two]
        ring

theorem Ok.cube_le (h : Ok P O δ ε) : (P.n : ℝ) ^ 3 ≤ 2 ^ P.n := by
  have cube_le : 1 * P.n ^ 3 ≤ 2 ^ P.n := Nat.mul_pow_le_pow_of_base h.large
  exact_mod_cast (one_mul _).ge.trans cube_le

/-- [MP13] Lemma 3.7: `√2 β_∞ η ≤ s ≤ 2 β_∞ β η`. -/
theorem gives_short (h : Ok P O δ ε) (hB : Fit B ε e) (hG : gsMaxSq (cols B) ≤ 4 ^ P.n * e) :
    Gives O B (Icc (P.lo e) (4 * P.b2 * P.bi ^ 2 * e)) (P.N₂ * P.unit ε) (short P B e) := by
  have e_pos : 0 < e := hB.pos h
  have narrowed : Gives O B (Icc (P.hi e) (2 * P.hi e)) _ (via P (phases P B e) _ (narrow P B (P.hi e))) :=
    (gives_phases h hB hG).via (halts_narrow B _) fun w len hw =>
      mixed_narrow h hB len fun s hs =>
        Icc_subset_Icc (h.lo_mem e_pos).1 (by linarith [h.valid.hi_pos e_pos]) (hw s hs)
  obtain ⟨halts, mixed⟩ := narrowed.via (halts_combine B) fun w len hw => mixed_combine h hB len le_rfl hw
  refine ⟨halts, (mixed.of_subset (Icc_subset_Icc (P.hi_div e).ge (le_of_eq ?_))).mono (le_of_eq ?_)⟩
  · rw [Par.hi]
    field_simp
    ring
  · simp [Par.N₂]
    ring

end QL.MP13
