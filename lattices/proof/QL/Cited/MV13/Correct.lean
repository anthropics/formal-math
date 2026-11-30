/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MV13.Cell
import QL.LinAlg.Integer.Vectors
import QL.Algo.Lattice.Routines

/-! # The basic algorithm of Micciancio and Voulgaris [MV13, Section 4]: correctness

For each loop, one round keeps an invariant and lowers the number of rounds that may still come. -/

public section

namespace QL.MV13

open Voronoi Matrix Pointwise
open Alg (Sure)

variable {S : Interface} {ans : AllowedAnswers S} {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ} {L : Submodule ℤ (Fin n → ℤ)}
  {V U : List (Fin n → ℤ)} {t u v w y : Fin n → ℤ}

open Alg (step) in
variable (Q) in
/-- The last two lines of CVP. The target `t` is rational: CVPP runs on `d t` and the lattice `d ℤⁿ`, for a common
denominator `d`. -/
@[expose] def cvpFrom (t : Fin n → ℚ) (V : List (Fin n → ℤ)) : Alg S (Fin n → ℤ) := do
  let d ← step [1313, 3, 4, 0, 1] ((∏ i, (t i).den : ℕ) : ℤ)
  let s : Fin n → ℤ ← step [1313, 3, 4, 0, 2] fun i => (d * t i).num
  let t' ← cvpp Q (← step [1313, 3, 4, 0, 3] (V.map (d • ·))) s
  step [1313, 3, 4, 3] fun i => (s i - t' i) / d

variable (Q) in
/-- CVP (Algorithm 3). -/
@[expose] def cvp (cell : Alg S (List (Fin n → ℤ))) (t : Fin n → ℚ) : Alg S (Fin n → ℤ) := cell.bind (cvpFrom Q t)

/-! ## CVP with preprocessing (Section 4.1) -/

variable (Q L t) in
/-- `y` is a point of `(t + Λ) ∩ c V̄`. -/
structure InCoset (c : ℚ) (y : Fin n → ℤ) : Prop where
  coset : y ≡ t [SMOD L]
  cell : InCell Q L c (ratV y)

variable (Q L t) in
/-- The squared norms below `‖y‖²` of points of `(t + Λ) ∩ 2V̄`. -/
@[expose] def shells (y : Fin n → ℤ) : Set ℚ := {r | r < quadZ Q y ∧ ∃ x, InCoset Q L t 2 x ∧ quadZ Q x = r}

variable (Q L) in
/-- The least `m` such that `t` lies in `2^m V̄`. -/
@[expose] noncomputable def level (t : Fin n → ℤ) : ℕ := sInf {m | InCell Q L (2 ^ m) (ratV t)}

section CVPP

variable (hQ : Q.PosDef)
include hQ

private theorem finite_shells : (shells Q L t y).Finite :=
  ((finite_quadZ_le hQ (quadZ Q y)).image (quadZ Q)).subset fun _ ⟨lt, x, _, e⟩ => ⟨x, e.trans_le lt.le, e⟩

/-- By Lemma 3.7 there are at most `2ⁿ` such norms; so CVPP2 calls itself at most `2ⁿ` times. -/
theorem ncard_shells_le : (shells Q L t y).ncard ≤ 2 ^ n := by
  have : Finite (shells Q L t y) := finite_shells hQ
  choose x valid norm using fun r : shells Q L t y => r.2.2
  exact card_shells_le hQ two_pos (fun r => (valid r).coset) (fun r => mod_cast (valid r).cell) fun r r' e =>
    Subtype.ext ((norm r).symm.trans (e.trans (norm r')))

variable (hV : Covers Q L V)
include hV

/-- An invocation of CVPP2 keeps its target in `(t + Λ) ∩ 2V̄` and shortens it, or it returns a point of the cell. -/
theorem cvpp2Body_sure (h : InCoset Q L t 2 y) : Sure ans (cvpp2Body Q V y) (Sum.elim
    (fun y' => InCoset Q L t 2 y' ∧ quadZ Q y' < quadZ Q y ∧ (shells Q L t y').ncard < (shells Q L t y).ncard)
    fun y' => y' = y ∧ InCoset Q L t 1 y') := by
  refine .bind' (.step (.bind' (.step (.bind' (.step (.pure_ite (fun inside => .pure ?_) fun outside => .pure ?_))))))
  · exact ⟨rfl, h.coset, hV.inCell hQ zero_le_one (of_decide_eq_true inside)⟩
  · obtain ⟨shorter, cell⟩ := hV.sub_best hQ (t := y) (by simpa using outside)
    have next : InCoset Q L t 2 (y - best Q V (ratV y)) := ⟨(sub_modEq y (hV.best_mem _)).trans h.coset,
      cell.mono hQ (h.cell.ratio_le hQ zero_le_two (hV.best_mem _))⟩
    refine ⟨next, shorter, Set.ncard_lt_ncard ⟨fun _ hr => ⟨hr.1.trans shorter, hr.2⟩, fun sub => ?_⟩
      (finite_shells hQ)⟩
    exact (sub ⟨shorter, _, next, rfl⟩).1.false

/-- [MV13, Lemma 4.1 and Remark 4.4], the output. -/
theorem cvpp2_sure (h : InCell Q L 2 (ratV t)) :
    Sure ans (cvpp2 Q V t) fun y => InCoset Q L t 1 y ∧ quadZ Q y ≤ quadZ Q t :=
  .loop (fun y => InCoset Q L t 2 y ∧ quadZ Q y ≤ quadZ Q t) ⟨⟨.rfl, h⟩, le_rfl⟩ fun _ ⟨valid, le⟩ =>
    (cvpp2Body_sure hQ hV valid).mono <| Sum.rec (fun _ h => ⟨h.1, h.2.1.le.trans le⟩) fun _ h => ⟨h.2, h.1 ▸ le⟩

theorem level_le_depth : level Q L t ≤ depth Q V (ratV t) := Nat.sInf_le (hV.inCell_depth hQ _)

/-- The target of CVPP is a valid input of CVPP2 for the lattice `⌈α/2⌉ Λ`. -/
theorem inCell_half (outside : 1 < maxRatio Q V (ratV t)) :
    0 < ⌈maxRatio Q V (ratV t) / 2⌉ ∧ InCell Q (⌈maxRatio Q V (ratV t) / 2⌉ • L) 2 (ratV t) := by
  have inside : InCell Q L (maxRatio Q V (ratV t)) (ratV t) := hV.inCell hQ (one_pos.trans outside).le le_rfl
  generalize maxRatio Q V (ratV t) = α at *
  have pos : 0 < ⌈α / 2⌉ := Int.ceil_pos.2 (by linarith)
  exact ⟨pos, (inCell_smul pos).2 (inside.mono hQ (by linarith [Int.le_ceil (α / 2)]))⟩

/-- A recursive call of CVPP halves the multiple of the cell in which the target lies. -/
theorem cvppBody_sure : Sure ans (cvppBody Q V y) (Sum.elim
    (fun y' => y' ≡ y [SMOD L] ∧ quadZ Q y' ≤ quadZ Q y ∧ level Q L y' < level Q L y) fun y' =>
      y' = y ∧ InCell Q L 1 (ratV y')) := by
  have start : InCell Q L (2 ^ level Q L y) (ratV y) :=
    Nat.sInf_mem (s := {m | InCell Q L (2 ^ m) (ratV y)}) ⟨_, hV.inCell_depth hQ (ratV y)⟩
  unfold cvppBody
  refine .bind' (.step (.bind' (.step (.ite (fun outside => ?_) fun inside => ?_))))
  · obtain ⟨pos, valid⟩ := inCell_half hQ hV outside
    have le : maxRatio Q V (ratV y) ≤ 2 ^ level Q L y := start.ratio_le hQ (by positivity) (hV.best_mem _)
    refine .step_bind ((cvpp2_sure hQ (hV.smul pos) valid).bind fun y' ⟨found, short⟩ =>
      .pure ⟨modEq_of_smul found.coset, short, ?_⟩)
    obtain zero | ⟨m, succ⟩ := (level Q L y).eq_zero_or_eq_succ_pred.imp_right fun e => (⟨_, e⟩ : ∃ m, _ = m + 1)
    · exact absurd (outside.trans_le le) (by simp [zero])
    · rw [succ] at le ⊢
      have halved : ⌈maxRatio Q V (ratV y) / 2⌉ ≤ 2 ^ m := Int.ceil_le.2 (by num [pow_succ (2 : ℚ) m])
      exact Nat.lt_succ_of_le
        (Nat.sInf_le (((inCell_smul pos).1 found.cell).mono hQ (by rw [one_mul]; exact_mod_cast halved)))
  · exact .pure ⟨rfl, hV.inCell hQ zero_le_one (not_lt.1 inside)⟩

/-- [MV13, Theorem 4.2 and Remarks 4.4, 4.5], the output: a shortest vector of `t + Λ`. -/
theorem cvpp_sure (t : Fin n → ℤ) : Sure ans (cvpp Q V t) (ShortestIn (quadZ Q) L t) :=
  .loop (· ≡ t [SMOD L]) .rfl fun _ coset => (cvppBody_sure hQ hV).mono <|
    Sum.rec (fun _ h => h.1.trans coset) fun _ h => (shortestIn_iff hQ).2 ⟨h.1 ▸ coset, h.2⟩

end CVPP

/-! ## Rank reduction (Section 4.2) -/

/-- The integer number `j` in the order of `layer` has a distance between `j/2` and `(j + 1)/2` from `-α`. -/
private theorem abs_layer_mem (α : ℚ) (j : ℕ) : |layer α j + α| ∈ Set.Icc ((j : ℚ) / 2) ((j + 1) / 2) := by
  have near := abs_le.1 (abs_sub_round (-α))
  have step : 2 * zigzag j = j ∨ 2 * zigzag j = -(j + 1) := by
    unfold zigzag
    split_ifs <;> omega
  qify at step
  rw [layer, Set.mem_Icc, le_abs, abs_le]
  split_ifs <;> push_cast <;> rcases step with even | odd
  · exact ⟨.inl (by linarith), by linarith, by linarith⟩
  · exact ⟨.inr (by linarith), by linarith, by linarith⟩
  · exact ⟨.inr (by linarith), by linarith, by linarith⟩
  · exact ⟨.inl (by linarith), by linarith, by linarith⟩

theorem sq_layer_mono (α : ℚ) {j j' : ℕ} (h : j ≤ j') : (layer α j + α) ^ 2 ≤ (layer α j' + α) ^ 2 := by
  rcases h.eq_or_lt with rfl | lt
  · rfl
  refine sq_le_sq.2 ?_
  calc |layer α j + α| ≤ (j + 1) / 2 := (abs_layer_mem α j).2
    _ ≤ j' / 2 := by gcongr; exact mod_cast lt
    _ ≤ |layer α j' + α| := (abs_layer_mem α j').1

theorem layer_surjective (α : ℚ) (i : ℤ) : ∃ j, layer α j = i := by
  have onto (z : ℤ) : ∃ j, zigzag j = z := by
    unfold zigzag
    rcases le_or_gt 0 z with h | h
    · exact ⟨2 * z.toNat, by split_ifs <;> omega⟩
    · exact ⟨2 * (-z).toNat - 1, by split_ifs <;> omega⟩
  simp only [layer]
  split_ifs
  · exact (onto (i - round (-α))).imp fun j e => by omega
  · exact (onto (round (-α) - i)).imp fun j e => by omega

section Loop

variable {b : Fin n → ℤ} {τ₂ α β : ℚ} {cvp : (Fin n → ℤ) → Alg S (Fin n → ℤ)}

/-- The coset `t + (L + ℤb)` is the union of the layers `t + ib + L`. -/
private theorem modEq_sup_iff : w ≡ t [SMOD L ⊔ ℤ ∙ b] ↔ ∃ i : ℤ, w ≡ t + i • b [SMOD L] := by
  simp only [SModEq.sub_mem, Submodule.mem_sup, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y, hy, _, ⟨i, rfl⟩, e⟩
    exact ⟨i, by rwa [← sub_sub, ← e, add_sub_cancel_right]⟩
  · rintro ⟨i, h⟩
    exact ⟨_, h, _, ⟨i, rfl⟩, by abel⟩

variable (Q L t b α) in
/-- What holds of the state `s` of RankReduce at the beginning of a round. -/
structure Seen (s : ℕ × (Fin n → ℤ)) : Prop where
  coset : s.2 ≡ t [SMOD L ⊔ ℤ ∙ b]
  short : quadZ Q s.2 ≤ quadZ Q t
  seen : ∀ j < s.1, ∀ w, w ≡ t + layer α j • b [SMOD L] → quadZ Q s.2 ≤ quadZ Q w

variable (Q L t b τ₂ α β) in
/-- The setting of Lemma 4.7: `L` is the lower lattice, `ℓᵢ² = (i + α)² β + τ²` bounds the squared norms in the
layer `t + i b + L` from below, and some vector of the coset has squared norm at most `μ² + τ²`, `2μ / ‖b*‖ < h`. -/
@[sign] structure Layered (h : ℕ) : Prop where
  pos : 0 < β
  low : ∀ (i : ℤ) w, w ≡ t + i • b [SMOD L] → (i + α) ^ 2 * β + τ₂ ≤ quadZ Q w
  cover : ∃ w, w ≡ t [SMOD L ⊔ ℤ ∙ b] ∧ 4 * (quadZ Q w - τ₂) < h ^ 2 * β

theorem seen_start : Seen Q L t b α (0, t) := ⟨.rfl, le_rfl, by simp⟩

variable {h : ℕ} {s : ℕ × (Fin n → ℤ)} (H : Layered Q L t b τ₂ α β h) (hs : Seen Q L t b α s)
include H hs

/-- If `ℓᵢ² ≥ ‖r‖²`, then `r` is optimal. -/
private theorem Seen.shortest (stop : quadZ Q s.2 ≤ (layer α s.1 + α) ^ 2 * β + τ₂) :
    ShortestIn (quadZ Q) (L ⊔ ℤ ∙ b) t s.2 := by
  refine ⟨hs.coset, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := modEq_sup_iff.1 hw
  obtain ⟨j, rfl⟩ := layer_surjective α i
  refine (lt_or_ge j s.1).elim (hs.seen j · w hi) fun hj => (stop.trans ?_).trans (H.low _ w hi)
  gcongr ?_ * β + τ₂
  exact sq_layer_mono α hj

/-- After `h` iterations the loop terminates. -/
private theorem Seen.lt (running : (layer α s.1 + α) ^ 2 * β + τ₂ < quadZ Q s.2) : s.1 < h := by
  obtain ⟨w, hw, short⟩ := H.cover
  have late {j} (hj : h ≤ j) : quadZ Q w < (layer α j + α) ^ 2 * β + τ₂ :=
    calc quadZ Q w < (h / 2) ^ 2 * β + τ₂ := by linarith
      _ ≤ (j / 2) ^ 2 * β + τ₂ := by gcongr
      _ ≤ (layer α j + α) ^ 2 * β + τ₂ := by
          gcongr ?_ * β + τ₂
          exact sq_le_sq.2 ((abs_of_nonneg (by positivity)).trans_le (abs_layer_mem α j).1)
  obtain ⟨i, hi⟩ := modEq_sup_iff.1 hw
  obtain ⟨j, rfl⟩ := layer_surjective α i
  have early : j < h := lt_of_not_ge fun le => (late le).not_ge (H.low _ w hi)
  exact lt_of_not_ge fun le => ((late le).trans running).not_ge (hs.seen j (early.trans_le le) w hi)

variable (hcvp : ∀ x, Sure ans (cvp x) (ShortestIn (quadZ Q) L x))
include hcvp

theorem rankBody_sure : Sure ans (rankBody Q t b τ₂ α β cvp s) (Sum.elim
    (fun s' => Seen Q L t b α s' ∧ s'.1 = s.1 + 1 ∧ s.1 < h)
    fun r => r = s.2 ∧ ShortestIn (quadZ Q) (L ⊔ ℤ ∙ b) t r) := by
  unfold rankBody
  refine .bind' (.step (.bind' (.step (.ite (fun running => ?_) fun stop => ?_))))
  · refine (hcvp _).bind fun r' found => .bind' (.step (.pure ⟨?_, rfl, hs.lt H running⟩))
    have seen {x} (le_old : quadZ Q x ≤ quadZ Q s.2) (le_new : quadZ Q x ≤ quadZ Q r') (j) (hj : j < s.1 + 1) (w)
        (hw : w ≡ t + layer α j • b [SMOD L]) : quadZ Q x ≤ quadZ Q w := by
      rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | lt
      exacts [le_new.trans (found.le w hw), le_old.trans (hs.seen j lt w hw)]
    split_ifs with shorter
    · exact ⟨modEq_sup_iff.2 ⟨_, found.modEq⟩, shorter.le.trans hs.short, seen shorter.le le_rfl⟩
    · exact ⟨hs.coset, hs.short, seen le_rfl (not_lt.1 shorter)⟩
  · exact .pure ⟨rfl, hs.shortest H (not_lt.1 stop)⟩

omit hs in
/-- [MV13, Lemma 4.7], the output. -/
theorem rankLoop_sure : Sure ans (rankLoop Q t b τ₂ α β cvp) (ShortestIn (quadZ Q) (L ⊔ ℤ ∙ b) t) :=
  .loop (Seen Q L t b α) seen_start fun _ hs => (rankBody_sure H hs hcvp).mono <|
    Sum.rec (fun _ h => h.1) fun _ h => h.2

end Loop

/-! ## What the lists of the algorithm contain -/

theorem two_smul_unitFlag_succ (k : Fin n) :
    (2 : ℤ) • unitFlag n (k + 1) = (2 : ℤ) • unitFlag n k ⊔ ℤ ∙ (2 : ℤ) • unitVec n k := by
  rw [unitFlag_succ, Submodule.smul_sup', Submodule.smul_span, Set.smul_set_singleton]

/-- The list `U` of lattice vectors has a shortest vector from each coset `v + 2Λ`, and at most `2ⁿ` members. -/
structure Classes (Q : Matrix (Fin n) (Fin n) ℚ) (L : Submodule ℤ (Fin n → ℤ)) (U : List (Fin n → ℤ)) : Prop where
  length : U.length ≤ 2 ^ n
  shortest : ∀ u ∈ U, u ∈ L ∧ ShortestIn (quadZ Q) ((2 : ℤ) • L) u u
  all : ∀ v ∈ L, ∃ u ∈ U, u ≡ v [SMOD (2 : ℤ) • L]

/-- By Voronoi's theorem, `±U` contains the relevant vectors. -/
theorem Classes.covers (h : Classes Q L U) : Covers Q L (U ++ U.map (-·)) := by
  refine ⟨List.forall_mem_append.2 ⟨fun u hu => (h.shortest u hu).1,
    List.forall_mem_map.2 fun u hu => neg_mem (h.shortest u hu).1⟩, fun x hx => ?_⟩
  obtain ⟨u, hu, same⟩ := h.all x hx.mem
  rcases hx.eq_or_eq_neg_of_shortestIn ((h.shortest u hu).2.congr same) with rfl | rfl
  · exact List.mem_append_left _ hu
  · exact List.mem_append_right _ (List.mem_map.2 ⟨_, hu, neg_neg x⟩)

/-- `V` lists the relevant vectors of `L`, each once. -/
structure Cell (Q : Matrix (Fin n) (Fin n) ℚ) (L : Submodule ℤ (Fin n → ℤ)) (V : List (Fin n → ℤ)) : Prop where
  nodup : V.Nodup
  mem_iff : ∀ v, v ∈ V ↔ IsRel (quadZ Q) L v

theorem Cell.covers (h : Cell Q L V) : Covers Q L V := .of_iff h.mem_iff

/-- After the members of `done`, VFilter holds the relevant vectors among them. -/
structure Filtered (Q : Matrix (Fin n) (Fin n) ℚ) (L : Submodule ℤ (Fin n → ℤ)) (done V : List (Fin n → ℤ)) : Prop where
  nodup : V.Nodup
  mem_iff : ∀ v, v ∈ V ↔ v ∈ done ∧ IsRel (quadZ Q) L v

theorem val_of_tail_finRange {done rest : List (Fin n)} {k : Fin n} (e : (List.finRange n).tail = done ++ k :: rest) :
    k.1 = min n 1 + done.length := by
  have entry := congrArg (·[done.length]?) e
  simp only [List.getElem?_tail, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at entry
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.1 entry
  have := k.2
  simp only [List.getElem_finRange, Fin.ext_iff, Fin.val_cast] at same
  omega

variable (Q) in
/-- What holds in VoronoiCell after the ranks in `done`. -/
abbrev CellAfter (done : List (Fin n)) (V : List (Fin n → ℤ)) : Prop := Cell Q (unitFlag n (min n 1 + done.length)) V

theorem CellAfter.cell {done rest : List (Fin n)} {k : Fin n} (h : CellAfter Q done V)
    (e : (List.finRange n).tail = done ++ k :: rest) : Cell Q (unitFlag n k) V := val_of_tail_finRange e ▸ h

theorem Cell.after {done rest : List (Fin n)} {k : Fin n} (h : Cell Q (unitFlag n (k + 1)) V)
    (e : (List.finRange n).tail = done ++ k :: rest) : CellAfter Q (done ++ [k]) V := by
  rwa [CellAfter, List.length_append, List.length_singleton, ← add_assoc, ← val_of_tail_finRange e]

variable (hQ : Q.PosDef)
include hQ

private theorem add_perpSq_le_quadZ (k : Fin n) :
    gsSq Q k * gsCoord (ortho Q) w k ^ 2 + perpSq (ortho Q) k w ≤ quadZ Q w := by
  let part (l) := gsSq Q l * gsCoord (ortho Q) w l ^ 2
  have nonneg (l) : 0 ≤ part l := mul_nonneg (gsSq_pos hQ l).le (sq_nonneg _)
  calc part k + ∑ l, (if k < l then part l else 0)
      = ∑ l, ((if l = k then part l else 0) + if k < l then part l else 0) := by simp [Finset.sum_add_distrib]
    _ ≤ ∑ l, part l := Finset.sum_le_sum fun l _ => by
        rcases lt_trichotomy l k with lt | rfl | lt
        · simp [lt.ne, lt.not_gt, nonneg]
        · simp
        · simp [lt.ne', lt]
    _ = quadZ Q w := (quadZ_eq_sum_gsCoord hQ w).symm

/-- The squared norms in a layer are at least `ℓᵢ²`. -/
private theorem le_quadZ_of_mem_layer (k : Fin n) (i : ℤ) (w)
    (hw : w ≡ t + i • (2 : ℤ) • unitVec n k [SMOD (2 : ℤ) • unitFlag n k]) :
    (i + gsCoord (ortho Q) t k / 2) ^ 2 * (4 * gsSq Q k) + perpSq (ortho Q) k t ≤ quadZ Q w := by
  have diff := mem_unitFlag.1 (SModEq.sub_mem.1 (modEq_of_smul hw))
  have above (j) (lt : k < j) : w j = t j := by
    simpa [unitVec, Fin.val_ne_of_ne lt.ne', sub_eq_zero] using diff j lt.le
  have last : w k = t k + i * 2 := by simpa [unitVec, sub_eq_zero] using diff k le_rfl
  have coord : gsCoord (ortho Q) w k = gsCoord (ortho Q) t k + i * 2 := by
    num [gsCoord_congr (Q := Q) above]
  have perp : perpSq (ortho Q) k w = perpSq (ortho Q) k t := by
    refine Finset.sum_congr rfl fun l _ => ite_congr rfl (fun lt => ?_) fun _ => rfl
    have same := gsCoord_congr (Q := Q) fun j (hj : l < j) => above j (lt.trans hj)
    rw [above l lt, sub_left_inj] at same
    rw [same]
  calc _ = gsSq Q k * gsCoord (ortho Q) w k ^ 2 + perpSq (ortho Q) k w := by
        rw [coord, perp]
        ring
    _ ≤ quadZ Q w := add_perpSq_le_quadZ hQ k

section Reduced

variable (hr : IsLLL Q) (k : Fin n)
include hr

/-- [MV13, Lemma 4.6]: `μ(Λ_K)² < 2^(K-2) ‖b_K*‖²` for an LLL-reduced basis, `K = k + 1`. -/
theorem exists_near_lll {s : Fin n → ℚ} (hs : ∀ i : Fin n, k.1 + 1 ≤ i → s i = 0) :
    ∃ y ∈ unitFlag n (k + 1), far Q s y < 2 ^ (k.1 + 1) / 4 * gsSq Q k := by
  have range : ({i | i.1 < k.1 + 1} : Finset (Fin n)) = Finset.Iic k := Finset.ext (by simp)
  obtain ⟨y, hy, near⟩ := exists_near hQ hs
  refine ⟨y, hy, ?_⟩
  calc far Q s y ≤ 1 / 4 * ∑ i ∈ Finset.Iic k, gsSq Q i := range ▸ near
    _ ≤ 1 / 4 * ((2 ^ (k.1 + 1) - 1) * gsSq Q k) := by
        gcongr
        exact hr.sum_gsSq_le hQ k
    _ < 2 ^ (k.1 + 1) / 4 * gsSq Q k := by linarith [gsSq_pos hQ k]

/-- By Lemma 4.6, RankReduce searches at most `2^⌊(k + 2) / 2⌋` layers of the lattice `2Λ_(k+1)`. -/
theorem layered (ht : t ∈ unitFlag n (k + 1)) : Layered Q ((2 : ℤ) • unitFlag n k) t ((2 : ℤ) • unitVec n k)
    (perpSq (ortho Q) k t) (gsCoord (ortho Q) t k / 2) (4 * gsSq Q k) (2 ^ ((k.1 + 2) / 2)) := by
  obtain ⟨x, hx, near⟩ := exists_near_lll hQ hr k (s := -(2 : ℚ)⁻¹ • ratV t) fun i hi => by
    simp [mem_unitFlag.1 ht i hi]
  have coset : t + 2 • x ≡ t [SMOD (2 : ℤ) • unitFlag n (k + 1)] := modEq_two_iff.2 ⟨x, hx, rfl⟩
  have perp : 0 ≤ perpSq (ortho Q) k t :=
    Finset.sum_nonneg fun l _ => ite_nonneg (mul_nonneg (gsSq_pos hQ l).le (sq_nonneg _)) le_rfl
  refine ⟨by positivity, le_quadZ_of_mem_layer hQ k, _, two_smul_unitFlag_succ k ▸ coset, ?_⟩
  calc 4 * (quadZ Q (t + 2 • x) - perpSq (ortho Q) k t) < 2 ^ (k.1 + 1) * (4 * gsSq Q k) := by
        linarith [quadZ_add_two_smul_eq_far Q t x]
    _ ≤ 2 ^ ((k.1 + 2) / 2 * 2) * (4 * gsSq Q k) := by gcongr; exacts [one_le_two, by omega]
    _ = _ := by rw [pow_mul]; norm_cast

end Reduced

/-- For every basis, RankReduce sees finitely many layers. -/
private theorem exists_layered (k : Fin n) : ∃ h, Layered Q ((2 : ℤ) • unitFlag n k) t ((2 : ℤ) • unitVec n k)
    (perpSq (ortho Q) k t) (gsCoord (ortho Q) t k / 2) (4 * gsSq Q k) h := by
  have pos := gsSq_pos hQ k
  obtain ⟨h, large⟩ := exists_nat_gt (4 * (quadZ Q t - perpSq (ortho Q) k t) / (4 * gsSq Q k))
  refine ⟨h, by positivity, le_quadZ_of_mem_layer hQ k, t, .rfl, ?_⟩
  calc _ < h * (4 * gsSq Q k) := (div_lt_iff₀ (by positivity)).1 large
    _ ≤ h ^ 2 * (4 * gsSq Q k) := by gcongr; exact_mod_cast Nat.le_self_pow two_ne_zero h

/-- RankReduce for the lattice `2Λ_(k+1)`, by Lemma 4.7: a shortest vector of `t + 2Λ_(k+1)`. -/
theorem rankReduce_sure (k : Fin n) {cvp : (Fin n → ℤ) → Alg S (Fin n → ℤ)}
    (hcvp : ∀ x, Sure ans (cvp x) (ShortestIn (quadZ Q) ((2 : ℤ) • unitFlag n k) x)) :
    Sure ans (rankReduce Q (ortho Q) k t cvp) (ShortestIn (quadZ Q) ((2 : ℤ) • unitFlag n (k + 1)) t) :=
  have ⟨_, layered⟩ := exists_layered (t := t) hQ k
  .bind' (.step (.bind' (.step (two_smul_unitFlag_succ k ▸ rankLoop_sure layered hcvp))))

/-! ## Computing the Voronoi cell (Section 4.3) -/

/-- [MV13, Lemma 4.8], the output. -/
theorem vRelevant_sure (k : Fin n) (hV : Covers Q (unitFlag n k) V) :
    Sure ans (vRelevant Q (ortho Q) k V) (Classes Q (unitFlag n (k + 1))) := by
  refine .step_bind ((Sure.collect fun c hc =>
    rankReduce_sure hQ k (cvpp_sure hQ (hV.smul two_pos))).mono ?_)
  rintro U ⟨length, shortest⟩
  refine ⟨length.trans_le (Nat.pow_le_pow_right two_pos k.2), fun u hu => ?_, fun v hv => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hu
    exact ⟨mem_of_modEq (modEq_of_smul (shortest c hc).modEq) (digits_mem_unitFlag (length ▸ hc)),
      (shortest c hc).congr (shortest c hc).modEq.symm⟩
  · obtain ⟨c, hc, represents⟩ := exists_digits_modEq hv
    exact ⟨_, List.getElem_mem (length ▸ hc), (shortest c _).modEq.trans represents⟩

/-- The test of VFilter says that `u/2` lies in `H_v`. -/
private theorem lt_quadZ_two_smul_sub_iff :
    quadZ Q u < quadZ Q (2 • v - u) ↔ Q.bilin (ratV u) (ratV v) < quadZ Q v := by
  have reflect : 2 • v - u = -(u + 2 • -v) := by module
  rw [reflect, quadZ_neg, quadZ_add_two_smul hQ.isSymm, map_neg, map_neg, quadZ_neg]
  constructor <;> intro <;> linarith

/-- The first observation in the proof of [MV13, Lemma 4.9]. -/
private theorem lt_of_isRel (hu : IsRel (quadZ Q) L u) (hv : v ∈ L) (ne_zero : v ≠ 0) (ne : v ≠ u) :
    quadZ Q u < quadZ Q (2 • v - u) :=
  (lt_quadZ_two_smul_sub_iff hQ).2 (hu.bilin_lt hQ hv ne_zero ne)

/-- The second observation in the proof of [MV13, Lemma 4.9]. -/
private theorem exists_isRel_le (hu : u ∈ L) (ne : u ≠ 0) (not_rel : ¬IsRel (quadZ Q) L u) :
    ∃ v, IsRel (quadZ Q) L v ∧ quadZ Q v < quadZ Q u ∧ quadZ Q (2 • v - u) ≤ quadZ Q u := by
  simpa only [← not_lt, lt_quadZ_two_smul_sub_iff hQ] using exists_isRel_le_pair hQ hu ne not_rel

/-- A vector passes the test if and only if it is relevant and new. -/
private theorem Filtered.passes_iff {done} (h : Filtered Q L done V) (hu : u ∈ L) (ne : u ≠ 0)
    (shorter : ∀ x, IsRel (quadZ Q) L x → quadZ Q x < quadZ Q u → x ∈ done) :
    (∀ v ∈ V, quadZ Q u < quadZ Q (2 • v - u)) ↔ IsRel (quadZ Q) L u ∧ u ∉ V := by
  refine ⟨fun passes => ⟨by_contra fun not_rel => ?_, fun mem => ?_⟩, fun ⟨rel, new⟩ x hx => ?_⟩
  · obtain ⟨x, hx, lt, le⟩ := exists_isRel_le hQ hu ne not_rel
    exact (passes x ((h.mem_iff x).2 ⟨shorter x hx lt, hx⟩)).not_ge le
  · simpa [two_smul] using passes u mem
  · have x_rel := ((h.mem_iff x).1 hx).2
    exact lt_of_isRel hQ rel x_rel.mem x_rel.ne (ne_of_mem_of_not_mem hx new)

private theorem Filtered.step (hU : Covers Q L U) {done rest} (h : Filtered Q L done V)
    (e : ((U.filter (· ≠ 0)).mergeSort fun u w => quadZ Q u ≤ quadZ Q w) = done ++ u :: rest) :
    Filtered Q L (done ++ [u]) (if V.all fun v => quadZ Q u < quadZ Q (2 • v - u) then V ++ [u] else V) := by
  have mem {x} : x ∈ done ++ u :: rest ↔ x ∈ U ∧ x ≠ 0 := by simp [← e]
  have sorted : (done ++ u :: rest).Pairwise fun u w => quadZ Q u ≤ quadZ Q w := by
    simpa [← e] using List.pairwise_mergeSort (le := fun u w => decide (quadZ Q u ≤ quadZ Q w))
      (fun _ _ _ => by simpa using le_trans) (fun _ _ => by simpa using le_total ..) (U.filter (· ≠ 0))
  obtain ⟨listed, ne⟩ := mem.1 (List.mem_append_right _ List.mem_cons_self)
  have shorter (x) (hx : IsRel (quadZ Q) L x) (lt : quadZ Q x < quadZ Q u) : x ∈ done := by
    refine (List.mem_append.1 (mem.2 ⟨hU.rel x hx, hx.ne⟩)).resolve_right fun later => lt.not_ge ?_
    rcases List.mem_cons.1 later with rfl | later
    exacts [le_rfl, (List.pairwise_cons.1 (List.pairwise_append.1 sorted).2.1).1 x later]
  have test : (V.all fun v => quadZ Q u < quadZ Q (2 • v - u)) ↔ IsRel (quadZ Q) L u ∧ u ∉ V := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using h.passes_iff hQ (hU.mem u listed) ne shorter
  split_ifs with passes <;> rw [test] at passes
  · exact ⟨List.nodup_append.2 ⟨h.nodup, List.nodup_singleton _, by grind⟩, fun v => by grind [h.mem_iff]⟩
  · exact ⟨h.nodup, fun v => by grind [h.mem_iff]⟩

theorem filterBody_sure (hU : Covers Q L U) {done rest} (h : Filtered Q L done V)
    (e : ((U.filter (· ≠ 0)).mergeSort fun u w => quadZ Q u ≤ quadZ Q w) = done ++ u :: rest) :
    Sure ans (filterBody Q u V) (Filtered Q L (done ++ [u])) :=
  .bind' (.step (.bind' (.step (by exact .pure (h.step hQ hU e)))))

/-- [MV13, Lemma 4.9], the output. -/
theorem vFilter_sure (hU : Covers Q L U) : Sure ans (vFilter Q U) (Cell Q L) :=
  (Sure.forEach (Filtered Q L) ⟨.nil, by simp⟩ fun _ _ _ _ e h => filterBody_sure hQ hU h e).mono fun _ h =>
    ⟨h.nodup, fun v => (h.mem_iff v).trans (and_iff_right_of_imp fun hv => by simp [hU.rel v hv, hv.ne])⟩

/-- `V(L(b₁)) = {b₁, -b₁}`. -/
private theorem isRel_unitFlag_one (hn : 0 < n) :
    IsRel (quadZ Q) (unitFlag n 1) v ↔ v = unitVec n 0 ∨ v = -unitVec n 0 := by
  set b := unitVec n 0
  have multiple {x} (hx : x ∈ unitFlag n 1) : ∃ c : ℤ, x = c • b :=
    ⟨_, by simpa using modEq_layer (k := ⟨0, hn⟩) hx⟩
  have mem : b ∈ unitFlag n 1 := unitVec_mem_unitFlag
  have ne : b ≠ 0 := fun e => by simpa [b, unitVec] using congrFun e ⟨0, hn⟩
  have pos := quadZ_pos hQ ne
  have rel : IsRel (quadZ Q) (unitFlag n 1) b := by
    refine ⟨mem, ne, fun y hy le => ?_⟩
    obtain ⟨c, rfl⟩ := multiple hy
    have odd : b + 2 • c • b = (1 + 2 * c) • b := by module
    rw [odd, quadZ_zsmul, mul_le_iff_le_one_left pos, sq_le_one_iff_abs_le_one, abs_le] at le
    norm_cast at le
    obtain rfl | rfl : c = 0 ∨ c = -1 := by omega
    exacts [.inl (by module), .inr (by module)]
  refine ⟨fun hv => ?_, fun h => h.elim (· ▸ rel) (· ▸ rel.neg)⟩
  by_contra! other
  obtain ⟨c, rfl⟩ := multiple hv.mem
  have upper := hv.bilin_lt hQ mem ne other.1.symm
  have lower := hv.bilin_lt hQ (neg_mem mem) (neg_ne_zero.2 ne) other.2.symm
  rw [ratV_zsmul, LinearMap.map_smul₂, smul_eq_mul, bilin_self, ← quadZ, mul_lt_iff_lt_one_left pos] at upper
  rw [map_neg, map_neg, quadZ_neg, ratV_zsmul, LinearMap.map_smul₂, smul_eq_mul, bilin_self, ← quadZ, ← neg_mul,
    mul_lt_iff_lt_one_left pos] at lower
  norm_cast at upper lower
  obtain rfl : c = 0 := by omega
  exact hv.ne (zero_smul ..)

/-- The list `V₁` with which VoronoiCell starts. -/
theorem cell_start : Cell Q (unitFlag n (min n 1)) (if n = 0 then [] else [unitVec n 0, -unitVec n 0]) := by
  split_ifs with hn
  · exact ⟨.nil, fun v => iff_of_false List.not_mem_nil fun h => h.ne (by subst hn; exact Subsingleton.elim ..)⟩
  · rw [min_eq_right (by omega)]
    refine ⟨List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩,
      fun v => by simp [isRel_unitFlag_one hQ (Nat.pos_of_ne_zero hn)]⟩
    simpa [unitVec] using fun e : unitVec n 0 = -unitVec n 0 => congrFun e ⟨0, Nat.pos_of_ne_zero hn⟩

/-- If VRelevant is correct, the loop of VoronoiCell passes from the relevant vectors in rank `k` to those in rank
`k + 1`. -/
theorem cellBody_sure {rel : Fin n → List (Fin n → ℤ) → Alg S (List (Fin n → ℤ))} {k : Fin n}
    (hrel : Sure ans (rel k V) (Classes Q (unitFlag n (k + 1)))) :
    Sure ans (cellBody Q rel k V) (Cell Q (unitFlag n (k + 1))) :=
  .bind' (.step (hrel.bind fun _ hU => vFilter_sure hQ hU.covers))

theorem cellLoop_sure {rel : Fin n → List (Fin n → ℤ) → Alg S (List (Fin n → ℤ))}
    (hrel : ∀ (k : Fin n) V, Cell Q (unitFlag n k) V → Sure ans (rel k V) (Classes Q (unitFlag n (k + 1)))) :
    Sure ans (.forEach (List.finRange n).tail (if n = 0 then [] else [unitVec n 0, -unitVec n 0]) (cellBody Q rel))
      (Cell Q ⊤) := by
  refine (Sure.forEach (CellAfter Q) (cell_start hQ) fun done k rest V e h =>
    (cellBody_sure hQ (hrel k V (h.cell e))).mono fun _ h => h.after e).mono fun V h => ?_
  rwa [CellAfter, List.length_tail, List.length_finRange, show min n 1 + (n - 1) = n by omega, unitFlag_top] at h

/-- The proof of [MV13, Theorems 4.10 and 5.4]: if VRelevant is correct for the bases that Preprocess
returns, VoronoiCell lists the relevant vectors of `(ℤⁿ, Q)`. -/
theorem voronoiCell_sure {Good : Matrix (Fin n) (Fin n) ℚ → Prop} {pre : Alg S (Matrix (Fin n) (Fin n) ℤ)}
    {rel : Matrix (Fin n) (Fin n) ℚ → Ortho n → Fin n → List (Fin n → ℤ) → Alg S (List (Fin n → ℤ))}
    (hpre : Sure ans pre fun B => IsUnit B.det ∧ Good (rowsGram Q B))
    (hrel : ∀ G (k : Fin n) V, G.PosDef → Good G → Cell G (unitFlag n k) V →
      Sure ans (rel G (ortho G) k V) (Classes G (unitFlag n (k + 1)))) :
    Sure ans (voronoiCell Q pre rel) (Cell Q ⊤) := by
  refine hpre.bind fun B ⟨unit, good⟩ => .step_bind (.step_bind ?_)
  have pos := posDef_rowsGram hQ unit.ne_zero
  refine (cellLoop_sure pos fun k V => hrel _ k V pos good).bind fun V h =>
    .pure ⟨h.nodup.map fun x y e => ?_, fun v => mem_map_vecMul_iff hQ unit h.mem_iff⟩
  simpa [mul_nonsing_inv B unit] using congrArg (· ᵥ* B⁻¹) e

/-- VoronoiCell lists the relevant vectors. -/
theorem basicCell_sure : Sure ans (basicCell Q) (Cell Q ⊤) :=
  voronoiCell_sure hQ (Good := IsLLL) ((sure_lllText hQ).mono fun _ e => e ▸ lllRat_spec hQ)
    fun _ k _ pos _ hV => vRelevant_sure pos k hV.covers

/-! ## Shortest and closest vectors -/

variable {cell : Alg S (List (Fin n → ℤ))} (hcell : Sure ans cell (Cell Q ⊤))
include hcell

/-- [MV13, Corollary 4.11 and the first part of Corollary 5.5], the output. -/
theorem svp_sure (hn : n ≠ 0) : Sure ans (svp Q cell) (IsShortest Q) :=
  hcell.bind fun _ h => .step (isShortest_least hQ h.mem_iff hn)

/-- [MV13, Corollary 5.6], the output. -/
theorem cvp_sure (t : Fin n → ℚ) : Sure ans (cvp Q cell t) fun x => ∀ y, far Q t x ≤ far Q t y := by
  have den_dvd (i) : (t i).den ∣ ∏ i, (t i).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have den_pos : 0 < ∏ i, (t i).den := Finset.prod_pos fun i _ => (t i).den_pos
  refine hcell.bind fun V hV => .step_bind (.step_bind ?_)
  generalize ∏ i, (t i).den = m at den_dvd den_pos
  set d : ℤ := ↑m
  set s : Fin n → ℤ := fun i => (d * t i).num
  have pos : 0 < d := Int.natCast_pos.2 den_pos
  have target : ratV s = (d : ℚ) • t := funext fun i => by
    obtain ⟨z, hz⟩ := Rat.exists_int_mul_iff.2 (den_dvd i)
    simp [s, d, hz]
  refine .step_bind ((cvpp_sure hQ (hV.covers.smul pos) s).bind fun w found => .step fun y => ?_)
  obtain ⟨coset, cell⟩ := (shortestIn_iff hQ).1 found
  obtain ⟨x, -, hw⟩ := modEq_smul_iff.1 coset
  have output : (fun i => (s i - w i) / d) = -x := funext fun i => by simp [hw, Int.neg_ediv_of_dvd, pos.ne']
  have scaled : ratV w = (d : ℚ) • (t - ratV (-x)) := by
    rw [hw, map_add, target, ratV_zsmul, map_neg]
    module
  have inside : InCell Q ⊤ 1 (t - ratV (-x)) := fun v hv => by
    have side := (inCell_smul pos).1 cell v hv
    rw [scaled, LinearMap.map_smul₂, smul_eq_mul] at side
    exact le_of_mul_le_mul_left (by linarith) (Int.cast_pos.2 pos : (0 : ℚ) < d)
  simpa [output] using inside.far_le hQ (v := y + x) trivial

end QL.MV13
