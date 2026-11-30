/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Matrix.Denominator
import QL.Run.Inside.Det
import QL.LinAlg.Positive.Factor
public import QLStatement.Base.Tie.Text.Calls
import QL.Comb.List.Basic
import QL.Text.Alg.Loops.Lists
public import QLStatement.Base.Routines.Lattice
public import QL.Lattice.Reduce.LLL.Size
import QL.Analysis.Operator.Form
import QL.Comb.List.Split
import QL.LinAlg.Form.Integer

/-! # The text of the algorithm of [LLL82]: its runs, its output, termination, what it keeps -/

public section

namespace QL

open Matrix
open Alg hiding pure bind

/-- A loop over a list whose rounds compute a function. -/
theorem Alg.out_forEach_foldl {S : Interface} {ans : AllowedAnswers S} {β σ : Type} {g : β → σ → Alg S σ}
    {f : σ → β → σ} (round : ∀ l t t', (g l t).Out ans t' ↔ t' = f t l) {v : List β} {s t : σ} :
    (forEach v s g).Out ans t ↔ t = v.foldl f s :=
  ⟨Sure.forEach (fun u t => t = u.foldl f s) rfl (fun u l _ _ _ e _ o => by simp_all) t,
    fun e => e ▸ .forEach fun _ _ _ => (round ..).2 rfl⟩

/-- A loop over a list whose rounds are single steps. -/
theorem Alg.out_forEach_step {S : Interface} {ans : AllowedAnswers S} {β σ : Type} [Enc σ] {line} {f : σ → β → σ}
    {v : List β} {s t : σ} :
    (forEach v s fun l t => Alg.step line (f t l)).Out ans t ↔ t = v.foldl f s :=
  out_forEach_foldl fun _ _ _ => out_step

theorem index_of_take {d : ℕ} {u v} {i j : Fin d} (split : (List.finRange d).take i = u ++ j :: v) :
    (j : ℕ) = u.length ∧ j < i := by
  have index := List.finRange_eq_append_cons
    ((List.take_append_drop i _).symm.trans (by rw [split, List.append_assoc]; rfl))
  have length : u.length + (v.length + 1) ≤ i := by simpa [split] using List.length_take_le i (List.finRange d)
  exact ⟨index.symm, Fin.lt_def.2 (by omega)⟩

namespace LLL

variable {d : ℕ} {K : Type} [Field K] {Γ : Matrix (Fin d) (Fin d) K} {x y : Data d K × ℕ}

/-! ## The initialization -/

section

/-- How many of the numbers `μ_kj` are known after `r` rounds and `m` steps of the next round. -/
@[expose] def known (r m : ℕ) (k : Fin d) : ℕ := if k.1 < r then k else if k.1 = r then m else 0

variable (Γ) in
/-- The state after `r` rounds and `m` steps of the next round. -/
@[expose] noncomputable def stage (r m : ℕ) : Initial d K :=
  (of fun k => Pi.single k 1 - ∑ j : Fin d with j.1 < known r m k, gsMu Γ k j • gsCoef Γ j,
    ⟨1, 1 + of fun k j => if j.1 < known r m k then gsMu Γ k j else 0, fun k => if k.1 < r then gsSq Γ k else 0⟩)

variable (Γ) in
/-- The round `i` as a function. -/
@[expose] def round (s : Initial d K) (i : Fin d) : Initial d K :=
  measure Γ i (((List.finRange d).take i).foldl (project Γ i) s)

private theorem stage_zero : stage Γ 0 0 = (1, ⟨1, 1, 0⟩) := by
  refine Prod.ext ?_ ?_
  · ext k l
    simp [stage, known, one_apply, Pi.single_apply, eq_comm]
  · simp [stage, known]
    exact ⟨rfl, rfl⟩

private theorem stage_last : (stage Γ d 0).2 = start Γ := by
  simp only [stage, start, known, Fin.is_lt, ite_true]
  congr 2
  ext k j
  simp only [of_apply]
  split_ifs with lt
  exacts [rfl, (gsMu_eq_zero Γ (not_lt.1 lt)).symm]

/-- A row whose numbers `μ_kj` are all known holds the Gram-Schmidt vector. -/
theorem stage_row {r m : ℕ} {k : Fin d} (all : known r m k = k) : (stage Γ r m).1 k = gsCoef Γ k := by
  change Pi.single k 1 - ∑ j : Fin d with j.1 < known r m k, gsMu Γ k j • gsCoef Γ j = _
  rw [gsCoef_eq Γ k, all, Finset.sum_filter]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  split_ifs with lt
  exacts [rfl, by rw [gsMu_eq_zero Γ (not_lt.1 lt), zero_smul]]

variable [LinearOrder K] [StarRing K] [TrivialStar K] (hΓ : Γ.PosDef)
include hΓ

theorem project_stage {i j : Fin d} (lt : j < i) : project Γ i (stage Γ i j) j = stage Γ i (j + 1) := by
  have earlier : (j : ℕ) < i := lt
  have row : (stage Γ i j).1 j = gsCoef Γ j := stage_row (ite_eq_left earlier)
  have length : (stage Γ i j).2.B j = gsSq Γ j := ite_eq_left earlier
  have others {k : Fin d} (ne : k ≠ i) : known i (j + 1) k = known i j k := by simp [known, Fin.val_inj, ne]
  have next : ({l | l ≤ j} : Finset (Fin d)) = insert j ({l | l < j} : Finset (Fin d)) := by
    ext l
    simp [le_iff_eq_or_lt]
  simp only [project, row, length, bilin_single_gsCoef hΓ.isSymm lt]
  refine Prod.ext (Matrix.ext fun k l => ?_) ?_
  · obtain rfl | ne := eq_or_ne k i
    · simp [stage, known, next, sub_sub, add_comm]
    · simp [stage, updateRow_ne ne, others ne]
  · simp only [stage]
    congr 1
    ext k l
    obtain rfl | ne := eq_or_ne k i
    · obtain rfl | ne' := eq_or_ne l j
      · simp [known, lt.ne']
      · simp [known, ne', le_iff_eq_or_lt, Fin.val_inj]
    · simp [updateRow_ne ne, others ne]

theorem measure_stage (i : Fin d) : measure Γ i (stage Γ i i) = stage Γ (i + 1) 0 := by
  have same (k : Fin d) : known (i + 1) 0 k = known i i k := by
    simp only [known]
    split_ifs <;> omega
  rw [measure, stage_row (by simp [known]), quad_gsCoef hΓ.isSymm]
  simp only [stage, same]
  congr 2
  ext k
  obtain rfl | ne := eq_or_ne k i
  · simp
  · simp [ne, le_iff_eq_or_lt, Fin.val_inj]

theorem foldl_project {i : Fin d} {u v} (split : (List.finRange d).take i = u ++ v) :
    u.foldl (project Γ i) (stage Γ i 0) = stage Γ i u.length := by
  induction u using List.reverseRecOn generalizing v with
  | nil => rfl
  | append_singleton u j ih =>
    rw [List.append_assoc] at split
    obtain ⟨index, lt⟩ := index_of_take split
    rw [List.foldl_concat, ih split, List.length_append, List.length_singleton, ← index, project_stage hΓ lt]

theorem round_stage (i : Fin d) : round Γ (stage Γ i 0) i = stage Γ (i + 1) 0 := by
  rw [round, foldl_project hΓ (List.append_nil _).symm, List.length_take, List.length_finRange,
    min_eq_left i.2.le, measure_stage hΓ]

theorem foldl_round {u v} (split : List.finRange d = u ++ v) :
    u.foldl (round Γ) (1, ⟨1, 1, 0⟩) = stage Γ u.length 0 := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact stage_zero.symm
  | append_singleton u i ih =>
    rw [List.append_assoc] at split
    rw [List.foldl_concat, ih split, List.length_append, List.length_singleton,
      List.finRange_eq_append_cons split,
      round_stage hΓ]

/-- The initialization computes the numbers of (1.2) and (1.3). -/
theorem foldl_round_eq_start : ((List.finRange d).foldl (round Γ) (1, ⟨1, 1, 0⟩)).2 = start Γ := by
  rw [foldl_round hΓ (List.append_nil _).symm, List.length_finRange, stage_last]

end

variable [Enc K] {S S' : Interface} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {b : Matrix (Fin d) (Fin d) ℤ}

theorem out_orthogonalize {i s t} : (orthogonalize Γ i s).Out ans t ↔ t = round Γ s i := by
  simp only [orthogonalize, bind_eq, out_bind, out_forEach_step, exists_eq_left, out_step, round]

theorem out_initial {s} : (initial Γ).Out ans s ↔ s = ((List.finRange d).foldl (round Γ) (1, ⟨1, 1, 0⟩)).2 := by
  simp only [initial, bind_eq, out_bind, out_forEach_foldl fun _ _ _ => out_orthogonalize, exists_eq_left, pure_eq,
    out_pure]

theorem out_pass_inr [LinearOrder K] [FloorRing K] {s} : (pass x).Out ans (.inr s) ↔ d ≤ x.2 ∧ s = x.1 := by
  by_cases h : x.2 < d <;> simp [pass, h, not_lt.1, not_le.2]

theorem out_pass_inl [LinearOrder K] [FloorRing K] : (pass x).Out ans (.inl y) ↔ Pass x y := by
  constructor
  · obtain ⟨s, k⟩ := x
    by_cases h : k < d
    swap
    · simp [pass, h]
    obtain _ | k := k
    · simpa [pass, h] using fun e => e ▸ .first h
    simp only [pass, cases, h, exists_eq_right', bind_eq, out_bind, out_step, exists_eq_left, dite_true, out_ite,
      out_forEach_step, pure_eq, out_pure, Sum.inl.injEq, Nat.succ_ne_zero, ite_false, decide_eq_true_eq]
    split_ifs with short <;> rintro rfl
    exacts [.one (k := ⟨_, h⟩) rfl short, .two (k := ⟨_, h⟩) rfl short]
  · rintro (h | @⟨s, p, ⟨k, h⟩, rfl, short⟩ | @⟨s, p, ⟨k, h⟩, rfl, short⟩) <;>
      simp [pass, cases, out_forEach_step, *]

/-- The output does not depend on the oracles, which are not called. -/
theorem out_text_congr [LinearOrder K] [FloorRing K] (h : (text Γ).Out ans b) : (text Γ).Out ans' b := by
  simpa only [text, run, bind_eq, out_bind, out_initial, out_loop, Reach, out_pass_inl, out_pass_inr, pure_eq,
    out_pure] using h

variable [LinearOrder K] [FloorRing K] [StarRing K] [TrivialStar K] (hΓ : Γ.PosDef)
include hΓ

omit [FloorRing K] in
theorem out_initial_start {s} : (initial Γ).Out ans s ↔ s = start Γ := by
  rw [out_initial, foldl_round_eq_start hΓ]

theorem out_run {s} : (run Γ).Out ans s ↔ ∃ x, Relation.ReflTransGen Pass (start Γ, 1) x ∧ d ≤ x.2 ∧ s = x.1 := by
  simp only [run, bind_eq, out_bind, out_initial_start hΓ, exists_eq_left, out_loop, Reach, out_pass_inl,
    out_pass_inr]

theorem out_text : (text Γ).Out ans b ↔ ∃ x, Relation.ReflTransGen Pass (start Γ, 1) x ∧ d ≤ x.2 ∧ b = x.1.b := by
  simp only [text, bind_eq, out_bind, out_run hΓ, pure_eq, out_pure]
  exact ⟨fun ⟨_, ⟨x, steps, le, last⟩, e⟩ => ⟨x, steps, le, last ▸ e⟩, fun ⟨x, steps, le, e⟩ =>
    ⟨_, ⟨x, steps, le, rfl⟩, e⟩⟩

/-- The output is one of the data of the run, and its basis is reduced. -/
theorem sure_run [IsStrictOrderedRing K] : (run Γ).Sure ans fun s => Occurs Γ s ∧ IsLLL (rowsGram Γ s.b) := by
  intro s o
  obtain ⟨x, steps, le, rfl⟩ := (out_run hΓ).1 o
  have reached := reached_start.run hΓ steps
  exact ⟨reached.occurs, reached.situation.isLLL (reached.occurs.valid hΓ) le⟩

theorem sure_text [IsStrictOrderedRing K] :
    (text Γ).Sure ans fun b => (∃ s, Occurs Γ s ∧ s.b = b) ∧ IsLLL (rowsGram Γ b) :=
  (sure_run hΓ).bind fun s h => .pure ⟨⟨s, h.1, rfl⟩, h.2⟩

/-- (1.23): the algorithm terminates if there is a positive lower bound for `D`. -/
theorem exists_out_text [IsStrictOrderedRing K] {m : K} (hm : 0 < m) (low : ∀ s, Valid Γ s → m ≤ pot (rowsGram Γ s.b)) :
    ∃ b, (text Γ).Out ans b := by
  obtain ⟨z, run, le⟩ := reached_start.ends hΓ hm low
  exact ⟨_, (out_text hΓ).2 ⟨z, run, le, rfl⟩⟩

/-- A reduced basis is not changed. -/
theorem sure_text_of_isLLL (h : IsLLL Γ) : (text Γ).Sure ans (· = 1) := by
  have valid := valid_start hΓ
  have gram : rowsGram Γ (start Γ).b = Γ := by simp [start, rowsGram_eq]
  have fixed {k l : Fin d} (lt : l < k) : (start Γ).reduce k l = start Γ :=
    ite_eq_right (not_lt.2 (valid.gsMu_eq lt ▸ gram.symm ▸ h.size k l))
  have swept {k : Fin d} (v) (hv : ∀ l ∈ v, l < k) : (start Γ).sweep k v = start Γ := by
    induction v with
    | nil => rfl
    | cons l v ih => rw [Data.sweep, List.foldl_cons, fixed (hv _ (.head _))]; exact ih fun _ m => hv _ (.tail _ m)
  have stays (x y) (e : x.1 = start Γ) (pass : Pass x y) : y.1 = start Γ := by
    cases pass with
    | first => exact e
    | @one s p k next short =>
      have lt : p < k := Fin.lt_def.2 (by omega)
      obtain rfl : s = _ := e
      rw [fixed lt, Data.Short, ← valid.gsMu_eq lt, ← valid.gsSq_eq, ← valid.gsSq_eq, gram] at short
      exact (short.not_ge (h.lovasz p k next)).elim
    | @two s p k next =>
      obtain rfl : s = _ := e
      rw [fixed (Fin.lt_def.2 (by omega))]
      exact swept _ fun l hl => by have := lt_of_mem_below hl; omega
  intro b o
  obtain ⟨x, run, -, rfl⟩ := (out_text hΓ).1 o
  have same : x.1 = start Γ := by
    clear o
    induction run with
    | refl => rfl
    | tail _ pass ih => exact stays _ _ ih pass
  rw [same, start]

end LLL

/-! ## Integral and rational Gram matrices -/

section
variable {d : ℕ} {S : Interface} {ans : AllowedAnswers S} {G : Matrix (Fin d) (Fin d) ℤ}
  (hG : (ratM G).PosDef)
include hG

theorem LLL.integral {C : ℚ} (hC : ∀ i, G i i ≤ C) (one : 1 ≤ C) : LLL.Integral (ratM G) C :=
  ⟨hG, ⟨G, rfl⟩, hC, one⟩

/-- The algorithm terminates, with the output `lllBasis G`. -/
theorem out_lllTextInt {b} : (lllTextInt G).Out ans b ↔ b = lllBasis G := by
  have value {b} (h : (lllTextInt G).Out ans b) : b = lllBasis G :=
    (Out.value_eq (t := lllTextInt G) (LLL.out_text_congr h)).symm
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (G i i : ℚ)
  obtain ⟨b', o⟩ := LLL.exists_out_text (ans := ans) hG one_pos fun _ =>
    (LLL.integral hG (fun i => (hC i).trans (le_max_left C 1)) (le_max_right ..)).one_le_pot
  exact ⟨value, fun e => e ▸ value o ▸ o⟩

private theorem sure_lllBasis {P} (h : (lllTextInt G : Alg noInterface _).Sure ⊤ P) : P (lllBasis G) :=
  h _ ((out_lllTextInt hG).2 rfl)

theorem exists_occurs_lllBasis : ∃ s, LLL.Occurs (ratM G) s ∧ s.b = lllBasis G :=
  (sure_lllBasis hG (LLL.sure_text hG)).1

/-- The output of the LLL algorithm is a basis, and it is reduced. -/
theorem lllBasis_spec :
    IsUnit (lllBasis G).det ∧ IsLLL (rowsGram (ratM G) (lllBasis G)) := by
  obtain ⟨⟨s, occurs, e⟩, reduced⟩ := sure_lllBasis hG (LLL.sure_text hG)
  exact ⟨e ▸ (occurs.valid hG).unit, reduced⟩

theorem lllBasis_eq_one (h : IsLLL (ratM G)) : lllBasis G = 1 :=
  sure_lllBasis hG (LLL.sure_text_of_isLLL hG h)

end

private theorem rowsGram_num {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin n) ℤ) :
    rowsGram (ratM Q.num) B = (Q.den : ℚ) • rowsGram Q B := by
  rw [ratM, Matrix.map_num, rowsGram_eq, rowsGram_eq, Matrix.mul_smul, Matrix.smul_mul]

section
variable {d : ℕ} {S : Interface} {ans : AllowedAnswers S} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
include hQ

theorem posDef_map_num : (ratM Q.num).PosDef := by
  rw [ratM, Q.map_num]
  exact hQ.smul (mod_cast Q.den_pos)

theorem out_lllText {b} : (lllText Q).Out ans b ↔ b = lllRat Q := by
  simp only [lllText, bind_eq, out_bind, out_step, exists_eq_left, out_lllTextInt (posDef_map_num hQ), lllRat]

theorem lllRat_spec : IsUnit (lllRat Q).det ∧ IsLLL (rowsGram Q (lllRat Q)) := by
  obtain ⟨unit, reduced⟩ := lllBasis_spec (posDef_map_num hQ)
  rw [rowsGram_num] at reduced
  exact ⟨unit, (isLLL_smul (mod_cast Q.den_pos)).1 reduced⟩

end

/-! ## What the algorithm keeps, on Gram matrices -/

open Finset

variable {n : ℕ}

/-- With exact arithmetic the algorithm terminates for every basis. -/
theorem LLL.text_real [Enc ℝ] {S : Interface} {ans : AllowedAnswers S} {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    (∃ U, (LLL.text Γ).Out ans U) ∧ (LLL.text Γ).Sure ans fun U => IsUnit U.det ∧ IsLLL (rowsGram Γ U) ∧
      ∀ C, (∀ i, gsSq Γ i ≤ C) → ∀ i, gsSq (rowsGram Γ U) i ≤ C := by
  obtain ⟨m, hm, low⟩ := exists_le_pot hΓ
  refine ⟨LLL.exists_out_text hΓ hm fun s h => low _ h.unit.ne_zero, (LLL.sure_text hΓ).mono ?_⟩
  rintro _ ⟨⟨s, occurs, rfl⟩, reduced⟩
  have valid := occurs.valid hΓ
  exact ⟨valid.unit, reduced, fun C hC i => valid.gsSq_eq i ▸ occurs.B_le hΓ hC i⟩

/-- A property that integral lower unitriangular changes of the basis and the exchanges keep passes to the output. -/
theorem lllBasis_induction {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hG : (ratM G).PosDef)
    {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ → Prop} (start : P (ratM G))
    (size : ∀ Δ N, Δ.PosDef → (∀ i j, i < j → N i j = 0) → (∀ i, N i i = 1) → P Δ → P (rowsGram Δ N))
    (swap : ∀ Δ i, Δ.PosDef → ViolatesLovasz Δ i → P Δ → P (Δ.submatrix (nbSwap i) (nbSwap i))) :
    P (rowsGram (ratM G) (lllBasis G)) := by
  obtain ⟨s, occurs, e⟩ := exists_occurs_lllBasis hG
  exact e ▸ occurs.induction hG start size swap

/-- The LLL algorithm increases no leading minor. -/
theorem det_lead_lllBasis_le {G : Matrix (Fin n) (Fin n) ℤ} (hG : (ratM G).PosDef) {k} (h : k ≤ n) :
    (lead (rowsGram (ratM G) (lllBasis G)) h).det ≤ (lead (ratM G) h).det := by
  obtain _ | n := n
  · obtain rfl := Nat.le_zero.1 h
    simp
  refine lllBasis_induction hG (P := fun Γ => (lead Γ h).det ≤ _) le_rfl (fun Γ N pos upper diag le => le.trans_eq' ?_)
    fun Γ i pos viol le => le.trans' ?_
  · have ne := gsSq_ne_zero pos
    have same := gsSq_rowsGram_unitri ne ⟨upper, diag⟩
    rw [det_lead ne, det_lead fun i => same i ▸ ne i]
    simp only [same]
  rcases ne_or_eq k (i + 1) with hk | rfl
  · exact (det_lead_nbSwap _ i h hk).le
  rw [det_lead_succ (gsSq_ne_zero (pos.submatrix (nbSwap _).injective)),
    det_lead_succ (gsSq_ne_zero pos), det_lead_nbSwap _ i _ (Nat.lt_succ_self _).ne]
  refine mul_le_mul_of_nonneg_left ?_ (det_lead_pos pos _).le
  have swapped := gsSq_nbSwap pos.isSymm (gsSq_ne_zero pos) i
  have := gsSq_pos pos i.castSucc
  unfold ViolatesLovasz at viol
  change gsSq _ i.castSucc ≤ gsSq _ i.castSucc
  linarith

/-- [LLL82, (1.9)] for the output of the algorithm: the first vector `x ≠ 0` has `‖x‖^(2d) ≤ 2^(d(d-1)/2) det Q`. -/
theorem lllRat_first {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (hQ : Q.PosDef) : lllRat Q 0 ≠ 0 ∧
    quadZ Q (lllRat Q 0) ^ (n + 1) ≤ 2 ^ ((n + 1) * n / 2) * Q.det := by
  obtain ⟨unit, reduced⟩ := lllRat_spec hQ
  refine ⟨fun zero => unit.ne_zero (det_eq_zero_of_row_eq_zero 0 (congrFun zero)), ?_⟩
  have first := reduced.first_pow_le (posDef_rowsGram hQ unit.ne_zero)
  rwa [rowsGram_apply_self, det_rowsGram unit] at first

variable {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q.PosDef)

include hQ

theorem det_lead_lllRat_le {k} (h : k ≤ n) : (lead (rowsGram Q (lllRat Q)) h).det ≤ (lead Q h).det := by
  have := det_lead_lllBasis_le (posDef_map_num hQ) h
  rw [rowsGram_num, ratM, Matrix.map_num] at this
  exact le_of_mul_le_mul_left ((det_smul (lead _ h) _).ge.trans (this.trans (det_smul (lead Q h) _).le)) (by positivity)

/-- The LLL algorithm does not raise the largest Gram-Schmidt norm. -/
theorem gsSq_lllRat_le {C : ℚ} (hC : ∀ i, gsSq Q i ≤ C) (i) : gsSq (rowsGram Q (lllRat Q)) i ≤ C := by
  have hd : (0 : ℚ) < Q.den := mod_cast Q.den_pos
  have hG := posDef_map_num hQ
  obtain ⟨s, occurs, e⟩ := exists_occurs_lllBasis hG
  have := occurs.B_le hG (C := Q.den * C)
    (fun i => by rw [ratM, Matrix.map_num, gsSq_smul hd.ne']; gcongr; exact hC i) i
  rwa [← (occurs.valid hG).gsSq_eq, e, rowsGram_num, gsSq_smul hd.ne',
    mul_le_mul_iff_right₀ hd] at this

end QL
