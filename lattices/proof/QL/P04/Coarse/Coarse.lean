/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.Coarse.RungProof
import QL.Text.Alg.Law.Chance
import QL.Text.Alg.Semantics.Walk
import QL.Text.Alg.Loops.Lifts
import QL.P04.Prelim.Lattice
import QL.P04.Explore.CoarseDefinite
import QL.P04.State.Flat
import QL.Num.Logs.Basic
public import QL.P04.Coarse.Rung
public import QLStatement.P04.Side.Claims
import QL.Lattice.Filtration.Polygon
import QL.Analysis.Operator.DetTrace

/-! # Paper 4, Section 7.4: the second reduction

Theorem 7.15 for all procedures that give estimates, choices and the matrices of Lemma 7.4; then in the model with real
numbers, with Theorem 6.3, in the trusted form; and Remark 7.17. -/

public section

namespace QL.P04

open MeasureTheory Matrix Real Euclid
open scoped MatrixOrder ENNReal NNReal Matrix.Norms.L2Operator

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] {P : Par} {ch : Choices 𝕜 P.n} {c ς : ℝ} {O : Oracle P.Query}
  {L B : Matrix (Fin P.n) (Fin P.n) 𝕜} {d : 𝕜} {est : AllowedAnswers (estSig 𝕜 P.n)}

/-! ## Step 3 of Algorithm 7.11 -/

/-- A matrix that is returned has been drawn, and it satisfies (7.4). -/
theorem candidate_drawn {S : Interface} {ans : AllowedAnswers S} (x : Cand 𝕜 P.n) (draw) :
    (candidate P x draw).Sure ans fun o => ∀ v ∈ o, GoodV P.h (re x.Q) (re x.S) (re v) ∧ draw.Out ans v := by
  rintro _ o v rfl
  obtain ⟨w, drawn, tested⟩ := Alg.out_tries o
  obtain ⟨good, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (Alg.out_step_bind.1 tested).symm
  exact ⟨by simpa using good, drawn⟩

private theorem candidate_sure {ans} (x : Cand 𝕜 P.n) :
    (candidate P x (.ask (S := drawSig 𝕜 P.n) x)).Sure ans (P.candOk x) :=
  (candidate_drawn x _).mono fun _ h v hv => (h v hv).1

/-- Step 3 returns YES with probability at most `(29/30)^(60 log₂(1/ε)) ≤ ε²`. -/
theorem candidate_prob (x : Cand 𝕜 P.n) :
    (candidate P x (.ask (S := drawSig 𝕜 P.n) x)).prob P.drawTask.laws (¬P.candSome x ·) ≤ .ofReal (P.eps ^ 2) := by
  by_cases hx : P.Drawable x
  swap
  · exact (Alg.prob_eq_zero fun o h bad => bad ⟨candidate_sure x o h, fun drawable => (hx drawable).elim⟩).trans_le
      zero_le
  have one_draw : (Alg.ask (S := drawSig 𝕜 P.n) x).prob P.drawTask.laws (¬P.drawTask.Good x ·) ≤ .ofReal (29 / 30) :=
    (Task.prob_ask hx).trans_eq (by simp [Par.drawTask])
  calc _ ≤ (candidate P x (.ask (S := drawSig 𝕜 P.n) x)).prob P.drawTask.laws (· = none) :=
        Alg.prob_mono fun o h bad => by_contra fun some => bad ⟨candidate_sure x o h, fun _ => some⟩
    _ ≤ .ofReal (29 / 30) ^ (60 * P.lg) := by
        refine Alg.prob_tries (le_trans (Alg.prob_mono (t := .ask (S := drawSig 𝕜 P.n) x) ?_) one_draw)
        exact fun v _ rejected good => by simp [show GoodV P.h (re x.Q) (re x.S) (re v) from good] at rejected
    _ ≤ .ofReal (P.eps ^ 2) := by
        rw [← ENNReal.ofReal_pow (by norm_num), Par.eps_real, one_div, ← inv_pow, ← pow_mul, mul_comm P.lg, pow_mul,
          pow_mul]
        gcongr
        norm_num

private theorem drawing_sure {a : AllowedAnswers (stepSig 𝕜 P.n)} {b : AllowedAnswers (drawSig 𝕜 P.n)} :
    ∀ q, (drawing P q).Sure (a.add b) (a.add P.candOk q)
  | .inl _ => fun _ => id
  | .inr x => .inr (candidate_sure x)

private theorem drawing_asks {ans} {ok : (stepSig 𝕜 P.n ⊞ drawSig 𝕜 P.n).Query → Prop} :
    ∀ q, ok q → (drawing P q).Asks ans ok
  | .inl _, h => .inl (.ask h)
  | .inr x, h => .inr (.tries (.bind (.ask (S := drawSig 𝕜 P.n) (q := x) h) fun _ _ => .step_bind .pure))

variable (O ch) in
/-- The procedures that satisfy (5.1), with estimates in `[0, 1]`, and the first assertion of Lemma 7.4, with choices
in `ch`. -/
private noncomputable abbrev procedures : Laws (stepSig 𝕜 P.n ⊞ drawSig 𝕜 P.n) :=
  ((P.estTask O).laws.add (.on ch)).add P.drawTask.laws

private theorem drawing_prob {a : AllowedAnswers (candSig 𝕜 P.n)} {δ : ℝ≥0∞}
    (ha : ∀ x, (candidate P x (.ask (S := drawSig 𝕜 P.n) x)).prob P.drawTask.laws (¬a x ·) ≤ δ) :
    ∀ q : (rungSig 𝕜 P.n).Query, (drawing P q).prob (procedures ch O) (¬((P.accurate O).add ch).add a q ·) ≤
      Sum.elim (fun _ => .ofReal (P.eps ^ 2)) (fun _ => δ) q
  | .inl x => Alg.prob_inl.trans_le (prob_inaccurate x)
  | .inr x => Alg.prob_inr.trans_le (ha x)

/-! ## Counts -/

/-- The bound `25 h² k W (2 M¹¹ W^(k-1) + M⁸ W^k)` in the proof of Theorem 7.15. -/
private noncomputable def Par.total (P : Par) : ℕ :=
  25 * P.h ^ 2 * P.k * P.W * (2 * P.M ^ 11 * P.W ^ (P.k - 1) + P.M ^ 8 * P.W ^ P.k)

/-- `24 h² + 1` iterations and the end of the loop, at most `k` runs of Algorithm 7.11 in each iteration. -/
private theorem Par.count_coarse :
    (24 * P.h ^ 2 + 1 + 1) * (P.k * (P.W * P.stage + 1) + 2) ≤ P.total := by
  have large : 2 ^ 10 ≤ P.stage := by logs [stage, P.pow_le_M]
  have runs : 400 * (P.k * (P.W * P.stage + 1) + 2) ≤ 402 * (P.k * (P.W * P.stage)) := by
    nlinarith [P.one_le_k, Nat.mul_le_mul (@W_pos P) large]
  have iterations : 402 * (24 * P.h ^ 2 + 1 + 1) ≤ 400 * (25 * P.h ^ 2) := by nlinarith [P.eight_le_h]
  rw [total, ← stage]
  nlinarith [Nat.mul_le_mul runs iterations]

/-- The calls and the rounds of loops together are at most `1/ε`, because `h, k ≤ M`. -/
private theorem Setting.count_le (hS : Setting P c ς ch) : P.total + P.total ≤ 2 ^ P.lg := by
  have h_le : P.h ≤ P.M := P.h_le_M
  have k_le : P.k ≤ P.M := by logs [P.nk_le_M]
  calc P.total + P.total
      ≤ 2 * (25 * P.M ^ 2 * P.M * P.W * (2 * P.M ^ 11 * P.W ^ (P.k - 1) + P.M ^ 8 * P.W ^ P.k)) := by
        grw [← two_mul, Par.total, h_le, show 25 * P.M ^ 2 * P.k ≤ 25 * P.M ^ 2 * P.M by gcongr]
    _ ≤ P.M ^ 20 * P.W ^ (2 * P.k) := by logs [P.pow_le_M, P.one_le_k]
    _ = _ := by
      rw [hS.coarse, Par.M, Par.W]
      ring

/-- P04, proof of Theorem 7.15 and Appendix A.3, the case (Dual): `(1 + ς)^(2i) (1 + 12/t²)^i < 4` for `i ≤ 24 h²`. -/
private theorem growth (hS : Setting P c ς ch) {i : ℕ} (hi : i ≤ 24 * P.h ^ 2) :
    ((1 + ς) ^ 2 * (1 + 12 / tt P.h ^ 2)) ^ i < (4 : ℝ) := by
  have eight := P.eight_le_h
  have h_le := P.h_le_M
  have rounding : i * ς ≤ 0.1 := by
    grw [hS.ς_le, hS.coarse.eps_eq]
    logs [P.pow_le_M]
  have stretching : i * (12 / (tt P.h : ℝ) ^ 2) ≤ 24 * 12 / 256 := by logs [tt]
  calc _ ≤ (exp ς ^ 2 * exp (12 / tt P.h ^ 2)) ^ i := by
        gcongr <;> exact (add_comm _ _).trans_le (add_one_le_exp _)
    _ = exp (i * ς) ^ 2 * exp (i * (12 / tt P.h ^ 2)) := by rw [mul_pow, pow_right_comm, exp_nat_mul, exp_nat_mul]
    _ ≤ exp 0.1 ^ 2 * exp (24 * 12 / 256) := by gcongr
    _ < 4 := by logs

/-! ## The number of restarts on a NO instance -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {l : List (Matrix ι ι ℝ × Submodule ℝ (ι → ℝ))}

/-- The restarts `[(P_r, 𝒜_r), …, (P_1, 𝒜_1)]` on a NO instance. -/
private inductive Chain (h : ℕ) : List (Matrix ι ι ℝ × Submodule ℝ (ι → ℝ)) → Prop
  | nil : Chain h []
  | cons {x l} (earlier : Chain h l) (expands : 1 ≤ x.1 ∧ Expands x.1 x.2) (one_le : 1 ≤ Module.finrank ℝ x.2)
      (small : (Module.finrank ℝ x.2 : ℝ) ≤ nsmall h (l.map (·.1)).prod / (45 * h)) : Chain h (x :: l)

private theorem Chain.expands (hl : Chain h l) : ∀ x ∈ l, 1 ≤ x.1 ∧ Expands x.1 x.2 := by
  induction hl with
  | nil => simp
  | cons _ expands _ _ ih => exact List.forall_mem_cons.2 ⟨expands, ih⟩

private theorem Chain.drop (hl : Chain h l) (i : ℕ) : Chain h (l.drop i) ∧
    nsmall h (l.map (·.1)).prod ≤ nsmall h ((l.drop i).map (·.1)).prod ∧
    ∀ x ∈ l.take i, (Module.finrank ℝ x.2 : ℝ) ≤ nsmall h ((l.drop i).map (·.1)).prod / (45 * h) := by
  induction i generalizing l with
  | zero => simp [hl]
  | succ i ih =>
    obtain _ | ⟨earlier, -, -, small⟩ := id hl
    · simp [hl]
    obtain ⟨chain, le, dims⟩ := ih earlier
    exact ⟨chain, (lem_stretch _ hl.expands).2.1.trans le,
      List.forall_mem_cons.2 ⟨small.trans (by gcongr; exact le), dims⟩⟩

/-- `21 h` consecutive restarts multiply `n_small` by at most `1/2`; so `2^j n_small ≤ n` after `21 h j` restarts. -/
private theorem Chain.halve (pos : 0 < h) (j : ℕ) (hl : Chain h l) (long : 21 * h * j ≤ l.length) :
    2 ^ j * nsmall h (l.map (·.1)).prod ≤ Fintype.card ι := by
  induction j generalizing l with
  | zero => exact (one_mul _).trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ))
  | succ j ih =>
    obtain ⟨chain, -, dims⟩ := hl.drop (21 * h)
    set before := nsmall h ((l.drop (21 * h)).map (·.1)).prod
    have ratio : (21 * h / (45 * h) : ℝ) < 1 / 2 := by logs
    have half : 2 * (nsmall h (l.map (·.1)).prod : ℝ) ≤ before :=
      calc _ ≤ 2 * (21 * h * (before / (45 * h)) : ℝ) := by
            gcongr
            exact (lem_stretch l hl.expands).2.2 _ (by nlinarith) dims
        _ = 2 * (21 * h / (45 * h)) * before := by ring
        _ ≤ 2 * (1 / 2) * before := by grw [ratio]
        _ = before := by ring
    calc _ = 2 ^ j * (2 * nsmall h (l.map (·.1)).prod) := by ring
      _ ≤ 2 ^ j * before := by
          gcongr
          exact_mod_cast half
      _ ≤ _ := ih chain (by rw [List.length_drop, mul_add] at *; omega)

/-- After `21 h (h + 1) ≤ 24 h²` restarts, `n_small = 0`, and no restart is possible. -/
private theorem Chain.length_le (eight : 8 ≤ h) (hn : Fintype.card ι ≤ 2 ^ h) (hl : Chain h l) :
    l.length ≤ 24 * h ^ 2 := by
  obtain _ | @⟨x, l, earlier, -, one_le, small⟩ := hl
  · simp
  refine not_lt.1 fun long => ?_
  have restarts : 21 * h * (h + 1) ≤ 24 * h ^ 2 := by nlinarith
  have start : Fintype.card ι < 2 ^ (h + 1) := hn.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  have halved := earlier.halve (by omega) (h + 1) (restarts.trans (Nat.le_of_lt_succ long))
  have none_small : nsmall h (l.map (·.1)).prod = 0 := by nlinarith [halved.trans_lt start]
  rw [none_small, Nat.cast_zero, zero_div, Nat.cast_nonpos] at small
  omega

end

/-! ## The two loops of Algorithm 7.14 -/

theorem isUnit_restart (hB : IsUnit (re B).det) {P' : Matrix (Fin P.n) (Fin P.n) 𝕜} (h : 1 ≤ re P') :
    IsUnit (re (B * P'ᵀ)).det := by
  rw [re_mul_transpose, det_mul, det_transpose]
  exact hB.mul (PosDef.one.of_le h).isUnit_det

variable [Enc 𝕜]

section
variable {s : State 𝕜 P.n} {ans : AllowedAnswers (rungSig 𝕜 P.n)} {R : Bool ⊕ Matrix (Fin P.n) (Fin P.n) 𝕜 → Prop}

private theorem levelBody_sure {I : State 𝕜 P.n → Prop}
    (h : (rung B s).Sure ans (Sum.elim (fun b => R (.inl b)) (Sum.elim (fun P' => R (.inr (B * P'ᵀ))) I))) :
    (levelBody B s).Sure ans (Sum.elim I R) := .step_bind <| h.bind fun
  | .inl _, h | .inr (.inl _), h | .inr (.inr _), h => .pure h

/-- An iteration, with the invariant `I B'` of step 2 for the reduced basis `B'`. -/
private theorem iteration_sure {a : AllowedAnswers (candSig 𝕜 P.n)}
    (I : Matrix (Fin P.n) (Fin P.n) 𝕜 → State 𝕜 P.n → Prop)
    (short : ∀ B', (reduced [7, 14, 1, 1] B).Out ch B' → ¬P.Long (re B') → R (.inl true))
    (top : ∀ B', (reduced [7, 14, 1, 1] B).Out ch B' → ((State.top P).chooseAt [7, 14, 1, 2]).Sure ch (I B'))
    (level : ∀ B', (reduced [7, 14, 1, 1] B).Out ch B' → P.Long (re B') → ∀ s, I B' s →
      (rung B' s).Sure ((est.add ch).add a)
        (Sum.elim (fun b => R (.inl b)) (Sum.elim (fun P' => R (.inr (B' * P'ᵀ))) (I B')))) :
    (iteration B).Sure ((est.add ch).add a) R := by
  refine .bind (.inl (.inr fun _ => id)) fun B' o => .whether (fun h => .pure (short B' o h)) fun long => ?_
  exact (top B' o).inr.inl.bind fun _ start => .loop (I B') start fun s hs =>
    levelBody_sure (level B' o (not_not.1 long) s hs)

private theorem coarseBody_sure {I : Matrix (Fin P.n) (Fin P.n) 𝕜 × ℕ → Prop} {R : Bool → Prop} {m : ℕ}
    (last : m = 0 → R true) (h : m ≠ 0 → (iteration B).Sure ans (Sum.elim R fun B' => I (B', m - 1))) :
    (coarseBody (B, m)).Sure ans (Sum.elim I R) :=
  .step_bind <| .ite (fun e => .pure (last e)) fun e => (h e).bind fun | .inl _, h | .inr _, h => .pure h

end

variable [CharZero 𝕜]

/-- An iteration contains at most `k` runs of Algorithm 7.11, as the index decreases at each descent. -/
private theorem iteration_meets (hS : Setting P c ς ch) (hB : IsUnit (re B).det) :
    (iteration B).Meets ((est.add ch).add P.candOk) (Sum.elim P.Askable P.Drawable)
      (P.k * (P.W * P.stage + 1) + 2) (P.k * (P.W * P.stage + 1))
      (Sum.elim ⊤ fun B' => IsUnit (re B').det) := by
  refine ((reduced_spec hS.ch.toFine hB).inr.inl.bind fun B' ⟨unit, _⟩ =>
    .whether (fun _ => .pure trivial) fun long => ?_).le ((add_assoc 1 1 _).symm.trans (add_comm ..)).le (zero_add _).le
  refine ((State.choose_meets (State.ready_top hS.ch.toFine unit)).inr.inl.bind fun s₀ ⟨ready, top⟩ => ?_).le
    le_rfl (zero_add _).le
  have levels : s₀.l - 1 + 1 ≤ P.k := (Nat.sub_add_cancel (top ▸ P.one_le_k)).trans_le top.le
  refine (Alg.Meets.loop_measure (·.real.Ready (re B')) (·.l - 1) ready fun s hs => .step_bind ?_).le
    (Nat.mul_le_mul levels (Nat.le_succ _)) (Nat.mul_le_mul_right _ levels)
  refine (rung_meets hS ⟨unit, not_not.1 long⟩ hs).bind (c' := 0) (e' := 0) ?_
  rintro (_ | _ | t) h
  · exact .pure trivial
  · exact .pure (isUnit_restart unit h)
  · obtain ⟨ready', lower⟩ := h
    exact .pure ⟨ready', Nat.sub_lt_sub_right ready'.one_le lower.le⟩

private theorem rung_sure (hS : Setting P c ς ch) (hB : Based P (re B)) {s : State 𝕜 P.n} (h : s.real.Ready (re B))
    {a : AllowedAnswers (candSig 𝕜 P.n)} (ha : ∀ x o, a x o → P.candOk x o) :
    (rung B s).Sure ((est.add ch).add a) (Returned B s.l) :=
  ((rung_meets hS hB h).anti (add_le_candOk ha)).sure

section
variable (hS : Setting P c ς ch) (hL : IsUnit (re L).det) (hd : 0 < algebraMap 𝕜 ℝ d)
include hS hL hd

/-- For all estimates: Algorithm 7.14 ends, and its queries have bases as in Definition 5.1. -/
private theorem coarseText_meets :
    (coarseText L d).Meets ((est.add ch).add P.candOk) (Sum.elim P.Askable P.Drawable) P.total P.total ⊤ := by
  refine (Alg.Meets.loop_measure (fun p => IsUnit (re p.1).det) (·.2) (scaled_spec hL hd).1 fun p unit =>
    ?_).le
    P.count_coarse ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans P.count_coarse)
  refine .step_bind ?_
  split_ifs with last
  · exact .pure trivial
  refine (iteration_meets hS unit).bind (c' := 0) (e' := 0) ?_
  rintro (_ | _) h
  exacts [.pure trivial, .pure ⟨h, Nat.sub_one_lt last⟩]

/-- For all estimates, the estimates, the choices, the runs of step 3 and the rounds of all loops together are at most
`1/ε`; every step is carried out at most once in a round of its loop. -/
private theorem coarseText_events : (coarseText L d).events (.on ((est.add ch).add P.candOk)) ≤ 2 ^ P.lg :=
  (coarseText_meets hS hL hd).events.trans (mod_cast hS.count_le)

theorem coarseText_asks {a} (ha : ∀ x o, a x o → P.candOk x o) :
    (coarseText L d).Asks ((est.add ch).add a) (Sum.elim P.Askable P.Drawable) :=
  ((coarseText_meets hS hL hd).anti (add_le_candOk ha)).asks

private theorem coarse_asks {b} : (coarse L d).Asks ((est.add ch).add b) (Sum.elim P.Askable P.Drawable) :=
  .subst drawing_sure (coarseText_meets hS hL hd).asks drawing_asks

private theorem coarse_events {b} :
    (coarse L d).events (.on ((est.add ch).add b)) ≤ 2 ^ P.lg * (120 * P.lg + 3) := by
  refine (Alg.events_subst_le (r := 120 * P.lg + 2) (fun q _ => drawing_sure q) ?_).trans ?_
  · rintro (x | x) -
    · exact (Alg.events_ask _ _).trans (le_add_self.trans' one_le_two)
    · refine (Alg.wp_inr _).trans_le ((Alg.wp_tries (L := .on b) (p := 1) (T := 1) (Alg.events_ask _ _)).trans ?_)
      norm_cast
      omega
  · grw [coarseText_events hS hL hd]
    exact le_of_eq (by ring)

/-! ## Part (a) -/

/-- The induction in the proof of Theorem 7.15 (a), for a property `J Λ r` (some size of `Λ` has a square of at most
`r`). -/
private theorem yes_of_growth (J : Submodule ℤ (EuclideanSpace ℝ (Fin P.n)) → ℝ → Prop)
    (start : J (rowLat (re (d⁻¹ • L))) 1)
    (restart : ∀ (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (s : State 𝕜 P.n) r, Based P (re B) → s.real.Ready (re B) → r ≤ 4 →
      J (rowLat (re B)) r → (rung B s).Sure (((P.accurate O).add ch).add P.candOk) fun o => o ≠ .inl false ∧ ∀ P',
        o = .inr (.inl P') → 1 ≤ re P' → J (rowLat (re B * (re P')ᵀ)) ((1 + ς) ^ 2 * (1 + 12 / tt P.h ^ 2) * r)) :
    (coarseText L d).Sure (((P.accurate O).add ch).add P.candOk) (· = true) := by
  refine .loop (fun p => IsUnit (re p.1).det ∧ ∃ i, i + p.2 = 24 * P.h ^ 2 + 1 ∧
    J (rowLat (re p.1)) (((1 + ς) ^ 2 * (1 + 12 / tt P.h ^ 2)) ^ i)) ⟨(scaled_spec hL hd).1, 0, zero_add _, start⟩ ?_
  rintro ⟨B, m⟩ ⟨hB, i, (count : i + m = _), size⟩
  refine coarseBody_sure (fun _ => rfl) fun left => iteration_sure (fun B' s => s.real.Ready (re B'))
    (fun _ _ _ => rfl) (fun B' o => (State.ready_top hS.ch.toFine ((reduced_spec hS.ch.toFine hB).sure B' o).1).mono
      fun _ => And.left) fun B' o long s hs => ?_
  obtain ⟨unit, same, -⟩ := (reduced_spec hS.ch.toFine hB).sure B' o
  refine ((rung_sure hS ⟨unit, long⟩ hs fun _ _ => id).and
    (restart B' s _ ⟨unit, long⟩ hs (growth hS (i := i) (by omega)).le (same ▸ size))).mono ?_
  rintro ((_ | _) | P' | t) ⟨returned, notNo, grown⟩
  · exact (notNo rfl).elim
  · rfl
  · refine ⟨isUnit_restart unit returned, i + 1, show i + 1 + (m - 1) = _ by omega, ?_⟩
    rw [re_mul_transpose, pow_succ']
    exact grown P' rfl returned
  · exact returned.1

/-- Part (a): the images `u_i` of a shortest vector. -/
private theorem coarse_yes (h : successiveMinimum (rowLat (re L)) 1 ≤ algebraMap 𝕜 ℝ d) :
    (coarseText L d).Sure (((P.accurate O).add ch).add P.candOk) (· = true) := by
  have least {B : Matrix (Fin P.n) (Fin P.n) ℝ} (hB : IsUnit B.det) :=
    isLeast_lam_one (isLat_rowLat (posDef_mul_transpose hB)).1 (rowLat_ne_bot (posDef_mul_transpose hB))
  refine yes_of_growth hS hL hd (fun Λ r => ∃ u ∈ Λ, u ≠ 0 ∧ ‖u‖ ^ 2 ≤ r) ?_ ?_
  · obtain ⟨u, ⟨hu, ne⟩, shortest⟩ := (least hL).1
    rw [re_inv_smul, rowLat_smul]
    refine ⟨(algebraMap 𝕜 ℝ d)⁻¹ • u, ⟨u, hu, rfl⟩, smul_ne_zero (inv_pos.2 hd).ne' ne, pow_le_one₀ (norm_nonneg _) ?_⟩
    rwa [norm_smul, norm_inv, norm_of_nonneg hd.le, inv_mul_le_one₀ hd, shortest]
  rintro B s r hB hs hr ⟨u, hu, ne, size⟩
  have short : ‖u‖ ≤ 2 := by nlinarith [norm_nonneg u]
  refine (rg_yes hS hB hs (((least hB.unit).2 ⟨u, ⟨hu, ne⟩, rfl⟩).trans short)).mono fun o ⟨notNo, stretched⟩ =>
    ⟨notNo, fun P' restarts one_le => ?_⟩
  rw [rowLat_mul_transpose]
  refine ⟨_, ⟨u, hu, rfl⟩, (map_ne_zero_iff _ (lin_injective (PosDef.one.of_le one_le).isUnit_det)).2 ne, ?_⟩
  calc _ = norm₂ (re P' *ᵥ u.ofLp) ^ 2 := rfl
    _ ≤ (1 + ς) ^ 2 * (1 + 12 / tt P.h ^ 2) * ‖u‖ ^ 2 := stretched P' restarts u hu (norm_pos_iff.2 ne) short
    _ ≤ _ := by gcongr

/-! ## Part (b) -/

/-- Part (b): each iteration ends with NO or with a restart, and there are at most `24 h²` restarts. -/
private theorem coarse_no (h : P.γ * algebraMap 𝕜 ℝ d < minNormalizedDet (rowLat (re L))) (hO : P.Good O) :
    (coarseText L d).Sure (((P.accurate O).add ch).add P.candSome) (· = false) := by
  obtain ⟨unit₀, dmin₀⟩ := scaled_spec hL hd
  refine .loop (fun p => IsUnit (re p.1).det ∧ ∃ l B₀, Chain P.h l ∧ l.length + p.2 = 24 * P.h ^ 2 + 1 ∧
    re p.1 = B₀ * (l.map (·.1)).prodᵀ ∧ P.γ < minNormalizedDet (rowLat B₀))
    ⟨unit₀, [], re (d⁻¹ • L), .nil, zero_add _, by simp, by rwa [dmin₀, lt_div_iff₀ hd]⟩ ?_
  rintro ⟨B, m⟩ ⟨hB, l, B₀, chain, (count : _ + m = _), (image : re B = _), no⟩
  have expands := (lem_stretch (h := P.h) l chain.expands).1
  refine coarseBody_sure (fun last => ?_) fun left => iteration_sure
    (fun B' s => s.real.Ready (re B') ∧ P.θc s.l ≤ s.real.adv O) (fun B' o short => (short ?_).elim)
    (fun B' o' s o => ?_) fun B' o long s ⟨ready, adv⟩ => ?_
  · have := chain.length_le P.eight_le_h (by simpa using P.n_le_pow_h)
    omega
  · exact ((reduced_spec hS.ch.toFine hB).sure B' o).2.2
      (no.trans_le (image ▸ dmin_le_stretch (image ▸ hB) expands))
  · have first : P.θc P.k = 1 / 2 := by simp [Par.θc]
    obtain ⟨ready, top⟩ := State.ready_top hS.ch.toFine ((reduced_spec hS.ch.toFine hB).sure B' o').1 s o
    refine ⟨ready, ?_⟩
    rw [top, first]
    exact (State.half_le_adv_top hS.ok hO (first ▸ (hS.coarse.threshold P.one_le_k).1) s o)
  have unit := ((reduced_spec hS.ch.toFine hB).sure B' o).1
  obtain ⟨T, chosen, _, -, rfl⟩ := o
  have hT := (hS.ch.red (B * Bᵀ) (re_mul_transpose B B ▸ posDef_mul_transpose hB) T chosen).1
  have image' : re (T.map (↑) * B) = T.map (↑) * B₀ * (l.map (·.1)).prodᵀ := by
    rw [re_intCast_mul, image, Matrix.mul_assoc]
  have no' : P.γ < minNormalizedDet (rowLat (T.map (↑) * B₀)) := by rwa [rowLat_unimodular hT]
  refine ((rung_sure hS ⟨unit, long⟩ ready fun _ _ => And.left).and
    (rg_no hS ⟨unit, long⟩ ready image' expands no' adv)).mono ?_
  rintro (b | P' | t) ⟨returned, fair⟩
  · exact fair
  · obtain ⟨f, Q, Z, dims, psd, dual, step, one_le, small⟩ := fair
    obtain ⟨ge, stretches, -⟩ := step.restart dims psd dual (by linarith [hS.le_c])
    refine ⟨isUnit_restart unit returned, (re P', _) :: l, _, chain.cons ⟨ge, stretches⟩ one_le small,
      show l.length + 1 + (m - 1) = _ by omega, ?_, no'⟩
    rw [re_mul_transpose, image', List.map_cons, List.prod_cons, transpose_mul, Matrix.mul_assoc]
  · exact ⟨returned.1, by rwa [Nat.eq_sub_of_add_eq returned.2]⟩

/-! ## The probabilities -/

/-- At most `1/ε` calls, each of which goes wrong with probability at most `ε²`. -/
private theorem errors_le {δ δ' : ℝ≥0∞} (hδ : δ ≤ .ofReal (P.eps ^ 2)) (hδ' : δ' ≤ .ofReal (P.eps ^ 2)) :
    (coarseText L d).wp ((Laws.on ((est.add ch).add P.candOk)).fn (Sum.elim (fun _ => δ) fun _ => δ')) 0 0 ≤ 0.1 :=
  ((coarseText_meets (est := est) hS hL hd).wp_le (fun | .inl _, _ => hδ | .inr _, _ => hδ') 0).trans
    (by simpa using hS.ok.total_le (le_self_add.trans hS.count_le))

/-- Part (a): all estimates are accurate with probability at least `0.9`, and then the output is YES. -/
private theorem prob_yes (h : (coarseText L d).Sure (((P.accurate O).add ch).add P.candOk) (· = true)) :
    (coarse L d).prob (procedures ch O) (· ≠ true) ≤ 0.1 :=
  have tested x := (Alg.prob_eq_zero fun o h bad => bad (candidate_sure x o h)).le
  (Alg.prob_subst_le_on (S := rungSig 𝕜 P.n) (fun _ _ => id) (drawing_prob tested) h).trans
    (errors_le hS hL hd le_rfl zero_le)

/-- Part (b): all estimates are accurate with probability at least `0.9`, with probability at least `0.9` no run of
step 3 returns YES, and then the output is NO. -/
private theorem prob_no (h : (coarseText L d).Sure (((P.accurate O).add ch).add P.candSome) (· = false)) :
    (coarse L d).prob (procedures ch O) (· ≠ false) ≤ 0.2 := by
  let E (δ δ' : ℝ≥0∞) : Fn (rungSig 𝕜 P.n) :=
    (Laws.on (((P.accurate O).add ch).add P.candOk)).fn (Sum.elim (fun _ => δ) fun _ => δ')
  let ε : ℝ≥0∞ := .ofReal (P.eps ^ 2)
  have split q f g : E ε ε q (f + g) ≤ E ε 0 q f + E 0 ε q g := by
    refine le_of_eq_of_le ?_ Laws.fn_add
    cases q <;> simp [E, Laws.fn]
  calc _ ≤ (coarseText L d).wp (E ε ε) 0 0 :=
        Alg.prob_subst_le_on (S := rungSig 𝕜 P.n) (add_le_candOk fun _ _ => And.left) (drawing_prob candidate_prob) h
    _ ≤ (coarseText L d).wp (E ε 0) 0 0 + (coarseText L d).wp (E 0 ε) 0 0 := by
        simpa only [add_zero] using Alg.wp_add (f := 0) (g := 0) (Laws.good _ _) (add_zero 0).ge split
    _ ≤ 0.1 + 0.1 := add_le_add (errors_le hS hL hd le_rfl zero_le) (errors_le hS hL hd zero_le le_rfl)
    _ ≤ 0.2 := ENNReal.coe_le_coe.2 (show (0.1 + 0.1 : ℝ≥0) ≤ 0.2 by norm_num)

/-- P04 Theorem 7.15, with (a) and (b), for all procedures that satisfy (5.1), with estimates in `[0, 1]`, and the first
assertion of Lemma 7.4. The algorithm terminates for all estimates and draws, with choices in `ch`; `prob` bounds the
probability of the wrong output. Not vacuous: `exists_par_no`, `exists_choices`. -/
theorem thm_coarse :
    (∀ est, (coarseText L d).events (.on ((AllowedAnswers.add est ch).add P.candOk)) ≤ 2 ^ P.lg) ∧
    (∀ est b, (coarse L d).events (.on ((AllowedAnswers.add est ch).add b)) ≤ 2 ^ P.lg * (120 * P.lg + 3)) ∧
    ∀ O : Oracle P.Query, (successiveMinimum (rowLat (re L)) 1 ≤ algebraMap 𝕜 ℝ d →
      (coarse L d).prob (((P.estTask O).laws.add (.on ch)).add P.drawTask.laws) (· ≠ true) ≤ 0.1) ∧
    (P.γ * algebraMap 𝕜 ℝ d < minNormalizedDet (rowLat (re L)) → P.Good O →
      (coarse L d).prob (((P.estTask O).laws.add (.on ch)).add P.drawTask.laws) (· ≠ false) ≤ 0.2) :=
  ⟨fun _ => coarseText_events hS hL hd, fun _ _ => coarse_events hS hL hd, fun _ =>
    ⟨fun h => prob_yes hS hL hd (coarse_yes hS hL hd h), fun h hO => prob_no hS hL hd (coarse_no hS hL hd h hO)⟩⟩

end

/-! ## Remark 7.17 -/

private theorem BostMultiplicativity.dmin_dual (BQ : BostMultiplicativity) {r r' : ℕ}
    {U : Submodule ℤ (EuclideanSpace ℝ (Fin r))} {U' : Submodule ℤ (EuclideanSpace ℝ (Fin r'))}
    (hU : IsDiscreteLattice U) (pos : latticeRank U ≠ 0) (hU' : IsDiscreteLattice U') (pos' : latticeRank U' ≠ 0) :
    minNormalizedDet (dual (tensorProduct U U')) = minNormalizedDet (dual U) * minNormalizedDet (dual U') :=
  (congrArg minNormalizedDet ((isTensor_vecTensor.dual_tensorBy hU hU').trans (tens_eq ..).symm)).trans <| BQ _ _ _ _
    hU.isLat_dual (hU.isLat_dual.rk_eq_zero_iff.not.1 (hU.rk_dual.trans_ne pos))
    hU'.isLat_dual (hU'.isLat_dual.rk_eq_zero_iff.not.1 (hU'.rk_dual.trans_ne pos'))

/-- Lemma 7.2 with a densest sublattice `Γ₀` in place of `u₀`. -/
private theorem flatspace_dense (BQ : BostMultiplicativity) (hP : P.Ok) {B : Matrix (Fin P.n) (Fin P.n) ℝ}
    {s : State ℝ P.n} (h : s.Valid B) (hN : 1 / P.F < dminG s.N⁻¹) (hγ : P.γi s.l ≤ s.ndl B) {Γ₀}
    (hΓ : Γ₀ ≤ rowLat B) (ne : Γ₀ ≠ ⊥) (densest : normalizedDet Γ₀ = minNormalizedDet (rowLat B))
    (short : normalizedDet Γ₀ ≤ 2) :
    ∃ 𝓕 : Submodule ℝ (Fin s.f → ℝ), (s.f : ℝ) / P.h < Module.finrank ℝ 𝓕 ∧ ∀ x, ∀ z ∈ 𝓕, ∀ u ∈ linearSpan Γ₀,
      |s.aG O B (x + vecMulVec u.ofLp z) - s.aG O B x| ≤ P.eps := by
  obtain ⟨L, H, Φ, coords, c, minNormalizedDet_eq, -⟩ := h.exists_scaled
  obtain ⟨D, hD, rkD, dualD, dim⟩ := c.exists_flat_lattice hP (minNormalizedDet_eq ▸ hN) (coords.nd_eq ▸ hγ)
  have latD := (c.isLat_dual rfl).1.mono hD
  have latΛ := (isLat_rowLat (posDef_mul_transpose h.unit)).1
  have latΓ := latΛ.mono hΓ
  have hσ : (0 : ℝ) < P.σ (s.l - 1) := by positivity
  set σ := (P.σ (s.l - 1) : ℝ)
  set U := linearImage (K := ℝ) (σ • LinearMap.id) Γ₀
  obtain ⟨rkU, dualU⟩ := dmin_dual_img latΓ (σ • LinearMap.id) hσ fun y y' => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, real_inner_smul_right, sq, mul_assoc]
  replace rkU : latticeRank U ≠ 0 := rkU.trans_ne (latΓ.rk_eq_zero_iff.not.2 ne)
  have latU := (isLat_rowLat (posDef_mul_transpose (dmin_rowLat_smul h.unit hσ).1)).1.mono
    (show U ≤ _ from rowLat_smul σ B ▸ Submodule.map_mono hΓ)
  obtain ⟨lat, rank⟩ := isLat_tens latU latD
  have dualΓ : 1 / 2 ≤ minNormalizedDet (dual Γ₀) :=
    (one_div_le_one_div_of_le latΓ.nd_pos short).trans (latΛ.one_div_nd_le_dmin_dual hΓ ne densest)
  have smooth : P.T ≤ minNormalizedDet (dual (tensorProduct U D)) :=
    calc (P.T : ℝ) = σ⁻¹ * (1 / 2) * (2 * P.T * σ) := by field_simp
      _ ≤ σ⁻¹ * minNormalizedDet (dual Γ₀) * minNormalizedDet (dual D) := by gcongr
      _ = _ := by rw [BQ.dmin_dual latU rkU latD rkD, dualU]
  refine ⟨_, dim, ?_⟩
  rintro x _ ⟨z, hz, rfl⟩ u hu
  have mem : vecTensor _ _ u z ∈ linearSpan (tensorProduct U D) :=
    tens_eq U D ▸ mem_linearSpan_tensorBy
      ((linearSpan_linearImage _ Γ₀).ge ⟨σ⁻¹ • u, Submodule.smul_mem _ _ hu, smul_inv_smul₀ hσ.ne' u⟩) hz
  rw [show vecMulVec u.ofLp ((WithLp.linearEquiv 2 ℝ _).toLinearMap z) = Matrix.ofPairs (vecTensor _ _ u z).ofLp by
    ext
    simp [ofPairs_apply, vecTensor, tensorOfTwo_apply, vecMulVec_apply]]
  simpa only [coords.aG_eq c] using c.flat O hP (lat.rk_eq_zero_iff.not.1 (rank.trans_ne (mul_ne_zero rkU rkD)))
    (tens_mono (Submodule.map_mono hΓ) hD) smooth x _ mem

/-- `nd(P Γ₀)² ≤ ρ nd(Γ₀)²` for the bound `ρ` on the span of `Γ₀`; so a restart multiplies
`nd_min(Λ)²` by at most `ρ` if `Γ₀` is a densest sublattice. -/
private theorem dmin_restart {ι : Type} [Fintype ι] [DecidableEq ι] {B A : Matrix ι ι ℝ} (hB : IsUnit B.det)
    (hA : 1 ≤ A) {Γ₀} (hΓ : Γ₀ ≤ rowLat B) (ne : Γ₀ ≠ ⊥) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ u ∈ linearSpan Γ₀, norm₂ (A *ᵥ u.ofLp) ^ 2 ≤ ρ * ‖u‖ ^ 2) :
    minNormalizedDet (rowLat (B * Aᵀ)) ≤ normalizedDet (linearImage (lin A) Γ₀) ∧
      normalizedDet (linearImage (lin A) Γ₀) ^ 2 ≤ ρ * normalizedDet Γ₀ ^ 2 := by
  have unitA := (PosDef.one.of_le hA).isUnit_det
  have latΓ := (isLat_rowLat (posDef_mul_transpose hB)).1.mono hΓ
  have unit : IsUnit (B * Aᵀ).det := by
    rw [det_mul, det_transpose]
    exact hB.mul unitA
  obtain ⟨_, distorts⟩ := Distorts.exists_of_upper (Λ := Γ₀) (f := lin A)
    (LinearMap.ker_eq_bot.2 (lin_injective unitA) ▸ disjoint_bot_right) (sqrt_pos.2 hρ) fun u hu => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt hρ.le]
      exact h u hu
  have close := distorts.biLipschitz latΓ
  refine ⟨(isLat_rowLat (posDef_mul_transpose unit)).1.minNormalizedDet_le
    (rowLat_mul_transpose B A ▸ Submodule.map_mono hΓ) (close.ne_bot ne), ?_⟩
  calc _ ≤ (√ρ * normalizedDet Γ₀) ^ 2 := pow_le_pow_left₀ (nd_nonneg _) (close.nd_le ne) 2
    _ = _ := by rw [mul_pow, sq_sqrt hρ.le]

/-- P04 Remark 7.17, for the procedures of `thm_coarse`. Assumes that `nd_min` is multiplicative (an open question).
Theorem 7.15 (a) holds under the promise `nd_min(L) ≤ d`; for the machine: `coarseHat_dense`. -/
theorem rem_dense (BQ : BostMultiplicativity) (hS : Setting P c ς ch) (hL : IsUnit (re L).det)
    (hd : 0 < algebraMap 𝕜 ℝ d) (h : minNormalizedDet (rowLat (re L)) ≤ algebraMap 𝕜 ℝ d) :
    (coarse L d).prob (((P.estTask O).laws.add (.on ch)).add P.drawTask.laws) (· ≠ true) ≤ 0.1 := by
  refine prob_yes hS hL hd (yes_of_growth hS hL hd (fun Λ r => minNormalizedDet Λ ^ 2 ≤ r)
    (pow_le_one₀ (minNormalizedDet_nonneg _)
    (by rwa [(scaled_spec hL hd).2, div_le_one hd])) fun B s r hB hs hr size => ?_)
  have hG := posDef_mul_transpose hB.unit
  obtain ⟨Γ₀, ⟨hΓ, -⟩, ne, densest⟩ := (isLat_rowLat hG).1.exists_nd_eq_dmin (rowLat_ne_bot hG)
  obtain ⟨u, hu, u_ne⟩ := (Submodule.ne_bot_iff _).1 ne
  have short : normalizedDet Γ₀ ≤ 2 := by nlinarith [minNormalizedDet_nonneg (rowLat (re B))]
  refine (rg_yes_of_flat hS hB hs (𝒰 := linearSpan Γ₀) (fun _ hu a => (linearSpan Γ₀).smul_mem a hu) ⟨u,
    Submodule.subset_span hu, u_ne⟩
    fun t ht hN hγ => flatspace_dense BQ hS.ok ht hN hγ hΓ ne densest short).mono fun o ⟨notNo, stretched⟩ =>
      ⟨notNo, fun P' restarts one_le => ?_⟩
  obtain ⟨minNormalizedDet_le, nd_le⟩ := dmin_restart hB.unit one_le hΓ ne (by positivity) (stretched P' restarts)
  grw [pow_le_pow_left₀ (minNormalizedDet_nonneg _) minNormalizedDet_le 2, nd_le, densest, size]

/-! ## The model with real numbers -/

/-- An upper integral is bounded by expectations for the laws on two points that a task allows. -/
private theorem upperIntegral_le {S : Interface} (T : Task S) {q : S.Query} [MeasurableSpace (S.Answer q)]
    (μ : Measure (S.Answer q)) [IsProbabilityMeasure μ] (ok : ∀ a, T.Ok q a) (meas : MeasurableSet {a | T.Good q a})
    (pos : μ {a | T.Good q a} ≠ 0) (bad : μ.real {a | T.Good q a}ᶜ ≤ T.eps q) (f : S.Answer q → ℝ≥0∞) :
    Alg.upper μ f ≤ T.laws.fn 0 q f := by
  classical
  set G := {a | T.Good q a}
  have : Nonempty G := (nonempty_of_measure_ne_zero pos).to_subtype
  have : Nonempty (S.Answer q) := nonempty_of_isProbabilityMeasure μ
  let ν : PMF Bool := .ofFintype (cond · (μ G) (μ Gᶜ)) (by simp [measure_add_measure_compl meas])
  have two_points (a : G) (b) : μ G * f a + μ Gᶜ * f b ≤ T.laws.fn 0 q f := by
    refine le_trans (le_of_eq ?_) (Laws.le_fn (μ := ν.map (cond · a.1 b)) fun _ => ⟨fun c _ => ok c, ?_⟩)
    · simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
      simp [ν, ENNReal.tsum_add]
    · rw [PMF.pr_map]
      refine (ν.pr_mono (B := {false}) ?_).trans (by simpa [ν, PMF.real, measureReal_def] using bad)
      rintro (_ | _) notGood
      exacts [rfl, (notGood a.2).elim]
  calc _ ≤ ∫⁻ a, G.piecewise (fun _ => ⨆ a : G, f a) (fun _ => ⨆ b, f b) a ∂μ := by
        refine Alg.upper_le (measurable_const.piecewise meas measurable_const) (.of_forall fun a => ?_)
        by_cases ha : a ∈ G
        · simpa [ha] using le_iSup (fun a : G => f a) ⟨a, ha⟩
        · simpa [ha] using le_iSup f a
    _ = (⨆ a : G, μ G * f a) + ⨆ b, μ Gᶜ * f b := by
        simp [lintegral_piecewise meas, mul_comm (μ _), ENNReal.iSup_mul]
    _ ≤ _ := ENNReal.iSup_add_iSup_le two_points

section
variable {ch : Choices ℝ P.n} {L : Matrix (Fin P.n) (Fin P.n) ℝ} {d : ℝ} {est : Scale ℝ P.n → PMF ℚ}

/-- The model with real numbers is among the procedures of `thm_coarse`. -/
private theorem realModel_le (accurate : ∀ x, est x ∈ (P.estTask O).laws x) :
    ∀ q, Sum.elim P.Askable P.Drawable q → ∀ f, P.realModel est ch q f ≤ (procedures ch O).fn 0 q f
  | .inl (.inl x), hx, _ => (iInf_le _ hx.adm).trans <|
    le_add_self.trans (Laws.le_fn (L := (P.estTask O).laws) (p := 0) (accurate x))
  | .inl (.inr _), _, _ => iSup₂_le fun _ chosen => le_add_self.trans (Laws.le_fn_on (ans := ch) (p := 0) chosen)
  | .inr x, hx, f => by
    have likely : 1 / 30 ≤ (gaussLaw x.S).real {v | GoodV P.h (re x.Q) x.S v} := (lem_high hx.dims hx.psd hx.primal).1
    have meas : MeasurableSet {v | GoodV P.h (re x.Q) x.S v} := measurableSet_goodBy ..
    rw [Par.realModel]
    refine upperIntegral_le P.drawTask (q := x) (gaussLaw x.S) (fun _ => trivial) meas (fun null => ?_) ?_ f
    · exact absurd likely (by simp [measureReal_def, show gaussLaw x.S {v | GoodV P.h (re x.Q) x.S v} = 0 from null])
    · exact (probReal_compl_eq_one_sub meas).trans_le ((sub_le_sub_left likely 1).trans (by norm_num [Par.drawTask]))

/-- The standing hypothesis `ε ≤ 1/M` holds for `ε = M^(-20) W^(-2k)`. -/
theorem Par.Coarse.ok (hC : P.Coarse) (hq : (2 : ℝ) ^ (P.n / 2 : ℝ) ≤ P.α * P.q) (hR : P.LargeRank) : P.Ok := by
  refine ⟨hq, hC.eps_eq ▸ one_div_le_one_div_of_le (by positivity) ?_, hR⟩
  exact_mod_cast (Nat.le_self_pow (by norm_num) P.M).trans (Nat.le_mul_of_pos_right _ (by positivity))

private theorem setting (hq : (2 : ℝ) ^ (P.n / 2 : ℝ) ≤ P.α * P.q) (hC : P.Coarse) (hR : P.LargeRank)
    (hc : ch.Coarse P 1 0) : Setting P 1 0 ch := .exact (hC.ok hq hR) hC hc

private theorem ans_on {L : Laws (estSig ℝ P.n)} : ∀ q a, (L.add (.on ch)).ans q a → AllowedAnswers.add ⊤ ch q a :=
  Laws.ans_add_on fun _ _ _ => trivial

variable [Enc ℝ]

private theorem mean_realModel_le (accurate : ∀ x, est x ∈ (P.estTask O).laws x) (hS : Setting P 1 0 ch)
    (hL : IsUnit L.det) (hd : 0 < d) (b₀ : Bool) :
    (coarse L d).mean (P.realModel est ch) 0 (fun b => if b ≠ b₀ then 1 else 0) ≤
      (coarse L d).prob (procedures ch O) (· ≠ b₀) := by
  have good := (Laws.good (procedures ch O) 0).mono (Laws.ans_add (ans₂ := ⊤) ans_on fun _ _ _ => trivial)
  rw [Alg.mean_eq_wp]
  refine (Alg.wp_mono_fn good le_rfl fun q o =>
    realModel_le accurate q (coarse_asks (L := L) (d := d) hS hL hd q o)).trans_eq ?_
  rw [Alg.prob_def]
  congr!

end

/-! ## The trusted statements -/

private theorem le_chance {S : Interface} {ans : AllowedAnswers S} {𝒪 : S.Oracle} {t : Alg S Bool} {L : Laws S}
    (hO : ∀ h q, 𝒪 h q ∈ L q) (sub : ∀ q a, L.ans q a → ans q a)
    (fin : t.events (.on ans) ≠ ⊤) {b : Bool} {r : ℝ≥0} (h : t.prob L (· ≠ b) ≤ r) : 1 - r ≤ t.chance 𝒪 {b} :=
  have rounds : t.wp (L.fn 0) 1 0 ≤ t.events L :=
    Alg.wp_mono_fn (L.good _) le_rfl fun _ _ _ => add_le_add_left zero_le_one _
  Alg.le_chance hO (ne_top_of_le_ne_top fin (rounds.trans (Alg.events_mono sub))) r.2 (by simpa using h)

section
variable [Enc ℝ] {est : Scale ℝ P.n → PMF ℚ} (accurate : P.Ok → ∀ x, est x ∈ (P.estTask O).laws x)
include accurate

/-- Theorem 6.3 in the model with real numbers, for estimates with values in `[0, 1]` that are accurate as in (5.1),
except with probability at most `ε²`. -/
theorem fine_real : P.FirstReduction est (P.Good O) := by
  intro ch 𝒪 L d hq hF hR hc serves hL hd
  have hP := hF.ok hq hR
  obtain ⟨count, wrong⟩ := thm_fine (L := L) (d := d) hP hF hc hL hd
  have served h : ∀ q, 𝒪 h q ∈ (P.estTask O).laws.add (.on ch) q :=
    Sum.rec (fun x valid => (serves h).1 x valid.adm ▸ accurate hP x valid) (serves h).2
  have right {b} (h : (fine L d).prob ((P.estTask O).laws.add (.on ch)) (· ≠ b) ≤ 0.1) :
      0.9 ≤ (fine L d).chance 𝒪 {b} :=
    le_of_eq_of_le (by norm_num) (le_chance (r := 0.1) served ans_on (ne_top_of_le_ne_top (by finiteness) (count ⊤)) h)
  exact ⟨atMost (fun h q a ha => ans_on q a ⟨_, served h q, ha⟩) (mod_cast count ⊤),
    fun h => right ((wrong O).1 h), fun h hO => right ((wrong O).2 h hO)⟩

/-- Theorem 7.15 in the same form. -/
theorem coarse_real : P.SecondReduction est (P.Good O) := by
  intro ch L d hq hC hR hc hL hd
  have hS := setting hq hC hR hc
  obtain ⟨count, ends, wrong⟩ := thm_coarse (L := L) (d := d) hS hL hd
  refine ⟨fun 𝒪 chosen good => atMost (fun h => ?_) ((count ⊤).trans_eq (by norm_cast)),
    fun 𝒪 chosen => atMost (fun h => ?_) ((ends ⊤ ⊤).trans_eq (by norm_cast)),
    fun yes => (mean_realModel_le (accurate hS.ok) hS hL hd _).trans ((wrong O).1 yes),
    fun no hO => (mean_realModel_le (accurate hS.ok) hS hL hd _).trans ((wrong O).2 no hO)⟩
  · rintro ((_ | q) | x) o ho
    exacts [trivial, chosen h q o ho, fun v e => good h x v (by rwa [Option.mem_def.1 e] at ho)]
  · rintro ((_ | q) | x) o ho
    exacts [trivial, chosen h q o ho, trivial]

/-- Remark 7.17 in the same form. -/
theorem dense_real (BQ : BostMultiplicativity) : P.SecondReductionDensest est := fun ch L d hq hC hR hc hL hd =>
  have hS := setting hq hC hR hc
  ⟨(coarse_real accurate ch L d hq hC hR hc hL hd).2.1, fun yes =>
    (mean_realModel_le (accurate hS.ok) hS hL hd _).trans (rem_dense (O := O) (L := L) (d := d) BQ hS hL hd yes)⟩

end

/-- P04 Theorem 6.3, in the trusted form. -/
theorem fineTheorem : FineTheorem := fun _ _ => fine_real Par.Ok.drawnLaw_mem

/-- P04 Theorem 7.15, in the trusted form. -/
theorem coarseTheorem : CoarseTheorem := fun _ _ => coarse_real Par.Ok.drawnLaw_mem

/-- PAPER. P04 Remark 7.17 in the model with real numbers. -/
theorem denseRemark : DenseRemark := fun BQ _ _ _ => dense_real Par.Ok.drawnLaw_mem BQ

end QL.P04
