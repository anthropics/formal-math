/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Tensor.Two
public import QL.P04.Fine.Fine
public import QL.P04.State.Smooth
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.Run.Texts.Ask
import QL.Num.Logs.Basic

/-! # Paper 4, Section 7.3: the steps of Algorithm 7.11

The numbers for one index, the update of `Q`, Lemma 7.12, and what the algorithm asks and returns for all estimates. -/

public section

namespace QL.P04

open ProbabilityTheory Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {P : Par} {l : ℕ}

/-! ## The numbers for one index -/

theorem Par.η_eq (P : Par) (l : ℕ) : P.η l = 1 / P.W ^ (P.k - (l - 1)) := by rw [Par.η, Par.θc]; ring

/-- PAPER. P04 (7.5): `η_l = 2 θ_l / W`. -/
theorem Par.η_eq_div (h₁ : 1 ≤ l) (h₂ : l ≤ P.k) : (P.η l : ℝ) = 2 * P.θc l / P.W := by
  rw [Par.η, Par.θc, Par.θc, show P.k - (l - 1) = P.k - l + 1 by omega]
  push_cast
  field

/-- What (7.5) and step 6 of Algorithm 7.11 say of `η`, `j_*` and `δ'` for the index `l`. -/
structure Par.Level (P : Par) (l : ℕ) : Prop where
  η_pos : (0 : ℝ) < P.η l
  η_le_one : (P.η l : ℝ) ≤ 1
  eps_le : (P.eps : ℝ) ≤ P.η l ^ 2 / P.M ^ 20
  js_eq : (P.js l : ℝ) = P.M ^ 3 / P.η l
  δ'_eq : (P.δ' l : ℝ) = P.η l / P.M ^ 3

theorem Par.Coarse.level (hC : P.Coarse) (hl : 1 ≤ l) : P.Level l where
  η_pos := by positivity
  η_le_one := by
    rw [Par.η_eq]
    logs
  eps_le := (Rat.cast_le.2 (hC.threshold hl).2).trans_eq (by simp)
  js_eq := by
    rw [Par.js, Par.η_eq, one_div, div_inv_eq_mul, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_natCast]
    simp
  δ'_eq := by simp [Par.δ']

/-- PAPER. P04 Algorithm 7.11: `j_* = M³/η` and `W/32` are integers. -/
theorem Par.Coarse.js_eq (hC : P.Coarse) (hl : 1 ≤ l) : (P.js l : ℝ) = P.M ^ 3 / P.η l ∧ 32 ∣ P.W := by
  refine ⟨(hC.level hl).js_eq, pow_dvd_pow 2 (show 5 ≤ P.lgW from ?_)⟩
  have h_pos : 0 < P.h := lt_of_lt_of_le (by norm_num) P.eight_le_h
  have large : 2 ^ 5 ≤ C₂ * P.h ^ 12 := le_trans (by norm_num [C₂]) (Nat.le_mul_of_pos_right _ (pow_pos h_pos 12))
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 (large.trans (Nat.le_pow_clog one_lt_two _))

theorem Par.Coarse.eps_le (hC : P.Coarse) (hl : 1 ≤ l) : (P.eps : ℝ) ≤ P.η l / 32 := by
  logs [(hC.level hl).eps_le, (hC.level hl).η_le_one, P.le_M']

/-- The error of the matrix `g_j`, from the errors of its `n f` coordinates. -/
private theorem Par.Level.gradient_error (h : P.Level l) {f : ℕ} (hf : f ≤ P.n) :
    √(P.n * f) * (2 * (P.δ' l : ℝ) ^ 2 + 2 * (P.eps / P.δ' l)) ≤ P.η l / 2 / P.M ^ 4 :=
  calc _ ≤ P.n * (2 * (P.δ' l : ℝ) ^ 2 + 2 * (P.eps / P.δ' l)) := by
        rw [h.δ'_eq]
        grw [hf, sqrt_mul_self P.n.cast_nonneg]
    _ = P.n * (2 * P.η l ^ 2 / P.M ^ 6 + 2 * P.eps * P.M ^ 3 / P.η l : ℝ) := by rw [h.δ'_eq]; field
    _ ≤ _ := by logs [h.η_le_one, h.eps_le, P.n_le_M, P.le_M']

theorem Par.le_W : 2 ^ 80 * P.h ^ 12 ≤ P.W := Nat.le_pow_clog one_lt_two _

theorem Par.pow_le_W : 2 ^ 80 ≤ P.W := by logs [@Par.le_W P, P.eight_le_h]

/-- PAPER. P04 Section 7, after (7.1): the ratios of consecutive thresholds are `h^12`, up to constant factors. -/
theorem Par.ratio_mem (h₁ : 1 ≤ l) (h₂ : l ≤ P.k) :
    (2 ^ 80 * P.h ^ 12 : ℝ) ≤ P.θc l / P.θc (l - 1) ∧ (P.θc l / P.θc (l - 1) : ℝ) < 2 ^ 81 * P.h ^ 12 := by
  have ratio : (P.θc l / P.θc (l - 1) : ℝ) = P.W := by
    have double := P.η_eq_div h₁ h₂
    rw [Par.η, Rat.cast_mul, Rat.cast_ofNat, eq_div_iff (by positivity)] at double
    rw [div_eq_iff (by positivity)]
    linarith
  have W_lt : P.W < 2 * (C₂ * P.h ^ 12) :=
    Nat.pow_clog_lt_mul one_lt_two (Nat.mul_pos (by norm_num [C₂]) (pow_pos (by have := P.eight_le_h; omega) 12))
  rw [ratio]
  exact ⟨mod_cast Par.le_W, mod_cast W_lt.trans_eq (by rw [C₂]; ring)⟩

theorem κ_le {f : ℕ} {x : Matrix (Fin P.n) (Fin f) ℝ} (hx : ‖x‖ ≤ P.s / 8) : P.κ * ‖x‖ ^ 2 ≤ 1 :=
  (Par.κ_mul_le (t := 1) (norm_nonneg x) (by linarith [Par.three_le_s (P := P)])).trans_eq (one_pow 2)

/-! ## The update of `Q` -/

variable {𝕜 : Type} {s : State 𝕜 P.n}

/-- The operator after an update with `g`. -/
@[expose] noncomputable def updated (s : State 𝕜 P.n) (p : Op P.n s.f ℚ × ℕ) (g : Matrix (Fin P.n) (Fin s.f) ℚ) :
    Op P.n s.f ℚ × ℕ :=
  (p.1 + (4 * s.f * P.s ^ 2 / P.η s.l ^ 2 : ℚ) • vecMulVec (vec g) (vec g), p.2 + 1)

theorem re_updated {p : Op P.n s.f ℚ × ℕ} (g : Matrix (Fin P.n) (Fin s.f) ℚ) : re (updated s p g).1 =
    re p.1 + (4 * s.f * P.s ^ 2 / P.η s.l ^ 2 : ℝ) • vecMulVec (vec (re g)) (vec (re g)) := by
  ext a b
  simp [updated, re, vec, vecMulVec_apply]

/-- The invariant of steps 2 to 6. -/
structure Updated {f : ℕ} (p : Op P.n f ℚ × ℕ) : Prop where
  psd : (re p.1).PosSemidef
  lt : p.2 < P.M ^ 3

theorem updated_zero {f : ℕ} : Updated (P := P) (f := f) (0, 0) := ⟨re_zero (𝕜 := ℚ) ▸ .zero, pow_pos P.M_pos 3⟩

theorem Updated.next {p : Op P.n s.f ℚ × ℕ} (h : Updated p) (g) (e : p.2 + 1 ≠ P.M ^ 3) : Updated (updated s p g) :=
  ⟨re_updated g ▸ h.psd.add (posSemidef_smul_vecMulVec (by positivity) _), lt_of_le_of_ne h.lt e⟩

/-! ## The calls of the algorithm -/

variable [Field 𝕜] [Algebra 𝕜 ℝ] {ch : Choices 𝕜 P.n} {c ς : ℝ} {O : Oracle P.Query}
  {B : Matrix (Fin P.n) (Fin P.n) 𝕜} {est : AllowedAnswers (estSig 𝕜 P.n)}

/-- What the algorithm needs of the matrices `v`: Lemma 7.4. -/
@[expose] noncomputable def Par.drawTask (P : Par) : Task (drawSig 𝕜 P.n) where
  Valid := P.Drawable
  Ok _ _ := True
  Good x v := GoodV P.h (re x.Q) (re x.S) (re v)
  eps _ := 29 / 30

/-- The standing hypotheses of Sections 7.3 and 7.4; `c = 1`, `ς = 0` for the printed algorithm. -/
@[sign] structure Setting (P : Par) (c ς : ℝ) (ch : Choices 𝕜 P.n) : Prop where
  ok : P.Ok
  coarse : P.Coarse
  ch : ch.Coarse P c ς
  le_c : 0.8 ≤ c
  ς_nonneg : 0 ≤ ς
  ς_le : ς ≤ P.eps

theorem Setting.exact (hP : P.Ok) (coarse : P.Coarse) (choices : ch.Coarse P 1 0) : Setting P 1 0 ch :=
  ⟨hP, coarse, choices, by norm_num, le_rfl, mod_cast Par.eps_pos.le⟩

theorem Setting.half_lt (hS : Setting P c ς ch) : 1 / 2 < c := by linarith [hS.le_c]

theorem κ_zero {f : ℕ} : P.κ * ‖re (0 : Matrix (Fin P.n) (Fin f) 𝕜)‖ ^ 2 ≤ 1 := by simp [re_zero]

theorem Probed.dims (h : Probed B s) : Dims P.n s.f P.h :=
  ⟨h.valid.f_pos.1, h.valid.f_pos.2, P.eight_le_h, P.n_le_pow_h⟩

section
variable (hS : Setting P c ς ch) (h : Probed B s) {p : Op P.n s.f ℚ × ℕ} (hp : Updated p)
include hS h hp

theorem Probed.dual {Z o} (found : (pickDich p.1).Out ch (.inl Z)) (ho : (pickDual p.1 Z).Out ch o) :
    Dual P.h (re p.1) (re Z) ∧ DualStep c ς P.h (re p.1) (re Z) (o.map re) :=
  have dual : Dual P.h (re p.1) (re Z) := hS.ch.dich p.1 h.dims hp.psd _ found
  ⟨dual, hS.ch.dual p.1 Z h.dims hp.psd dual o ho⟩

theorem Probed.drawable {S} (found : (pickDich p.1).Out ch (.inr S)) : P.Drawable ⟨s.f, p.1, S⟩ :=
  ⟨h.dims, hp.psd, hS.ch.dich p.1 h.dims hp.psd _ found⟩

theorem Probed.scale {S v a} (found : (pickDich p.1).Out ch (.inr S)) (hv : P.candOk ⟨s.f, p.1, S⟩ (some v))
    (ha : (pickScale v).Out ch a) : (P.s : ℝ) / 9 ≤ ‖re (a • v)‖ ∧ ‖re (a • v)‖ ≤ P.s / 8 :=
  hS.ch.scale _ _ v h.dims hp.psd (h.drawable hS hp found).primal (hv v rfl) a ha

end

/-! ## The cases of steps 2 to 6 -/

section
variable {x : Matrix (Fin P.n) (Fin s.f) 𝕜} {p : Op P.n s.f ℚ × ℕ}

/-- Step 6: no `j` is found, or the update is the last one that is allowed, or `Q` is updated. -/
theorem update_sure {R : Option (Op P.n s.f ℚ × ℕ) → Prop}
    (missing : ∀ l, (Alg.collect (P.js s.l + 1) (gradient B s x)).Out est l →
      (∀ g ∈ l, |frobIp (re g) (re x)| < P.η s.l / 2) → R none)
    (found : ∀ j ≤ P.js s.l, ∀ g, (gradient B s x j).Out est g → P.η s.l / 2 ≤ |frobIp (re g) (re x)| →
      (p.2 + 1 = P.M ^ 3 → R none) ∧ (p.2 + 1 ≠ P.M ^ 3 → R (some (updated s p g)))) :
    (update B s x p).Sure (est.add ch) R := by
  refine .bind (.inl fun _ => id) fun l collected => .bind (.inr such_sure) fun
    | none, absent => .pure (missing l collected fun g hg => not_le.1 (mt decide_eq_true (absent g hg)))
    | some g, ⟨mem, large⟩ => ?_
  obtain ⟨j, hj, computed⟩ := Alg.mem_collect collected mem
  obtain ⟨last, more⟩ := found j (Nat.le_of_lt_succ hj) g computed (of_decide_eq_true large)
  exact .ite (fun e => .pure (last e)) fun ne => .step (more ne)

variable [Enc 𝕜] {R : (Op P.n s.f ℚ × ℕ) ⊕ State 𝕜 P.n ⊕ RungOut 𝕜 P.n → Prop}

/-- Steps 4, 5 and 6, for the estimates `a` at `0` and `b` at `x`. -/
theorem probe_sure (steps : ∀ a b, (estBoth B s 0).Out est a → (estBoth B s x).Out est b →
      (P.η s.l ≤ |a.1 - a.2| → (exitAt B s 0).Sure ch fun o => R (.inr (.inr o))) ∧
      (P.η s.l ≤ |b.1 - b.2| → (exitAt B s x).Sure ch fun o => R (.inr (.inr o))) ∧
      (|a.1 - a.2| < P.η s.l → |b.1 - b.2| < P.η s.l → |b.1 - a.1| < P.η s.l →
        (moveAt s x).Sure ch fun t => R (.inr (.inl t))) ∧
      (P.η s.l ≤ |b.1 - a.1| →
        (update B s x p).Sure (est.add ch) fun o => R (o.elim (.inr (.inr (.inl true))) .inl))) :
    (probe B s x p).Sure (est.add ch) R := by
  refine .bind (.inl fun _ => id) fun a ha => .bind (.inl fun _ => id) fun b hb => ?_
  obtain ⟨exitZero, exitPoint, move, record⟩ := steps a b ha hb
  refine .bind (.inr such_sure) fun
    | some y, ⟨mem, differ⟩ => ?_
    | none, close => .whether (fun near => ?_) fun far =>
      (record (not_lt.1 far)).bind fun | none, h | some _, h => .pure h
  · obtain rfl | rfl := List.mem_pair.1 mem
    exacts [(exitZero (of_decide_eq_true differ)).inr.bind fun _ => .pure,
      (exitPoint (of_decide_eq_true differ)).inr.bind fun _ => .pure]
  · simp only [Chosen, List.forall_mem_cons, decide_eq_true_eq, not_le] at close
    obtain ⟨atZero, atPoint, -⟩ := close
    exact (move atZero atPoint near).inr.bind fun _ => .pure

/-- Steps 2 and 3: the case (Dual), or no matrix `v` is found, or the steps 4 to 6 follow at `x = c v`. -/
theorem innerBody_sure {a : AllowedAnswers (candSig 𝕜 P.n)}
    (dual : ∀ Z o, (pickDich p.1).Out ch (.inl Z) → (pickDual p.1 Z).Out ch o →
      R (.inr (.inr (o.elim (.inl false) fun P' => .inr (.inl P')))))
    (missed : ∀ S, (pickDich p.1).Out ch (.inr S) → a ⟨s.f, p.1, S⟩ none → R (.inr (.inr (.inl true))))
    (drawn : ∀ S v c, (pickDich p.1).Out ch (.inr S) → a ⟨s.f, p.1, S⟩ (some v) → (pickScale v).Out ch c →
      (probe B s (c • v) p).Sure (est.add ch) R) : (innerBody B s p).Sure ((est.add ch).add a) R :=
  .step_bind <| .bind (.inl (.inr fun _ => id)) fun
    | .inl Z, found => .bind (.inl (.inr fun _ => id)) fun | none, h | some _, h => .pure (dual Z _ found h)
    | .inr S, found => .bind (.inr fun _ => id) fun
      | none, h => .pure (missed S found h)
      | some v, h => .bind (.inl (.inr fun _ => id)) fun c hc => .step_bind (drawn S v c found h hc).inl

end

/-- Step 1 returns YES, in two cases, or the steps 2 to 6 follow, up to a noise addition or an output. -/
theorem rungBody_sure [Enc 𝕜] {a : AllowedAnswers (candSig 𝕜 P.n)} {p : State 𝕜 P.n × ℕ}
    {R : (State 𝕜 P.n × ℕ) ⊕ RungOut 𝕜 P.n → Prop}
    (stuck : (explore (P.θc p.1.l) p.1).Out (est.add ch) none → R (.inr (.inl true)))
    (low : ∀ t, (explore (P.θc p.1.l) p.1).Out (est.add ch) (some t) → t.l < P.k ∧ t.real.ndl (re B) ≤ P.γ →
      R (.inr (.inl true)))
    (high : ∀ t, (explore (P.θc p.1.l) p.1).Out (est.add ch) (some t) → ¬(t.l < P.k ∧ t.real.ndl (re B) ≤ P.γ) →
      (Alg.loop (innerBody B t) (0, 0)).Sure ((est.add ch).add a) (Sum.elim (fun t' =>
        (p.2 + 1 = P.W / 32 → R (.inr (.inl true))) ∧ (p.2 + 1 ≠ P.W / 32 → R (.inl (t', p.2 + 1))))
        fun o => R (.inr o))) : (rungBody B p).Sure ((est.add ch).add a) R :=
  .step_bind <| .bind (.inl fun _ => id) fun
    | none, h => .pure (stuck h)
    | some t, h => .whether (fun dense => .pure (low t h dense)) fun sparse => (high t h sparse).bind fun
      | .inl _, ⟨last, more⟩ => .ite (fun e => .pure (last e)) fun ne => .pure (more ne)
      | .inr _, output => .pure output

/-! ## Lemma 7.12 -/

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {a : Matrix ι κ ℝ → ℝ}

private theorem Analytic.frob_grad_le (h : Analytic a) (x) : frob (grad a x) ≤ 2 := by
  have sq_le : frob (grad a x) ^ 2 ≤ 2 * frob (grad a x) := by
    simpa [h.dirD_one, ← frob_sq_eq] using h.deriv_le x (grad a x) 1
  nlinarith [norm_nonneg (matVec (grad a x))]

/-- An approximate gradient gives approximate directional derivatives. -/
theorem Analytic.abs_frobIp_sub_le (h : Analytic a) (g y v) :
    |frobIp g v - dirD 1 a y v| ≤ frob (g - grad a y) * frob v :=
  h.dirD_one y v ▸ (congrArg abs (sub_dotProduct ..)).ge.trans (abs_frobIp_le (g - grad a y) v)

end

variable [CharZero 𝕜]

section
variable {x : Matrix (Fin P.n) (Fin s.f) 𝕜} {j : ℕ}

private theorem re_grid (x : Matrix (Fin P.n) (Fin s.f) 𝕜) (j : ℕ) (p : Fin P.n × Fin s.f) :
    re (((j / P.js s.l : ℚ) : 𝕜) • x) = (j / P.js s.l : ℝ) • re x ∧
      re (single p.1 p.2 ((P.δ' s.l : ℚ) : 𝕜)) = (P.δ' s.l : ℝ) • single p.1 p.2 1 := by
  constructor <;> ext <;> simp [re, single, apply_ite (algebraMap 𝕜 ℝ)]

variable (hC : P.Coarse) (h : Probed B s) (hx : ‖re x‖ ≤ P.s / 8)
include hC h hx

/-- The matrices `x' = (j/j_*) x ± δ' u_l` satisfy `κ ‖x'‖² ≤ 1`. -/
private theorem Probed.κ_grid (hj : j ≤ P.js s.l) (p : Fin P.n × Fin s.f) :
    P.κ * ‖re (((j / P.js s.l : ℚ) : 𝕜) • x + single p.1 p.2 ((P.δ' s.l : ℚ) : 𝕜))‖ ^ 2 ≤ 1 ∧
      P.κ * ‖re (((j / P.js s.l : ℚ) : 𝕜) • x - single p.1 p.2 ((P.δ' s.l : ℚ) : 𝕜))‖ ^ 2 ≤ 1 := by
  have level : P.Level s.l := hC.level h.valid.one_le
  have segment : ‖(j / P.js s.l : ℝ) • re x‖ ≤ P.s / 8 := by
    grw [norm_smul, norm_of_nonneg (by positivity), div_le_one_of_le₀ (mod_cast hj) (by positivity), one_mul, hx]
  have offset : ‖(P.δ' s.l : ℝ) • single p.1 p.2 (1 : ℝ)‖ ≤ 1 := by
    grw [norm_smul, l2_opNorm_le_frob, frob_single, abs_one, mul_one, level.δ'_eq, norm_of_nonneg (by positivity)]
    logs [level.η_le_one]
  have small {y : ℝ} (nonneg : 0 ≤ y) (le : y ≤ P.s / 8 + 1) : P.κ * y ^ 2 ≤ 1 :=
    (Par.κ_mul_le (t := 1) nonneg (by linarith [P.three_le_s])).trans_eq (one_pow 2)
  rw [re_add, re_sub, (re_grid x j p).1, (re_grid x j p).2]
  exact ⟨small (norm_nonneg _) (norm_add_le_of_le segment offset),
    small (norm_nonneg _) (norm_sub_le_of_le segment offset)⟩

private theorem Probed.gradient_meets (hj : j ≤ P.js s.l) :
    (gradient B s x j).Meets ⊤ P.Estimable (2 * P.n ^ 2 + 1) (2 * P.n ^ 2 + 1) ⊤ := by
  have card : P.n * s.f ≤ P.n ^ 2 := sq P.n ▸ Nat.mul_le_mul_left _ h.valid.f_pos.2
  refine ((Alg.Meets.tab (P := ⊤) (c := 1 + 1) (e := 0) fun p => ?_).bind (c' := 0) (e' := 0) fun _ _ =>
    .step trivial).le (by simp; omega) (by simp; omega)
  obtain ⟨plus, minus⟩ := h.κ_grid hC hx hj p
  exact (h.estG_meets plus).bind fun _ _ => (h.estG_meets minus).map fun _ _ => trivial

omit hC h hx in
/-- PAPER. P04 Lemma 7.12, part (a), for a state `s` and a matrix `x` as in step 6 of Algorithm 7.11. -/
theorem gr_error (hC : P.Coarse) (h : Probed B s) (hx : ‖re x‖ ≤ P.s / 8)
    (hj : j ≤ P.js s.l) : (gradient B s x j).Sure (P.accurate O) fun g =>
    frob (re g - grad (s.real.aG O (re B)) ((j / P.js s.l : ℝ) • re x)) ≤ P.η s.l / 2 / P.M ^ 4 ∧ frob (re g) ≤ 3 := by
  rintro _ ⟨g, hg, _, -, rfl⟩
  have analytic := (State.lem_smooth (O := O) h.valid).1
  have level : P.Level s.l := hC.level h.valid.one_le
  have δ_pos : (0 : ℝ) < P.δ' s.l := by rw [level.δ'_eq]; positivity
  set a := s.real.aG O (re B)
  set y := (j / P.js s.l : ℝ) • re x
  have coordinate (p q) : |(re (Matrix.ofPairs g) - grad a y) p q| ≤ 2 * P.δ' s.l ^ 2 + 2 * (P.eps / P.δ' s.l) := by
    obtain ⟨u, hu, v, hv, quotient⟩ := Alg.out_tab hg (p, q)
    obtain ⟨plus, minus⟩ := h.κ_grid hC hx hj (p, q)
    obtain ⟨re_y, re_unit⟩ := re_grid x j (p, q)
    have near_u := h.estG_sure (O := O) plus u hu
    have near_v := h.estG_sure (O := O) minus v hv
    rw [re_add, re_y, re_unit] at near_u
    rw [re_sub, re_y, re_unit] at near_v
    set e := (P.δ' s.l : ℝ) • single p q (1 : ℝ)
    calc _ = |(a (y + e) - a (y - e)) / (2 * P.δ' s.l) - dirD 1 a y (single p q 1) +
          (u - a (y + e) - (v - a (y - e))) / (2 * P.δ' s.l)| := by
          simp only [Matrix.sub_apply, re_apply, ofPairs_apply, of_apply, show g (p, q) = _ from quotient, grad]
          push_cast
          ring_nf
      _ ≤ 2 * P.δ' s.l ^ 2 + (2 * P.eps + 2 * P.eps) / (2 * P.δ' s.l) := by
          grw [abs_add_le, analytic.central y ((frob_single ..).trans abs_one) δ_pos, abs_div, abs_sub, near_u, near_v,
            abs_of_pos (mul_pos two_pos δ_pos)]
      _ = _ := by ring
  have error : frob (re (Matrix.ofPairs g) - grad a y) ≤ P.η s.l / 2 / P.M ^ 4 :=
    (frob_le_of_abs_le (by positivity) coordinate).trans (by simpa using level.gradient_error h.valid.f_pos.2)
  refine ⟨error, ?_⟩
  calc frob (re (Matrix.ofPairs g)) = frob (re (Matrix.ofPairs g) - grad a y + grad a y) := by rw [sub_add_cancel]
    _ ≤ P.η s.l / 2 / P.M ^ 4 + 2 := by grw [frob_add_le, error, analytic.frob_grad_le]
    _ ≤ 3 := by linarith [show (P.η s.l / 2 / P.M ^ 4 : ℝ) ≤ 1 by logs [level.η_le_one]]

omit hC h hx in
/-- PAPER. P04 Lemma 7.12, part (b), for the same `s` and `x`. -/
theorem gr_large (hC : P.Coarse) (h : Probed B s) (hx : ‖re x‖ ≤ P.s / 8)
    (far : P.η s.l - 4 * P.eps ≤ |s.real.aG O (re B) (re x) - s.real.aG O (re B) 0|) :
    (Alg.collect (P.js s.l + 1) (gradient B s x)).Sure (P.accurate O) fun l =>
      ∃ g ∈ l, ((P.η s.l : ℚ) : ℝ) / 2 ≤ |frobIp (re g) (re x)| := by
  have analytic := (State.lem_smooth (O := O) h.valid).1
  have level : P.Level s.l := hC.level h.valid.one_le
  have js_pos : 0 < P.js s.l := Nat.cast_pos.1 (level.js_eq ▸ by positivity : (0 : ℝ) < _)
  have second : 4 * frob (re x) ^ 2 ≤ (P.M : ℝ) ^ 2 := by
    grw [frob_sq_le (re x), Fintype.card_fin, hx]
    logs [Par.four_le (P := P) (f := s.f) h.valid.f_pos.2]
  obtain ⟨j, hj, slope⟩ := analytic.exists_grid (re x) js_pos second
  refine (Alg.Sure.collect fun i hi => gr_error (O := O) hC h hx (Nat.le_of_lt_succ hi)).mono fun l hl => ?_
  have lt : j < l.length := hl.1 ▸ Nat.lt_succ_of_le hj
  refine ⟨l[j], List.getElem_mem _, ?_⟩
  set μ' := dirD 1 (s.real.aG O (re B)) ((j / P.js s.l : ℝ) • re x) (re x)
  have steep : 3 / 4 * P.η s.l ≤ |μ'| :=
    have grid : (P.M ^ 2 / P.js s.l : ℝ) ≤ P.η s.l / 8 := by logs [level.js_eq, P.le_M']
    calc (3 / 4 * P.η s.l : ℝ) ≤ P.η s.l - 4 * P.eps - P.M ^ 2 / P.js s.l := by linarith [hC.eps_le h.valid.one_le]
      _ ≤ |μ'| := (sub_le_sub_right far _).trans slope
  have near : |frobIp (re l[j]) (re x) - μ'| ≤ P.η s.l / 4 :=
    calc _ ≤ P.η s.l / 2 / P.M ^ 4 * frob (re x) := by grw [analytic.abs_frobIp_sub_le, (hl.2 j lt).1]
      _ ≤ P.η s.l / 4 := by logs [P.le_M', frob (re x) ≤ P.M]
  rw [abs_sub_comm] at near
  linarith [abs_sub_abs_le_abs_sub μ' (frobIp (re l[j]) (re x))]

end

/-! ## What holds for all estimates -/

variable [Enc 𝕜]

omit [CharZero 𝕜] in
/-- The noise addition by `κ xᵀ x` gives a state, with what the proof of Proposition 7.13 uses of it. -/
theorem Probed.move (h : Probed B s) (hc : ch.Fine) (x) : (moveAt s x).Sure ch fun t =>
    State.Keeps (re B) s.real t.real ∧ (∀ O, t.real.bee₀ O = s.real.aU O (re x)) ∧
      t.real.pot (re B) = (s.real.noise ((P.κ : ℝ) • ((re x)ᵀ * re x))).pot (re B) := fun t o => by
  obtain ⟨-, -, bee, -, pot⟩ := State.noise_choose (B := re B) _ t o
  rw [Probed.re_move] at bee pot
  exact ⟨h.ready.noise hc Probed.psd_move t o, fun O => (bee O).trans (h.valid.aU_eq O _).symm, pot⟩

omit [CharZero 𝕜] in
/-- PAPER. P04, after Remark 7.10: the noise addition by `κ xᵀ x` replaces `B(0)` by `a^U(x)`. -/
theorem Probed.move_bee (h : Probed B s) (hc : ch.Fine) (x) :
    (moveAt s x).Sure ch fun t => ∀ O, t.real.bee₀ O = s.real.aU O (re x) :=
  (h.move hc x).mono fun _ ⟨_, bee, _⟩ => bee

omit [CharZero 𝕜] in
/-- The end of step 4. -/
theorem Probed.exit (h : Probed B s) (hc : ch.Fine) {x} (hx : P.κ * ‖re x‖ ^ 2 ≤ 1) :
    (exitAt B s x).Meets ch ⊤ 1 0 (Returned B s.l) := by
  have descent (above : s.l ≠ 1) : (s.descend B x).choose.Meets ch ⊤ 1 0 fun t => Returned B s.l (.inr (.inr t)) :=
    State.choose_meets ((h.descend hx hc above).mono fun _ ⟨ready, level, _⟩ => ⟨ready, level⟩)
  walk [exitAt, descent]

/-- A bound for the estimates and for the rounds of step 6; the proof of Theorem 7.15 counts
`2 n² (j_* + 1)` estimates. -/
private noncomputable def Par.gradients (P : Par) (l : ℕ) : ℕ := (P.js l + 1) * (2 * P.n ^ 2 + 2) + 1

/-- What steps 2 to 6 return: the operator after an update, the state after a noise addition, or the output. -/
private def Onward (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (s : State 𝕜 P.n) (p : Op P.n s.f ℚ × ℕ) :
    (Op P.n s.f ℚ × ℕ) ⊕ State 𝕜 P.n ⊕ RungOut 𝕜 P.n → Prop :=
  Sum.elim (fun p' => Updated p' ∧ P.M ^ 3 - 1 - p'.2 < P.M ^ 3 - 1 - p.2)
    (Sum.elim (fun t => t.real.Ready (re B) ∧ t.l = s.l) (Returned B s.l))

section
variable (hS : Setting P c ς ch) (h : Probed B s) {p : Op P.n s.f ℚ × ℕ} (hp : Updated p)
include hS h hp

/-- Steps 4 to 6. -/
private theorem Probed.probe_meets {x} (hx : ‖re x‖ ≤ P.s / 8) :
    (probe B s x p).Meets (est.add ch) P.Askable (P.gradients s.l + 7) (P.gradients s.l + 7) (Onward B s p) := by
  have fine := hS.ch.toFine
  have atZero := h.estBoth_meets κ_zero
  have atPoint := h.estBoth_meets (κ_le hx)
  have exit {test a b y} (compared : Chosen test [(0, a), (x, b)] (some y)) :
      (exitAt B s (y : _ × ℚ × ℚ).1).Meets ch ⊤ 1 0 fun o => Onward B s p ((.inr ∘ .inr) o) := by
    obtain rfl | rfl := List.mem_pair.1 compared.1
    exacts [h.exit fine κ_zero, h.exit fine (κ_le hx)]
  have move : (moveAt s x).Meets ch ⊤ 1 0 fun t => Onward B s p ((.inr ∘ .inl) t) :=
    State.choose_meets ((h.move fine x).mono fun _ ⟨keeps, _⟩ => ⟨keeps.ready, keeps.l⟩)
  have gradients : (Alg.collect (P.js s.l + 1) (gradient B s x)).Meets ⊤ P.Estimable
      (P.gradients s.l) (P.gradients s.l) ⊤ :=
    (Alg.Meets.collect fun j hj => h.gradient_meets hS.coarse hx (Nat.le_of_lt_succ hj)).mono
      (by rw [Par.gradients]; nlinarith) le_rfl fun _ _ => trivial
  have record (g) (more : ¬p.2 + 1 = P.M ^ 3) : Onward B s p (.inl (updated s p g)) :=
    ⟨hp.next g more, Nat.sub_succ_lt_self _ _ (by have := hp.lt; omega)⟩
  walk [probe, update, atZero, atPoint, such_meets, exit, move, gradients]
  apply record
  assumption

/-- Steps 2 to 6. -/
private theorem Probed.inner_meets : (innerBody B s p).Meets ((est.add ch).add P.candOk)
    (Sum.elim P.Askable P.Drawable) (P.gradients s.l + 10) (P.gradients s.l + 10) (Onward B s p) := by
  have restart {Z P'} (found : (pickDich p.1).Out ch (.inl Z)) (chosen : (pickDual p.1 Z).Out ch (some P')) :
      Onward B s p (.inr (.inr (.inr (.inl P')))) :=
    have ⟨dual, step⟩ := h.dual hS hp found chosen
    (step.restart h.dims hp.psd dual hS.half_lt).1
  walk [innerBody, h.probe_meets hS hp]
  · apply restart <;> assumption
  · apply h.drawable hS hp
    assumption
  · refine (h.scale hS hp ?_ ?_ ?_).2 <;> assumption

end

/-- Proof of Theorem 7.15: the bound for the events between two runs of step 1. -/
@[expose] noncomputable def Par.stage (P : Par) : ℕ := 2 * P.M ^ 11 * P.W ^ (P.k - 1) + P.M ^ 8 * P.W ^ P.k

/-- The events of a run of Algorithm 5.5 and of at most `M³` runs of steps 2 to 6. -/
private theorem Par.Coarse.count_rungBody (hC : P.Coarse) (hl : 1 ≤ l) :
    (⌊P.M ^ 9 / P.θc l⌋₊ + 1) * (P.n ^ 2 + 6) + P.M ^ 3 * (P.gradients l + 10 + 1) < P.stage := by
  have level := hC.level hl
  have θ_le : (P.θc l : ℝ) ≤ 1 := by logs [θc]
  have rounds : (⌊P.M ^ 9 / P.θc l⌋₊ : ℝ) ≤ P.M ^ 9 / P.θc l := mod_cast Nat.floor_le (by positivity)
  have adjustment : ((⌊P.M ^ 9 / P.θc l⌋₊ + 1) * (P.n ^ 2 + 6) : ℝ) < P.M ^ 11 / P.θc l := by
    logs [P.n_le_M, P.le_M']
  have probing : (P.gradients l + 10 + 1 : ℝ) ≤ P.M ^ 5 / P.η l :=
    calc (P.gradients l + 10 + 1 : ℝ) ≤ 2 * (4 + 2 * P.n ^ 2 * (P.js l + 1)) := by logs [gradients, P.two_le_n]
      _ ≤ P.M ^ 5 / P.η l := by logs [level.js_eq, level.η_le_one, P.n_le_M, P.le_M']
  have θ_ge : (P.M ^ 11 / P.θc l : ℝ) ≤ 2 * P.M ^ 11 * P.W ^ (P.k - 1) := by logs [θc, P.k - l ≤ P.k - 1]
  have η_ge : (P.M ^ 3 * (P.M ^ 5 / P.η l) : ℝ) ≤ P.M ^ 8 * P.W ^ P.k := by
    rw [η_eq]
    logs
  rw [stage, ← Nat.cast_lt (α := ℝ)]
  push_cast
  exact add_lt_add_of_lt_of_le (adjustment.trans_le θ_ge) (le_trans (by gcongr) η_ge)

theorem rungBody_meets (hS : Setting P c ς ch) (hB : Based P (re B)) {p : State 𝕜 P.n × ℕ}
    (h : p.1.real.Ready (re B)) : (rungBody B p).Meets ((est.add ch).add P.candOk) (Sum.elim P.Askable P.Drawable)
      (P.stage - 1) (P.stage - 1) (Sum.elim
      (fun p' => p'.1.real.Ready (re B) ∧ p'.1.l = p.1.l ∧ p'.2 = p.2 + 1 ∧ p'.2 ≠ P.W / 32) (Returned B p.1.l)) := by
  have count := Nat.le_sub_one_of_lt (hS.coarse.count_rungBody h.one_le)
  have adjust := explore_meets (est := est) hS.ch.toFine (hS.coarse.threshold h.one_le).1 h
  refine .step_bind (((adjust.le (by gcongr; omega) le_rfl).inl.bind ?_).le count count)
  rintro (_ | t) ht
  · exact .pure trivial
  obtain ⟨keeps, adm⟩ := ht t rfl
  have probed : Probed B t := ⟨hB, keeps.ready.toValid, adm⟩
  have level : t.l = p.1.l := keeps.l
  refine .whether (fun _ => .pure trivial) fun _ => ?_
  have runs : P.M ^ 3 - 1 + 1 = P.M ^ 3 := Nat.sub_add_cancel (pow_pos P.M_pos 3)
  refine ((Alg.Meets.loop_measure (hN := le_rfl) Updated (P.M ^ 3 - 1 - ·.2) updated_zero fun _ =>
    probed.inner_meets hS).le
    (level ▸ Nat.mul_le_mul runs.le (Nat.le_succ _)) (level ▸ Nat.mul_le_mul_right _ runs.le)).bind
    (c' := 0) (e' := 0) ?_
  rintro (t' | o) inner
  · obtain ⟨ready, same⟩ := inner
    dsimp only
    split_ifs with last
    exacts [.pure trivial, .pure ⟨ready, same.trans level, rfl, last⟩]
  · exact .pure (level ▸ inner)

/-- For all estimates: what Algorithm 7.11 asks and returns, and how long it runs. -/
theorem rung_meets (hS : Setting P c ς ch) (hB : Based P (re B)) (h : s.real.Ready (re B)) :
    (rung B s).Meets ((est.add ch).add P.candOk) (Sum.elim P.Askable P.Drawable) (P.W * P.stage)
      (P.W * P.stage) (Returned B s.l) := by
  have W_large := P.pow_le_W
  have events_pos : 0 < P.stage := by rw [Par.stage]; positivity
  refine (Alg.Meets.loop_measure (fun p => p.1.real.Ready (re B) ∧ p.1.l = s.l ∧ p.2 < P.W / 32)
    (P.W / 32 - ·.2)
    ⟨h, rfl, by omega⟩ fun p ⟨ready, level, lt⟩ => (rungBody_meets hS hB ready).imp ?_).le
    (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))
  rintro (p' | o) returned
  · obtain ⟨ready', level', next, ne⟩ := returned
    exact ⟨⟨ready', level'.trans level, by omega⟩, by omega⟩
  · exact level ▸ returned

end QL.P04
