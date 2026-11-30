/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Decoder.Ideal
public import QL.Num.Real.LogNear
import QL.Num.Special.Exp
import QL.Num.Logs.Basic
import QL.Prob.Coupling.LiftsLaw
import QL.Prob.Measure.Interval
public import QL.P02.Decoder.Algorithms

/-! # The coupling of a batch with idealized experiments (Section 21.2; proof of Proposition B.2) -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory Matrix Alg

/-! ## An experiment of the algorithm and the idealized experiment with which it is coupled -/

section
variable {K : Type} [Field K] [LinearOrder K] [Emb K] {n k m q p : ℕ}
  {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q)

/-- The widths and the offset of the algorithm are close to those of the idealized experiment; `ζ = 2^(1 - p₁)`. The
offsets differ by the multiple `κ` of the exact offset `(χ/σ) ū`. -/
structure Near (ζ : ℝ) (σ χ : K) (u : Fin n → K) (c : Conf n) (x : Vec (Fin n)) : Prop where
  σ_pos : 0 < c.σ
  χ_pos : 0 < c.χ
  σ : LogNear (ζ / 2) (re σ) c.σ
  χ : LogNear (ζ / 2) (re χ) c.χ
  dir : ‖c.u‖ ≤ 1
  off : ∃ κ, |κ| ≤ 2 * ζ ∧ vecK u - x = κ • c.offset

/-- The coupling of the numbers. -/
@[expose] def NoiseRel (ζ χ : ℝ) (e' : K) (e : ℝ) : Prop := |e - re e'| ≤ 2 * ζ * χ * (1 + |e| / χ)

/-- P02, proof of Proposition B.2: `|e - e'| ≤ 2^(2 - p₁) χ (1 + |e|/χ)`, except with probability `2^(-p₁)`. -/
theorem lifts_noise {S : Interface} {E : Fn S} {t : Alg S K} {η χ' χ : ℝ}
    (h : Lifts (t.wp E 0) (gaussianMeasure ℝ χ') (fun e' e => |re e' - e| ≤ η * (χ' + |e|)) η)
    (r : LogNear η χ' χ) (χ_pos : 0 < χ) (h1 : η ≤ 1 / 2) :
    Lifts (t.wp E 0) (gaussianMeasure ℝ χ) (NoiseRel (2 * η) χ) η := by
  have h0 := r.exponent_nonneg
  have χ'_pos := r.pos χ_pos
  have width_le : χ' ≤ (1 + 2 * η) * χ := by grw [r.le, exp_le_one_add_two_mul h0 (by linarith)]
  refine h.map_right (measurePreserving_scale χ'_pos χ) fun e' e rounding => ?_
  set x := χ / χ' * e with hx
  have abs_le : |e| ≤ (1 + 2 * η) * |x| := by
    rw [abs_mul, abs_of_pos (div_pos χ_pos χ'_pos)]
    logs
  have scaling : |x - e| ≤ 2 * η * |x| := by
    rw [show x - e = -(χ' / χ - 1) * x by rw [hx]; field_simp; ring, abs_mul, abs_neg]
    gcongr
    exact r.abs_div_sub_one_le χ_pos.ne' (by linarith)
  calc |x - re e'| ≤ |x - e| + |re e' - e| := abs_sub_comm e (re e') ▸ abs_sub_le ..
    _ ≤ 2 * η * |x| + η * ((1 + 2 * η) * χ + (1 + 2 * η) * |x|) := by grw [scaling, rounding, width_le, abs_le]
    _ ≤ 4 * η * (χ + |x|) := by logs
    _ = _ := by field_simp; ring

/-- The coupling of the `(z, e)`. -/
@[expose] def PointRel (ζ χ : ℝ) (y : QVec n × K) (w : O.Y × ℝ) : Prop := toSpace y.1 = w.1 ∧ NoiseRel ζ χ y.2 w.2

/-- The coupling of the random choices. -/
structure ExpRel (ζ χ : ℝ) (y : Exp K n k m q) (ω : Choice O m) : Prop where
  fst : ∀ i, PointRel O ζ χ (y.1.1 i) (ω.pts i)
  snd : ∀ i, PointRel O ζ χ (y.1.2 i) (ω.pts' i)
  bit : y.2.1 = ω.2.1
  rerand : y.2.2.read O.k' = ω.2.2.read O.k'

/-- The score matrices are close and bounded. -/
@[expose] def MatRel (γ M : ℝ) (A' : KMat K n) (A : EMat n) : Prop := ∀ i j, |re (A' i j) - A i j| ≤ γ ∧ |A i j| ≤ M

variable {O} {ζ t : ℝ} {σ χ τ : K} {u : Fin n → K} {c : Conf n} {x : Vec (Fin n)}

/-- The coordinates of the points are bounded by `s`, the numbers `e/χ` and `⟨ū, z/σ⟩` by `t`, and the truncation has no
discontinuity within distance `d`. -/
structure Tame (p : ℕ) (c : Conf n) (x : Vec (Fin n)) (s t d : ℝ) (ω : Choice O m) : Prop where
  coord : ∀ i l, |O.pt c (ω.pts i) l| ≤ s ∧ |O.pt c (ω.pts' i) l| ≤ s
  noise : ∀ i, |(ω.pts i).2 / c.χ| ≤ t
  inner : ∀ i, |⟪c.u, ((ω.pts i).1 : Vec (Fin n))⟫_ℝ / c.σ| ≤ t
  jump : ∀ i (b : ℝ), |second O x ω.rerand i (ω.pts i) - b| ≤ d →
    trunc p (second O x ω.rerand i (ω.pts i) : UnitAddCircle) = trunc p (b : UnitAddCircle)

theorem tame_of_not_exc {d : ℝ} {ω : Choice O m} (ht : 1 ≤ t) (h : ¬Exc O p c x t d ω) : Tame p c x (n + t) t d ω := by
  simp only [Exc, PairExc, LongPt, not_exists, not_or, not_lt] at h
  have coord (y : O.Y × ℝ) (short : ‖c.σ⁻¹ • (y.1 : Vec (Fin n))‖ ^ 2 ≤ n + t) (small : |y.2 / c.χ| ≤ t) (l) :
      |O.pt c y l| ≤ n + t := by
    induction l using Fin.lastCases with
    | last =>
      simp only [Over.pt_apply, Conf.pointL_last]
      linarith
    | cast l =>
      have entry : |(y.1 : Vec (Fin n)) l / c.σ| ≤ ‖c.σ⁻¹ • (y.1 : Vec (Fin n))‖ := by
        simpa only [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div, Real.norm_eq_abs] using
          PiLp.norm_apply_le (c.σ⁻¹ • (y.1 : Vec (Fin n))) l
      simp only [Over.pt_apply, Conf.pointL_castSucc]
      exact entry.trans (le_of_sq_le_sq (short.trans (by nlinarith)) (by linarith))
  simp only [forall_and] at h
  obtain ⟨⟨noise, inner, jump⟩, short, short', noise'⟩ := h
  exact ⟨fun i l => ⟨coord _ (short i) (noise i) l, coord _ (short' i) (noise' i) l⟩, noise, inner,
    fun i _ near => (Common.trunc_eq_of_notMem_cellEdge (jump i) (Common.norm_coe_sub_le.trans near)).symm⟩

private theorem PointRel.close {y : QVec n × K} {w : O.Y × ℝ} (r : PointRel O ζ c.χ y w) (h : Near ζ σ χ u c x)
    (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 8) (i) : |re (expPoint σ χ y i) - O.pt c w i| ≤ 4 * ζ * (1 + |O.pt c w i|) := by
  induction i using Fin.lastCases with
  | last =>
    have pos' := h.χ_pos
    have pos := h.χ.pos pos'
    have ratio := h.χ.symm.abs_div_sub_one_le pos.ne' (by linarith)
    simp only [expPoint, Over.pt_apply, Conf.pointL_last, Fin.snoc_last, map_div₀]
    have noise : |(re y.2 - w.2) / re χ| ≤ 2 * ζ * (9 / 8) * (1 + |w.2 / c.χ|) := by
      rw [abs_div, abs_div, abs_of_pos pos, abs_of_pos pos', div_le_iff₀ pos, abs_sub_comm]
      calc _ ≤ 2 * ζ * c.χ * (1 + |w.2| / c.χ) := r.2
        _ ≤ 2 * ζ * (9 / 8 * re χ) * (1 + |w.2| / c.χ) := by
          gcongr
          exact (div_le_iff₀ pos).1 (by linarith [le_of_abs_le ratio])
        _ = _ := by ring
    have width : |w.2 / c.χ * (c.χ / re χ - 1)| ≤ |w.2 / c.χ| * ζ := by
      rw [abs_mul]
      gcongr
      linarith
    rw [show re y.2 / re χ - w.2 / c.χ = (re y.2 - w.2) / re χ + w.2 / c.χ * (c.χ / re χ - 1) by field_simp; ring]
    grw [abs_add_le, noise, width]
    nlinarith [abs_nonneg (w.2 / c.χ)]
  | cast i =>
    have pos' := h.σ_pos
    have pos := h.σ.pos pos'
    have coord : (y.1 i : ℝ) = (w.1 : Vec (Fin n)) i := congrArg (· i) r.1
    simp only [expPoint, Over.pt_apply, Conf.pointL_castSucc, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, map_mul,
      map_inv₀, toK, map_ratCast, coord]
    set a := (w.1 : Vec (Fin n)) i
    rw [show (re σ)⁻¹ * a - a / c.σ = a / c.σ * (c.σ / re σ - 1) by field_simp, abs_mul]
    nlinarith [h.σ.symm.abs_div_sub_one_le pos.ne' (by linarith), abs_nonneg (a / c.σ)]

/-- The products of two coordinates. -/
private theorem PointRel.mul_close {y : QVec n × K} {w : O.Y × ℝ} (r : PointRel O ζ c.χ y w) (h : Near ζ σ χ u c x)
    (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 8) (ht : 1 ≤ t) (b : ∀ i, |O.pt c w i| ≤ t) (i j) :
    |re (expPoint σ χ y i) * re (expPoint σ χ y j) - O.pt c w i * O.pt c w j| ≤ 24 * ζ * t ^ 2 ∧
      |O.pt c w i * O.pt c w j| ≤ t ^ 2 := by
  have near (l) : |re (expPoint σ χ y l) - O.pt c w l| ≤ 8 * ζ * t :=
    (r.close h h0 h1 l).trans (by nlinarith [b l])
  have big : |re (expPoint σ χ y j)| ≤ 2 * t := by
    nlinarith [abs_sub_abs_le_abs_sub (re (expPoint σ χ y j)) (O.pt c w j), near j, b j]
  refine ⟨((norm_mul_sub_mul_le (R := ℝ)) (near i) (near j) (b i) big).trans_eq (by ring), ?_⟩
  rw [abs_mul, sq]
  exact mul_le_mul (b i) (b j) (abs_nonneg _) (by linarith)

/-- A sum of `m` numbers of absolute value at most `a`. -/
theorem abs_sum_le_mul {f : Fin m → ℝ} {a : ℝ} (le : ∀ l, |f l| ≤ a) : |∑ l, f l| ≤ m * a := by
  simpa using (Finset.abs_sum_le_sum_abs f Finset.univ).trans (Finset.sum_le_card_nsmul _ _ _ fun l _ => le l)

theorem re_expScore (y : Points K n m) (i j) : re (expScore τ σ χ y i j) = re τ * ∑ l,
    (re (expPoint σ χ (y.1 l) i) * re (expPoint σ χ (y.1 l) j) -
      re (expPoint σ χ (y.2 l) i) * re (expPoint σ χ (y.2 l) j)) := by
  simp [expScore, scoreOf, Matrix.sum_apply, vecMulVec_apply]

/-- P02, proof of Proposition B.2: the rounding of the offset changes `⟨u, z⟩` by at most `2^(2 - p₁) χ |⟨ū, z/σ⟩|`. -/
theorem Near.abs_inner_sub_le (h : Near ζ σ χ u c x) (z : Vec (Fin n)) :
    |⟪vecK u, z⟫_ℝ - ⟪x, z⟫_ℝ| ≤ 2 * ζ * c.χ * |⟪c.u, z⟫_ℝ / c.σ| := by
  obtain ⟨κ, hκ, e⟩ := h.off
  rw [← inner_sub_left, e, Conf.offset, real_inner_smul_left, real_inner_smul_left,
    show κ * (c.χ / c.σ * ⟪c.u, z⟫_ℝ) = κ * c.χ * (⟪c.u, z⟫_ℝ / c.σ) by ring, abs_mul, abs_mul, abs_of_pos h.χ_pos]
  have pos := h.χ_pos
  gcongr

variable {y : Exp K n k m q} {ω : Choice O m} (hr : ExpRel O ζ c.χ y ω) (h : Near ζ σ χ u c x)
include hr h

theorem ExpRel.matRel (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 8) (ht : 1 ≤ t) (hτ : |re τ - 2 * π| ≤ 4 * ζ)
    (b : ∀ l i, |O.pt c (ω.pts l) i| ≤ t ∧ |O.pt c (ω.pts' l) i| ≤ t) :
    MatRel (400 * m * ζ * t ^ 2) (14 * m * t ^ 2) (expScore τ σ χ y.1) (score O c ω.1) := fun i j => by
  have fst (l) := (hr.fst l).mul_close h h0 h1 ht (fun a => (b l a).1) i j
  have snd (l) := (hr.snd l).mul_close h h0 h1 ht (fun a => (b l a).2) i j
  have bound := abs_sum_le_mul fun l => (abs_sub _ _).trans (add_le_add (fst l).2 (snd l).2)
  have diff := abs_sum_le_mul fun l => (abs_sub _ _).trans (add_le_add (fst l).1 (snd l).1)
  simp only [sub_sub_sub_comm (re _ * re _) (O.pt c _ _ * _),
    Finset.sum_sub_distrib (f := fun l => re _ * re _ - re _ * re _)] at diff
  have mt : 0 ≤ m * t ^ 2 := by positivity
  have seven : |re τ| ≤ 7 := by linarith [abs_sub_abs_le_abs_sub (re τ) (2 * π), abs_of_pos two_pi_pos, pi_lt_d2]
  rw [score_apply, ← Finset.sum_sub_distrib, re_expScore, mul_comm (re τ), mul_comm (2 * π)]
  constructor
  · exact ((norm_mul_sub_mul_le (R := ℝ)) diff hτ bound seven).trans (by nlinarith [mul_nonneg h0 mt])
  · rw [abs_mul, abs_of_pos two_pi_pos]
    exact (mul_le_mul bound (by linarith [pi_lt_d2] : 2 * π ≤ 7) two_pi_pos.le (by positivity)).trans_eq (by ring)

variable [FloorRing K] [NeZero q] {lab : QVec n → Fin O.k' → ZMod q}
  (hlab : ∀ z (h : toSpace z ∈ O.Y), lab z = O.lab ⟨_, h⟩)
include hlab

/-- The queries agree if no discontinuity of the truncation separates the exact pairs from the rounded ones. -/
theorem ExpRel.query_eq (jump : ∀ i (b : ℝ), |second O x ω.rerand i (ω.pts i) - b| ≤ 2 * ζ * c.χ *
      (|⟪c.u, ((ω.pts i).1 : Vec (Fin n))⟫_ℝ / c.σ| + (1 + |(ω.pts i).2| / c.χ)) →
      trunc p (second O x ω.rerand i (ω.pts i) : UnitAddCircle) = trunc p (b : UnitAddCircle)) :
    expQuery lab p u y.1.1 y.2.2 = idQuery O p x ω.pts ω.rerand := by
  have hl (i) : lab (y.1.1 i).1 = O.lab (ω.pts i).1 := by
    rw [hlab _ ((hr.fst i).1 ▸ (ω.pts i).1.2)]
    exact congrArg _ (Subtype.ext (hr.fst i).1)
  have secret : y.2.2.2 = ω.2.2.2 := congrArg (·.2) hr.rerand
  simp only [expQuery, idQuery, truncAll, Over.pair, hl, Rerand.extend_congr hr.rerand, secret]
  congr 1 with i
  have inner : re (u ⬝ᵥ toK (y.1.1 i).1) = ⟪vecK u, ((ω.pts i).1 : Vec (Fin n))⟫_ℝ := by
    rw [← inner_vecK, vecK_toK, (hr.fst i).1]
  have offset := abs_le.1 (h.abs_inner_sub_le (ω.pts i).1)
  have noise := abs_le.1 (hr.fst i).2
  have same := jump i (⟪vecK u, ((ω.pts i).1 : Vec (Fin n))⟫_ℝ + re (y.1.1 i).2 +
    ((extend (O.lab (ω.pts i).1) (ω.rerand.1 i) ⬝ᵥ ω.rerand.2).val : ℝ) / q)
    (abs_le.2 ⟨by unfold second; linarith, by unfold second; linarith⟩)
  rw [← floor_re]
  simp only [rerandBy, Common.shiftPair, ZMod.toAddCircle_apply, ← AddCircle.coe_add, map_mul, map_pow, map_add,
    map_div₀, map_natCast, map_ofNat, inner]
  rw [← Common.trunc_coe, ← same, second, add_right_comm]

/-- Outside the exceptional event the queries agree and the score matrices are close. -/
theorem ExpRel.close (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 8) {s : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hτ : |re τ - 2 * π| ≤ 4 * ζ) {d : ℝ} (hd : 6 * ζ * c.χ * s ≤ d) (good : Tame p c x t s d ω) :
    expQuery lab p u y.1.1 y.2.2 = idQuery O p x ω.pts ω.rerand ∧
      MatRel (400 * m * ζ * t ^ 2) (14 * m * t ^ 2) (expScore τ σ χ y.1) (score O c ω.1) := by
  have χ_pos := h.χ_pos
  refine ⟨hr.query_eq h hlab fun i b le => good.jump i b (le.trans (le_trans ?_ hd)),
    hr.matRel h h0 h1 ht hτ good.coord⟩
  have noise : |(ω.pts i).2| / c.χ ≤ s := by simpa [abs_div, abs_of_pos χ_pos] using good.noise i
  calc _ ≤ 2 * ζ * c.χ * (s + (s + s)) := by gcongr; exact good.inner i
    _ = _ := by ring

theorem ExpRel.exact (h0 : ζ = 0) (hτ : re τ = 2 * π) :
    expQuery lab p u y.1.1 y.2.2 = idQuery O p x ω.pts ω.rerand ∧ (expScore τ σ χ y.1).map re = score O c ω.1 := by
  subst h0
  have point {y : QVec n × K} {w} (r : PointRel O 0 c.χ y w) (i) : re (expPoint σ χ y i) = O.pt c w i := by
    simpa [sub_eq_zero] using r.close h le_rfl (by norm_num) i
  refine ⟨hr.query_eq h hlab fun i b le => ?_, Matrix.ext fun i j => ?_⟩
  · rw [show second O x ω.rerand i (ω.pts i) = b by simpa [sub_eq_zero] using le]
  · simp only [map_apply, re_expScore, score_apply, hτ, point (hr.fst _), point (hr.snd _), Finset.sum_sub_distrib]

end

/-! ## The number of digits -/

/-- The probability, per vector, that the coupling with the idealized experiments fails. -/
@[expose] noncomputable def vecError (n p j : ℕ) (W η : ℝ) : ℝ :=
  4 * n * η + 2 * η + (2 ^ (p + 8) * j * (1 + W ^ 2) + 2) * 2⁻¹ ^ j

/-- `p₁ = j` is sufficiently large: `2^(j/16)` bounds `j` and the parameters. -/
structure Digits (p : ℕ) (W η : ℝ) (j : ℕ) : Prop where
  W_ge : 10 ^ 6 ≤ W
  η_le : η ≤ 2⁻¹ ^ j
  big : (2 ^ p * W) ^ 96 ≤ 2 ^ j
  le : j ^ 16 ≤ 2 ^ j
  pos : 1 ≤ j

theorem exists_digits {p : ℕ} {W η : ℝ} (hW : 10 ^ 6 ≤ W) (hη : η * (2 ^ p * W) ^ 256 ≤ 1) :
    ∃ j, Digits p W η j := by
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near (x := (2 ^ p * W) ^ 256) (by logs) one_lt_two
  have large : 1000 ≤ j := by logs
  exact ⟨j, hW, by logs, by logs, by logs, by omega⟩

namespace Digits

variable {p j : ℕ} {W η : ℝ} (h : Digits p W η j)
include h

theorem sqrt_le : √(2⁻¹ ^ j) ≤ 1 / 64 := by logs [h.W_ge, h.big]

theorem η_small : η ≤ 1 / 64 := h.η_le.trans (by logs [h.W_ge, h.big])

variable {n m N : ℕ} (hn : n + 1 ≤ W)
include hn

private theorem add_le : n + j ≤ 2 * W * j := by logs [h.W_ge, h.pos]

theorem entry_le (hm : m ≤ W) : 400 * m * (2 * η) * (n + j) ^ 2 ≤ √(2⁻¹ ^ j) / (n + 1) := by
  grw [h.η_le, h.add_le hn]
  logs [h.W_ge, h.big, h.le]

theorem stat_le (hm : m ≤ W) {e : ℝ} (he : 1 ≤ e * W ^ 2) : W ^ 2 * (14 * m * (n + j) ^ 2) * √(2⁻¹ ^ j) ≤ 0.05 * e := by
  have e_pos : 0 < e := pos_of_mul_pos_left (one_pos.trans_le he) (sq_nonneg W)
  grw [h.add_le hn]
  logs [h.W_ge, h.big, h.le]

/-- The coupling fails with probability at most `2^(-j/2)`; the term `N η` is the contribution of the factors. -/
theorem batchError_le {L : ℕ} (hL : N + L ≤ W ^ 20) : N * η + L * vecError n p j W η ≤ √(2⁻¹ ^ j) := by
  have vec : vecError n p j W η ≤ (2 ^ p * W) ^ 4 * j * 2⁻¹ ^ j := by
    grw [vecError, h.η_le]
    logs [h.W_ge, h.pos, (n : ℝ) ≤ W]
  grw [vec, h.η_le]
  logs [h.W_ge, h.big, h.le, h.pos, (N : ℝ) ≤ W ^ 20, (L : ℝ) ≤ W ^ 20]

end Digits

/-! ## The random choices -/

variable {K : Type} [Field K] [LinearOrder K] [Emb K] {S : Interface} {n k m q p : ℕ} {X : Submodule ℤ (Vec (Fin n))}
  {O : Over X k q} {T : Test k m q p} {E : Fn S} {ans : AllowedAnswers S} {samp : K → Alg S (QVec n)}
  {law : K → PMF (QVec n)} {I : Set ℝ} {N c t : ℕ}

open Classical in
/-- A vector as an element of `Y`. -/
private noncomputable def toY (Y : Submodule ℤ (Vec (Fin n))) (v : Vec (Fin n)) : Y := if h : v ∈ Y then ⟨v, h⟩ else 0

/-- The law of the outputs of the sampler, on `Y`. -/
private noncomputable abbrev sampled (Y : Submodule ℤ (Vec (Fin n))) (law : K → PMF (QVec n)) (σ : K) : PMF Y :=
  (law σ).map (toY Y ∘ toSpace)

/-- The vectors of a batch: the sampler, and the rounding of the widths. -/
private theorem tv_vectors {ι : Type} [Fintype ι] (acc : Accurate O.Y law I (Fintype.card ι)) {σ : ι → K}
    (hI : ∀ i, re (σ i) ∈ I) {s : ι → ℝ} (pos : ∀ i, 0 < s i) {ζ : ℝ} (hr : ∀ i, LogNear (ζ / 2) (re (σ i)) (s i)) :
    (Measure.pi fun i => (sampled O.Y law (σ i)).toMeasure).totalVariation
      (Measure.pi fun i => (latticeGaussian O.Y (s i) 0).toMeasure) ≤
      1 / 16 + Fintype.card ι * (2 * n * ζ) := by
  let a (i) := sampled O.Y law (σ i)
  have sampler : (PMF.pi a).totalVariation (PMF.pi fun i => latticeGaussian O.Y (re (σ i)) 0) ≤ 1 / 16 := by
    let e := (Fintype.equivFin ι).symm
    have back (r : ℝ) : (cosetLaw O.Y r 0).map (toY O.Y) = latticeGaussian O.Y r 0 := by
      rw [cosetLaw_zero, PMF.map_comp]
      exact (congrArg (PMF.map · _) (funext fun y : O.Y => by simp [toY])).trans (PMF.map_id _)
    have listed := (PMF.tv_map_le _ _ fun x i => toY O.Y (x i)).trans (acc (σ ∘ e) fun _ => hI _)
    rw [PMF.map_pi _ fun _ => toY O.Y, PMF.map_pi _ fun _ => toY O.Y] at listed
    rw [← PMF.tv_map_of_injective _ _ (g := (· ∘ e)) e.surjective.injective_comp_right]
    simp only [Function.comp_def, PMF.map_pi_injective _ e.injective]
    simpa only [back, PMF.map_comp] using! listed
  have widths :
      (PMF.pi fun i => latticeGaussian O.Y (re (σ i)) 0).totalVariation (PMF.pi fun i => latticeGaussian O.Y (s i) 0) ≤
      Fintype.card ι * (2 * n * ζ) := by
    refine (PMF.tv_pi_le ..).trans ((Finset.sum_le_card_nsmul _ _ (2 * n * ζ) fun i _ => ?_).trans_eq (by simp))
    have width_pos := (hr i).pos (pos i)
    grw [← PMF.tv_map_of_injective _ _ Subtype.val_injective, ← cosetLaw_zero, ← cosetLaw_zero,
      tv_cosetLaw_width_le O.isLat width_pos (pos i), O.isLat.rk_le_fin, (hr i).symm.abs_log_div_le width_pos.ne',
      half_le_self (by linarith [(hr i).exponent_nonneg])]
  rw [← PMF.toMeasure_pi, ← PMF.toMeasure_pi, PMF.tv_toMeasure]
  exact (PMF.tv_triangle ..).trans (add_le_add sampler widths)

/-- Further independent variables with the same laws do not increase the distance. -/
private theorem tv_pi_prod_le {ι α β : Type} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β] (μ ν : ι → Measure α)
    (κ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (κ i)] :
    (Measure.pi fun i => (μ i).prod (κ i)).totalVariation (Measure.pi fun i => (ν i).prod (κ i)) ≤
      (Measure.pi μ).totalVariation (Measure.pi ν) := by
  rw [← (measurePreserving_zip μ κ).map_eq, ← (measurePreserving_zip ν κ).map_eq]
  simpa using (Measure.tv_map_le _ _ (measurePreserving_zip μ κ).measurable).trans
    (Measure.tv_prod_le _ (Measure.pi ν) (Measure.pi κ) (Measure.pi κ))

variable [NeZero q] {D : Draws S K k m q p} {η : ℝ} {lab : QVec n → Fin O.k' → ZMod q} {τ : K}

variable (m) in
/-- The choices of an idealized experiment whose vectors have the law `a`, and the number that decides the run. -/
private noncomputable def trialLaw (a : PMF O.Y) (χ : ℝ) : Measure (Choice O m × ℝ) :=
  (((Measure.pi fun _ => a.toMeasure.prod (gaussianMeasure ℝ χ)).prod (Measure.pi fun _ => a.toMeasure.prod
    (gaussianMeasure ℝ χ))).prod (rerandLaw k m q)).prod (volume.restrict (Set.Icc 0 1))

private instance (a : PMF O.Y) (χ : ℝ) : IsProbabilityMeasure (trialLaw m a χ) := by unfold trialLaw; infer_instance

private theorem tv_trialLaw {ι : Type} [Fintype ι] (a b : ι → PMF O.Y) (χ : ι → ℝ) :
    (Measure.pi fun i => trialLaw m (a i) (χ i)).totalVariation (Measure.pi fun i => trialLaw m (b i) (χ i)) ≤
      (Measure.pi fun j : ι × Fin 2 × Fin m => (a j.1).toMeasure).totalVariation
        (Measure.pi fun j => (b j.1).toMeasure) := by
  have halves (a : ι → PMF O.Y) :=
    measurePreserving_halves (ι := Fin m) fun i => (a i).toMeasure.prod (gaussianMeasure ℝ (χ i))
  refine (tv_pi_prod_le ..).trans ((tv_pi_prod_le ..).trans ?_)
  rw [← (halves a).map_eq, ← (halves b).map_eq]
  exact (Measure.tv_map_le _ _ (halves a).measurable).trans (tv_pi_prod_le ..)

theorem Draws.Good.lifts_coins {k' : ℕ} (hD : D.Good k' E ans T η) {α : Type} (a : α) :
    Lifts ((D.bit.bind fun b => D.rerand.bind fun r => .pure (a, b, r)).wp E 0) (rerandLaw k m q)
      (fun y w => y.1 = a ∧ y.2.1 = w.1 ∧ y.2.2.read k' = w.2.read k') (2 * η) := by
  obtain ⟨μ, hμ, near⟩ := hD.rerand
  obtain ⟨ν, hν, tv'⟩ := hD.bit
  have η_nonneg : 0 ≤ 0 + η := by linarith [(ν.tv_nonneg _).trans tv']
  have rerand := hμ.lifts near.lifts
  have bit : Lifts (D.bit.wp E 0) (uniformLaw _).toMeasure Eq (0 + η) :=
    hν.lifts (.pmf_of_tv (by simpa only [PMF.map_id] using! Lifts.toMeasure (uniformLaw _) id) le_rfl tv')
  refine (bit.bind hD.upper η_nonneg (by linarith) fun b b' e =>
    rerand.map _ fun r r' e' => ⟨rfl, e, e'⟩).le (by linarith)

omit [Emb K] [NeZero q] in
/-- The bit of an experiment may be drawn before the run. -/
theorem wp_experiment [FloorRing K] (hE : Upper E ans) {μ ν} (bit : Law E D.bit μ) (rerand : Law E D.rerand ν)
    (run : ∀ y, Law E (D.run y) (T.law y)) {k' : ℕ} {lab : QVec n → Fin k' → ZMod q} (σ χ : K) (u : Fin n → K) (g) :
    (experiment D samp lab τ σ χ u).wp E 0 g = (drawExp D samp σ χ).wp E 0 fun x =>
      (D.run (expQuery lab p u x.1.1 x.2.2)).wp E 0 fun a =>
        g (if a || x.2.1 then some (expScore τ σ χ x.1) else none) := by
  simp only [experiment, drawExp, wp_bind, wp_pure]
  refine congrArg _ (funext fun y => le_antisymm ?_ ?_)
  · exact (wp_mono hE.good fun _ _ => hE.wp_swap bit _).trans (hE.wp_swap bit _)
  · exact (hE.wp_swap rerand _).trans (wp_mono hE.good fun _ _ => hE.wp_swap (run _) _)

/-- The queries are the same, so that the outputs of the test agree, and the score matrices are related by `R`. -/
structure Agree [FloorRing K] (lab : QVec n → Fin O.k' → ZMod q) (τ : K) (p : ℕ) (σ χ : K) (u : Fin n → K) (c : Conf n)
    (x : Vec (Fin n)) (R : KMat K n → EMat n → Prop) (y : Exp K n k m q) (ω : Choice O m) : Prop where
  query : expQuery lab p u y.1.1 y.2.2 = idQuery O p x ω.pts ω.rerand
  score : R (expScore τ σ χ y.1) (score O c ω.1)

variable [FloorRing K] {R : KMat K n → EMat n → Prop} (hD : D.Good O.k' E ans T η) (hs : IsSampler E ans O.Y samp law)
  (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2)
include hD hs h0

section
variable {σ χ : K} {u : Fin n → K} {c : Conf n} {x : Vec (Fin n)} (near : Near (2 * η) σ χ u c x)
  {Good : Choice O m → Prop} (agree : ∀ y ω, ExpRel O (2 * η) c.χ y ω → Good ω → Agree lab τ p σ χ u c x R y ω)
include h1 near agree

/-- An experiment is coupled with an idealized one; the answer of the test is read off from a uniform number. -/
private theorem lifts_experiment :
    Lifts ((experiment D samp lab τ σ χ u).wp E 0) (trialLaw m (sampled O.Y law σ) c.χ)
      (fun o w => Good w.1 → o.isSome = idAcc O T x w ∧ ∀ A ∈ o, R A (score O c w.1.1)) ((2 * m + 2) * η) := by
  have hE := hD.upper
  obtain ⟨_, rerand, -⟩ := hD.rerand
  obtain ⟨_, bit, -⟩ := hD.bit
  have vector : Lifts ((samp σ).wp E 0) (sampled O.Y law σ).toMeasure (fun z y => toSpace z = y) 0 :=
    (((hs.law _).lifts (.toMeasure _ _)).and_sure hE (hs.mem _)).mono (by rintro z _ ⟨rfl, h⟩; simp [toY, h]) le_rfl
  have point := vector.bind hE le_rfl h0 (Q := PointRel O (2 * η) c.χ) fun z y hz =>
    (lifts_noise (hD.noise _ (re_pos.1 (near.χ.pos near.χ_pos))) (near.χ.mono (by linarith)) near.χ_pos h1).map
      (z, ·) fun e e' he => ⟨hz, he⟩
  have : IsProbabilityMeasure
      (Measure.pi fun _ : Fin m => (sampled O.Y law σ).toMeasure.prod (gaussianMeasure ℝ c.χ)) := inferInstance
  have family := Lifts.tab hE (δ := 0 + η) (by positivity) fun _ : Fin m => point
  have points := family.bind hE (δ' := Fintype.card (Fin m) * (0 + η)) (by positivity) (by positivity)
    (Q := fun (y : Points K n m) (w : (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ)) =>
      (∀ i, PointRel O (2 * η) c.χ (y.1 i) (w.1 i)) ∧ ∀ i, PointRel O (2 * η) c.χ (y.2 i) (w.2 i))
    fun g w hg => family.map (g, ·) fun _ _ hg' => ⟨hg, hg'⟩
  have choices := points.bind hE (δ' := 2 * η) (by positivity) (by positivity) (Q := ExpRel O (2 * η) c.χ) fun y w hy =>
    (hD.lifts_coins y).mono (by rintro _ r ⟨rfl, bit, rerand⟩; exact ⟨hy.1, hy.2, bit, rerand⟩) le_rfl
  rw [funext (wp_experiment hE bit rerand hD.run σ χ u)]
  refine (choices.comp_prod (fun y f hf => hE.sub _ fun _ => hf _) (by positivity) le_rfl fun y ω rel => ?_).le ?_
  · refine ((hD.run _).lifts (.coin _)).comap _ ?_
    rintro _ U rfl good
    obtain ⟨query, score⟩ := agree y ω rel good
    rw [T.real_law, idAcc, ← query, Choice.bit, ← rel.bit]
    clear choices points family point vector agree
    split <;> simp_all
  · simp only [Fintype.card_fin]
    linarith

/-- Rejection sampling. -/
private theorem lifts_acceptedScore [Enc K] (R0 : R 0 0) (t : ℕ) :
    Lifts ((acceptedScore D samp lab τ t σ χ u).wp E 0) (Measure.pi fun _ => trialLaw m (sampled O.Y law σ) c.χ)
      (fun A w => (∀ i, Good (w i).1) → R A (firstScore O T c x (t := t) w)) (t * ((2 * m + 2) * η)) := by
  have hE := hD.upper
  induction t with
  | zero =>
    rw [show (acceptedScore D samp lab τ 0 σ χ u).wp E 0 = (· 0) from funext fun _ => hE.wp_tries_zero ..]
    exact .const (.of_forall fun _ _ => R0)
  | succ t ih =>
    let next (o : Option (KMat K n)) := o.elim (acceptedScore D samp lab τ t σ χ u) .pure
    have step : (acceptedScore D samp lab τ (t + 1) σ χ u).wp E 0 =
        ((experiment D samp lab τ σ χ u).bind next).wp E 0 := funext fun f =>
      (hE.wp_tries_succ ..).trans (congrArg _ (funext fun o => by cases o <;> rfl))
    rw [step]
    refine .map_right (hψ := measurePreserving_cons fun _ => trialLaw m (sampled O.Y law σ) c.χ)
      (hQ := fun _ _ => id) <|
      ((lifts_experiment hD hs h0 h1 near agree).bind hE (by positivity) (δ' := t * ((2 * m + 2) * η))
        (by positivity) ?_).le (le_of_eq (by push_cast; ring))
    rintro (_ | A) w first
    · refine ih.mono (fun A ws rest good => ?_) le_rfl
      have rejects : idAcc O T x w = false := (first (good 0)).1.symm
      simpa [firstScore, firstBy, rejects] using! rest fun i => good i.succ
    · refine .pure fun ws good => ?_
      obtain ⟨accepts, rel⟩ := first (good 0)
      simpa [firstScore, firstBy, ← accepts] using rel A rfl

end

/-! ## The score matrices of a batch -/

variable {F : Fam K n} {φ : Fin N → K} {C : Fin N → Conf n} {x : Fin N → Vec (Fin n)}
  (acc : Accurate O.Y law I (vecCount m N c t)) (hm : 1 ≤ m) (hI : ∀ j, re (φ j * F.σ₀) ∈ I)
  (near : ∀ j, Near (2 * η) (φ j * F.σ₀) (F.χ (φ j)) (F.offset (φ j)) (C j) (x j))
  (hx : ∀ j, outcomeLaw O T (C j) (x j) = outcomeLaw O T (C j) (C j).offset) (ht : Nat.clog 2 (32 * (N * c)) ≤ t)
include acc hm hI near hx ht

variable (D samp lab τ c t F φ) in
/-- The score matrices of the copies with the factors `φ`. -/
abbrev runCopies [Enc K] : Alg S (List (List (KMat K n))) :=
  mapA (List.ofFn φ) fun φ => rep c (acceptedScore D samp lab τ t (φ * F.σ₀) (F.χ φ) (F.offset φ))

/-- The score matrices are related by `R`, one by one. -/
@[expose] def ScoresRel (R : KMat K n → EMat n → Prop) (l : List (List (KMat K n))) (Ξ : Fin N → Fin c → EMat n) :
    Prop :=
  ∃ Ξ' : Fin N → Fin c → KMat K n, l = List.ofFn (fun j => List.ofFn (Ξ' j)) ∧ ∀ j s, R (Ξ' j s) (Ξ j s)

section
variable (R0 : R 0 0) {Good : Fin N → Choice O m → Prop} (agree : ∀ j y ω, ExpRel O (2 * η) (C j).χ y ω → Good j ω →
  Agree lab τ p (φ j * F.σ₀) (F.χ (φ j)) (F.offset (φ j)) (C j) (x j) R y ω)
include h1 R0 agree

omit acc hm hI hx ht in
/-- The experiments of a batch are coupled with idealized ones whose vectors have the laws of the sampler. -/
private theorem lifts_trials [Enc K] : Lifts ((runCopies samp c t D lab τ F φ).wp E 0)
    (Measure.pi fun i : (Fin N × Fin c) × Fin t => trialLaw m (sampled O.Y law (φ i.1.1 * F.σ₀)) (C i.1.1).χ)
    (fun l w => (∀ i, Good i.1.1 (w i).1) → ScoresRel R l fun j s => firstScore O T (C j) (x j) fun i => w ((j, s), i))
    (N * (c * (t * ((2 * m + 2) * η)))) := by
  let ρ (j) : Measure (Choice O m × ℝ) := trialLaw m (sampled O.Y law (φ j * F.σ₀)) (C j).χ
  have row (j) := Lifts.mapA (x := fun _ : Fin c => ()) hD.upper (δ := t * ((2 * m + 2) * η)) (by positivity)
    (k := fun _ => acceptedScore D samp lab τ t (φ j * F.σ₀) (F.χ (φ j)) (F.offset (φ j))) fun _ =>
    lifts_acceptedScore hD hs h0 h1 (near j) (agree j) R0 t
  simp only [List.ofFn_const] at row
  have rows := Lifts.mapA (x := φ) hD.upper (by positivity)
    (k := fun φ => rep c (acceptedScore D samp lab τ t (φ * F.σ₀) (F.χ φ) (F.offset φ))) row
  refine rows.map_right ((measurePreserving_uncurry fun i : Fin N × Fin c => ρ i.1).comp
    (measurePreserving_uncurry fun j => Measure.pi fun _ : Fin t => ρ j)) ?_
  rintro _ w ⟨l, rfl, hl⟩ good
  choose Ξ' rows entries using hl
  exact ⟨Ξ', by simp only [← rows], fun j s => entries j s fun i => good ((j, s), i)⟩

omit hD hs h0 h1 near acc hm hI R0 agree [FloorRing K] in
/-- Rejection sampling changes the law of the score matrices of a batch by at most `1/32`. -/
private theorem tv_firstScore : (Measure.pi fun i : Fin N × Fin c =>
    (Measure.pi fun _ => trialLaw m (latticeGaussian O.Y (C i.1).σ 0) (C i.1).χ).map
      (firstScore O T (C i.1) (x i.1) (t := t))).totalVariation
      (Measure.pi fun i => accLaw O T (C i.1)) ≤ 1 / 32 := by
  have one (i : Fin N × Fin c) := tv_map_firstScore O T (hx i.1) t
  refine (Measure.tv_pi_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => one i).trans ?_)
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] using (rejected_le O T ht).2

/-- The score matrices of a batch and those of independent experiments conditioned on acceptance, if the experiments
agree with idealized ones outside events of probability `β` per vector. -/
private theorem lifts_scores [Enc K] {β : ℝ} (β0 : 0 ≤ β)
    (exc : ∀ j, choiceLaw O m (C j) {ω | ¬Good j ω} ≤ .ofReal (2 * m * β)) :
    Lifts ((runCopies samp c t D lab τ F φ).wp E 0) (Measure.pi fun j => Measure.pi fun _ : Fin c => accLaw O T (C j))
      (ScoresRel R) (1 / 16 + vecCount m N c t * (4 * n * η + 2 * η + β) + 1 / 32) := by
  let ideal (j) : Measure (Choice O m × ℝ) := trialLaw m (latticeGaussian O.Y (C j).σ 0) (C j).χ
  have card : Fintype.card (((Fin N × Fin c) × Fin t) × Fin 2 × Fin m) = vecCount m N c t := by simp [vecCount]
  have vectors := tv_vectors (card ▸ acc) (σ := fun i => φ i.1.1.1 * F.σ₀) (fun _ => hI _) (fun _ => (near _).σ_pos)
    fun _ => (near _).σ
  have trials := tv_trialLaw (m := m) (fun i : (Fin N × Fin c) × Fin t => sampled O.Y law (φ i.1.1 * F.σ₀))
    (fun i => latticeGaussian O.Y (C i.1.1).σ 0) fun i => (C i.1.1).χ
  have rare (j) : ideal j {w | ¬Good j w.1} ≤ .ofReal (2 * m * β) :=
    ((measurePreserving_fst (μ := choiceLaw O m (C j))).measure_preimage_le _).trans (exc j)
  have tame := ((lifts_trials hD hs h0 h1 near R0 agree).of_tv (by positivity) (trials.trans vectors)).except_pi
    (by positivity) (by positivity) fun i => rare i.1.1
  have first (i : Fin N × Fin c) :=
    (measurable_firstScore O T (c := C i.1) (x := x i.1) (t := t)).measurePreserving (Measure.pi fun _ => ideal i.1)
  have groups := tame.map_right (measurePreserving_curry fun i : Fin N × Fin c => ideal i.1)
    (Q := fun l w => ScoresRel R l fun j s => firstScore O T (C j) (x j) (w (j, s))) fun l w h =>
      h.1 fun i => not_not.1 (h.2 i)
  have scores := groups.map_right (measurePreserving_pi _ _ first) (Q := fun l Ξ => ScoresRel R l fun j s => Ξ (j, s))
    fun _ _ => id
  refine ((scores.of_tv (by positivity) (tv_firstScore hx ht)).map_right
    (measurePreserving_curry fun j => accLaw O T (C j)) fun _ _ => id).le ?_
  simp only [card, vecCount, Fintype.card_prod, Fintype.card_fin]
  push_cast
  nlinarith [show (0 : ℝ) ≤ N * c * t * η by positivity, show (1 : ℝ) ≤ m from mod_cast hm]

end

variable (hlab : ∀ z (h : toSpace z ∈ O.Y), lab z = O.lab ⟨_, h⟩)
include hlab

/-- For exact choices the score matrices are equal; the sampler contributes `1/16`, the rejection sampling `1/32`. -/
theorem lifts_scores_exact [Enc K] (exact : η = 0) (hτ : re τ = 2 * π) :
    Lifts ((runCopies samp c t D lab τ F φ).wp E 0) (Measure.pi fun j => Measure.pi fun _ : Fin c => accLaw O T (C j))
      (ScoresRel (·.map re = ·)) (1 / 16 + 1 / 32) :=
  (lifts_scores hD hs h0 (by norm_num [exact]) acc hm hI near hx ht (by ext; simp) (Good := ⊤) (fun j _ _ rel _ =>
    have ⟨query, score⟩ := rel.exact (p := p) (near j) hlab (by simp [exact]) hτ
    ⟨query, score⟩) le_rfl (by simp)).le (by simp [exact])

/-- P02, proof of Proposition B.2: the outputs of the test agree and the score matrices differ by at most `2^(-j/2)`
(each entry by `2^(-j/2)/(n + 1)`), except with the probability of `Digits.batchError_le`; the sampler contributes
`1/16`, the rejection sampling `1/32`. -/
theorem lifts_scores_near [Enc K] {W : ℝ} {j : ℕ} (hj : Digits p W η j) (hn : n + 1 ≤ W) (hm' : m ≤ W)
    (hχ : ∀ j, (C j).χ ≤ W ^ 2) (hτ : |re τ - 2 * π| ≤ 4 * (2 * η)) :
    Lifts ((runCopies samp c t D lab τ F φ).wp E 0) (Measure.pi fun j => Measure.pi fun _ : Fin c => accLaw O T (C j))
      (ScoresRel (MatRel (√(2⁻¹ ^ j) / (n + 1)) (14 * m * (n + j) ^ 2)))
      (1 / 16 + vecCount m N c t * vecError n p j W η + 1 / 32) := by
  have j_ge : (1 : ℝ) ≤ j := mod_cast hj.pos
  have η_le := hj.η_small
  set β : ℝ := (2 ^ (p + 8) * j * (1 + W ^ 2) + 2) * 2⁻¹ ^ j with hβ
  have exc (i : Fin N) : choiceLaw O m (C i)
      {ω | Exc O p (C i) (x i) j (12 * 2⁻¹ ^ j * (C i).χ * j) ω} ≤ .ofReal (2 * m * β) := by
    have χ_pos := (near i).χ_pos
    refine (ofReal_measureReal ..).ge.trans (ENNReal.ofReal_le_ofReal ?_)
    grw [choice_exc_le O χ_pos (near _).σ_pos hj.pos (near _).dir, hχ]
    calc _ = m * ((2 ^ (p + 8) * j * (1 + W ^ 2) + 3) * 2⁻¹ ^ j) := by ring
      _ ≤ m * ((2 * (2 ^ (p + 8) * j * (1 + W ^ 2) + 2)) * 2⁻¹ ^ j) := by
          gcongr
          linarith [show (0 : ℝ) ≤ 2 ^ (p + 8) * j * (1 + W ^ 2) by positivity]
      _ = _ := by ring
  refine lifts_scores hD hs h0 (by linarith) acc hm hI near hx ht
    (fun _ _ => ⟨by simpa using by positivity, by simpa using by positivity⟩)
    (Good := fun i ω => ¬Exc O p (C i) (x i) j (12 * 2⁻¹ ^ j * (C i).χ * j) ω) (fun i y ω rel tame => ?_)
    (by positivity) (by simpa only [not_not] using exc)
  have gap : 6 * (2 * η) * (C i).χ * j ≤ 12 * 2⁻¹ ^ j * (C i).χ * j := by
    have χ_pos := (near i).χ_pos
    gcongr ?_ * _ * _
    linarith [hj.η_le]
  obtain ⟨query, score⟩ := rel.close (near i) hlab (by positivity) (by linarith) j_ge
    (le_add_of_nonneg_of_le n.cast_nonneg j_ge) hτ gap (tame_of_not_exc j_ge tame)
  exact ⟨query, fun a b => ⟨(score a b).1.trans (hj.entry_le hn hm'), (score a b).2⟩⟩

end QL.P02
