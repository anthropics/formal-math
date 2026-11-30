/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Finite.Versions
import QL.P03.Quotient.Frame
import QL.P03.ExtrapolateWeights
import QL.Data.Arith.Digits
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Rat.Plane
import QL.LinAlg.Form.Rational
public import QL.Text.Alg.Ask.Task

/-! # Paper 3, Proposition 11.4: estimation of gradients and of extrapolated central differences

Both algorithms are one text whose calls ask for an estimate of the expectation of the value of a finite-precision
version (`meanSig`); the calls are answered by runs (`meanC`) or by amplitude estimation
(`QL/P03/Decoding/Quantum.lean`). -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open QL.Common P02 Matrix Real Alg
open scoped ENNReal

section Statements

variable {n p : ℕ}

/-- What holds of every estimate. -/
@[expose] def MeanOk (ε ε' y : ℚ) : Prop := |y| ≤ 2 ∧ y.den ≤ max (copies ε ε') (2 ^ (lgT ε + 4))

/-- The estimate is within `ε₀/2` of `E Z`, except with probability `ε₀'`. -/
@[expose] def meanTask (p : ℕ) (D : Grid p n → PMF Bool) : Task (meanSig n) where
  Valid q := Errs q.2.1 q.2.2
  Ok q y := MeanOk q.2.1 q.2.2 y
  Good q y := |(y : ℝ) - signMean (valueLaw D (q.1.finite p).run)| ≤ q.2.1 / 2
  eps q := q.2.2

/-- The answers, for every distinguisher. -/
@[expose] def meanAns : AllowedAnswers (meanSig n) := fun q y => Errs q.2.1 q.2.2 → MeanOk q.2.1 q.2.2 y

/-- The number of runs of `𝒟` with which a call is answered. -/
@[expose] def runsOf (q : (meanSig n).Query) : ℕ := copies q.2.1 q.2.2

/-- A bound for the number of coherent calls to `𝒟` with which a call is answered. -/
@[expose] noncomputable def callsOf (q : (meanSig n).Query) : ℕ := 2 * reps q.2.2 * 2 ^ lgT q.2.1

/-- The same if the call is answered with the accuracy `ε₀`. -/
@[expose] noncomputable def callsAt (ε₀ : ℚ) (q : (meanSig n).Query) : ℕ := callsOf (q.1, ε₀, q.2.2)

/-- No mean is asked for with a better accuracy than `ε₀`. In every run, the calls of `t` are answered with at most `R`
runs, or at most `c` coherent calls, in total, even if all are answered with this accuracy. -/
structure Uses {α : Type} (t : Alg (meanSig n) α) (ε₀ : ℚ) (R c : ℝ) : Prop where
  errs : t.Asks ⊤ fun q => Errs q.2.1 q.2.2
  longest : t.Asks ⊤ fun q => lgT q.2.1 ≤ lgT ε₀
  runs : t.total ⊤ runsOf ≤ .ofReal R
  calls : t.total ⊤ (callsAt ε₀) ≤ .ofReal c

variable {m : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 : ℚ} {J hψ : ℕ} {ψ : Rep ℚ n}
  {ε ε' : ℚ} {D : Grid p n → PMF Bool} {g : Bool} {t : Fin ψ.k → ℚ}

/-! ## Several calls -/

theorem Errs.div (he : Errs ε ε') (hm : 0 < m) : Errs ε (ε' / m) :=
  { he with
    pos' := div_pos he.pos' (mod_cast hm)
    lt_one := (div_le_self he.pos'.le (mod_cast hm)).trans_lt he.lt_one }

@[sign] theorem Errs.log_nonneg (he : Errs ε ε') (m : ℕ) : 0 ≤ log (2 * m / ε' : ℝ) := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · logs [he.pos', he.lt_one]

/-- The coherent calls for `m` estimates. -/
theorem Errs.mul_calls_le (he : Errs ε ε') (m : ℕ) :
    (m * (2 * reps (ε' / m) * 2 ^ lgT ε) : ℝ) ≤ 520 * m * (ε : ℝ)⁻¹ * log (2 * m / ε') := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · logs [calls_le (he.div hm), he.pos, he.pos']

private theorem Errs.mul_copies_le (he : Errs ε ε') (m : ℕ) :
    (m * copies ε (ε' / m) : ℝ) ≤ 40 * m * (ε : ℝ)⁻¹ ^ 2 * log (2 * m / ε') := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · logs [copies_le (he.div hm), he.pos, he.pos']

namespace Uses

variable {α β : Type} {t : Alg (meanSig n) α} {ε₀ : ℚ} {R R' c c' : ℝ}

theorem pure (a : α) : Uses (n := n) (.pure a) ε₀ R c := ⟨.pure, .pure, zero_le, zero_le⟩

theorem silent (h : t.Asks ⊤ fun _ => False) : Uses t ε₀ R c :=
  have none {p} : t.total ⊤ p ≤ 0 := (total_le_events (m := 0) (h.mono nofun)).trans (by simp)
  ⟨h.mono nofun, h.mono nofun, none.trans zero_le, none.trans zero_le⟩

theorem step [Enc β] (h : Uses t ε₀ R c) {l} (g : α → β) : Uses (t.bind fun a => .step l (g a)) ε₀ R c :=
  ⟨h.errs.bind fun _ _ => .step, h.longest.bind fun _ _ => .step, h.runs, h.calls⟩

theorem step_bind [Enc β] {l} {b : β} {k : β → Alg (meanSig n) α} (h : Uses (k b) ε₀ R c) :
    Uses ((Alg.step l b).bind k) ε₀ R c := ⟨.step_bind h.errs, .step_bind h.longest, h.runs, h.calls⟩

theorem mono (h : Uses t ε₀ R c) (hR : R ≤ R') (hc : c ≤ c') : Uses t ε₀ R' c' :=
  ⟨h.errs, h.longest, h.runs.trans (ENNReal.ofReal_le_ofReal hR), h.calls.trans (ENNReal.ofReal_le_ofReal hc)⟩

theorem askAll {e : Fin m → Est n} (he : Errs ε ε') (pos : 0 < ε₀) (le : ε₀ ≤ ε) :
    Uses (askAll e ε ε') ε₀ (m * copies ε (ε' / m) : ℕ) (m * (2 * reps (ε' / m) * 2 ^ lgT ε₀) : ℕ) := by
  have total {c : (meanSig n).Query → ℕ} {x : ℕ} (hc : ∀ i, c (e i, ε, ε' / m) = x) :
      (P03.askAll e ε ε').total ⊤ c ≤ .ofReal (m * x : ℕ) := by
    have costs : Costs ⊤ ⊤ c 0 (P03.askAll e ε ε') (m * (x + 0) + 0) _ :=
      .tab fun i => (Spends.call trivial).le (hc i).le
    simpa [ENNReal.ofReal_mul] using costs.total
  have finer : lgT ε ≤ lgT ε₀ := ceilLog_le_iff.2 (le_trans (by gcongr) (le_two_pow_ceilLog _))
  exact ⟨.tab fun i => .ask (he.div i.pos), .tab fun _ => .ask finer, total fun _ => rfl, total fun _ => rfl⟩

/-- The coherent calls if each mean is answered with the accuracy that is asked for. -/
theorem callsOf_le (h : Uses t ε₀ R c) : t.total ⊤ callsOf ≤ .ofReal c := by
  have fewer (q) (o : t.Asked ⊤ q) : callsOf q ≤ callsAt ε₀ q :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (h.longest q o))
  refine (wp_price_le_mul (c := 1) (by simp) fun q o => ?_).trans ((one_mul _).trans_le h.calls)
  exact (Nat.cast_le.2 (fewer q (o.mono fun _ _ _ => trivial))).trans_eq (one_mul _).symm

end Uses

section
variable {α : Type} {S : Interface} {u : Alg S α} {ans : AllowedAnswers S} {h : ∀ q, Alg (meanSig n) (S.Answer q)}
  {w : S.Query → ℝ≥0∞} {N : ℕ} {R c : ℝ} (count : u.wp ((Laws.on ans).fn w) 0 0 ≤ N)
  (sure : ∀ q, u.Asked ans q → (h q).Sure ⊤ (ans q))
include count sure

private theorem total_subst_weighted {p : (meanSig n).Query → ℕ}
    (le : ∀ q, u.Asked ans q → (h q).total ⊤ p ≤ .ofReal ((w q).toReal * c)) :
    (u.subst h).total ⊤ p ≤ .ofReal (N * c) := by
  refine (wp_subst_le_on (T := ENNReal.ofReal c • w) (good_on ..) sure (fun q o => (le q o).trans ?_) 0).trans ?_
  · grw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal_le, mul_comm]
    rfl
  · grw [wp_smul_price_le, count, ENNReal.ofReal_mul N.cast_nonneg, ENNReal.ofReal_natCast, mul_comm]

/-- The calls of `u`, of total weight at most `N`, are answered by texts with costs proportional to the weight. -/
theorem Uses.subst {ε₀ : ℚ} (uses : ∀ q, u.Asked ans q → Uses (h q) ε₀ ((w q).toReal * R) ((w q).toReal * c)) :
    Uses (u.subst h) ε₀ (N * R) (N * c) :=
  ⟨.subst_asked sure fun q o => (uses q o).errs, .subst_asked sure fun q o => (uses q o).longest,
    total_subst_weighted count sure fun q o => (uses q o).runs,
    total_subst_weighted count sure fun q o => (uses q o).calls⟩

end

/-- The numbers of runs and of calls for `m` means, which are at most `R` and `c`. -/
structure Counts {α : Type} (t : Alg (meanSig n) α) (m : ℕ) (ε₀ ε' : ℚ) (R c : ℝ) : Prop where
  exact : Uses t ε₀ (m * copies ε₀ (ε' / m) : ℕ) (m * (2 * reps (ε' / m) * 2 ^ lgT ε₀) : ℕ)
  runs : (m * copies ε₀ (ε' / m) : ℕ) ≤ R
  calls : (m * (2 * reps (ε' / m) * 2 ^ lgT ε₀) : ℕ) ≤ c

namespace Counts

variable {α : Type} {R R' c c' : ℝ}

theorem uses {t : Alg (meanSig n) α} (h : Counts t m ε ε' R c) : Uses t ε R c := h.exact.mono h.runs h.calls

theorem mono {t : Alg (meanSig n) α} (h : Counts t m ε ε' R c) (hR : R ≤ R') (hc : c ≤ c') : Counts t m ε ε' R' c' :=
  ⟨h.exact, h.runs.trans hR, h.calls.trans hc⟩

private theorem step_bind {β : Type} [Enc β] {l} {b : β} {k : β → Alg (meanSig n) α} (h : Counts (k b) m ε ε' R c) :
    Counts ((Alg.step l b).bind k) m ε ε' R c := ⟨h.exact.step_bind, h.runs, h.calls⟩

private theorem askAll [Enc α] {e : Fin m → Est n} {l} {f : _ → α} (he : Errs ε ε')
    (runs : 40 * m * (ε : ℝ)⁻¹ ^ 2 * log (2 * m / ε') ≤ R) (calls : 520 * m * (ε : ℝ)⁻¹ * log (2 * m / ε') ≤ c) :
    Counts ((askAll e ε ε').bind fun y => .step l (f y)) m ε ε' R c :=
  ⟨(Uses.askAll he he.pos le_rfl).step _, le_trans (mod_cast he.mul_copies_le m) runs,
    le_trans (mod_cast he.mul_calls_le m) calls⟩

end Counts

section
variable {e : Fin m → Est n}

theorem askAll_sure {ans : AllowedAnswers (meanSig n)} :
    (askAll e ε ε').Sure ans fun y => ∀ i, ans (e i, ε, ε' / m) (y i) :=
  .tab fun _ _ => id

end

theorem Site.posDef (h : Site B τ2 J hψ ψ) : (ψ.G B τ2).PosDef := Rep.posDef_G h.data h.bounded.valid

/-- PAPER. P03 Proposition 11.4, proof, with `ε` for `ε₀ ≥ 8 / 2^h`. The numbers `x_i`, the approximation of `π` (both
of the form `dyad x (h + 1 + h_ψ)`) and the approximations of `sin²(π y/T)` are multiples of `2^(-h'')` for
`h'' = h + h_ψ + 6`. -/
theorem exists_eq_div_two_pow [Reals] {h : ℕ} (he : Errs ε ε') (hh : (2⁻¹ : ℝ) ^ h ≤ ε / 8) :
    (∀ (x : ℝ) [HasApp x], ∃ z : ℤ, dyad x (h + 1 + hψ) = z / 2 ^ (h + hψ + 6)) ∧
      ∀ y : ZMod (2 ^ lgT ε), ∃ z : ℤ, sinSq y = z / 2 ^ (h + hψ + 6) := by
  have steps : (2 : ℝ) ^ lgT ε < 2 ^ (h + 2) := by logs [(lgT_spec he.pos).2 he.le_one, he.pos]
  have lt : lgT ε < h + 2 := (pow_lt_pow_iff_right₀ one_lt_two).1 steps
  exact ⟨fun x _ => exists_dyad_eq x (by omega), fun _ => exists_dyad_eq _ (known := _) (by omega)⟩

section
variable {w : Fin ψ.k → ℚ}

@[poly_side] theorem Errs.row (he : Errs ε ε') (k : ℕ) : Errs (rowErr k ε) ε' :=
  have := he.pos
  { he with
    pos := by unfold rowErr sqrtUp; positivity
    le_one := (div_le_self this.le (by simp [sqrtUp])).trans he.le_one }

/-- PAPER. P03 Proposition 11.4, proof. Part (a): `ε₀ ∈ [ε/(2√k), ε/√k]`, with `m` for `k`. -/
theorem rowErr_mem (hε : 0 < ε) (hm : 0 < m) : (rowErr m ε : ℝ) ∈ Set.Icc (ε / (2 * √m)) (ε / √m) := by
  rw [rowErr]
  constructor <;> logs [(sqrtUp_spec hm).1, (sqrtUp_spec hm).2]

private theorem inv_rowErr_le (he : Errs ε ε') (hm : 0 < m) : (rowErr m ε : ℝ)⁻¹ ≤ √2 * √m / ε := by
  grw [rowErr, Rat.cast_div, inv_div, ← (sqrtUp_spec hm).2]
  simp

theorem calls_rowErr_le (he : Errs ε ε') (hm : 0 < m) (k : ℕ) :
    520 * k * (rowErr m ε : ℝ)⁻¹ * log (2 * k / ε') ≤ 740 * k * √m / ε * log (2 * k / ε') := by
  logs [inv_rowErr_le he hm, he.log_nonneg k, he.pos, (he.row m).pos]

/-- Part (a) asks for `k` means: the numbers of runs and of calls, and their bounds. -/
theorem counts_rowEst (he : Errs ε ε') : Counts (rowEst B τ2 J hψ ψ w ε ε') ψ.k (rowErr ψ.k ε) ε'
    (80 * ψ.k ^ 2 / ε ^ 2 * log (2 * ψ.k / ε')) (740 * ψ.k * √ψ.k / ε * log (2 * ψ.k / ε')) :=
  .step_bind <| .step_bind (.step_bind (.askAll (he.row _)
    (by logs [inv_rowErr_le he ψ.pos, he.log_nonneg ψ.k, he.pos, (he.row ψ.k).pos]) (calls_rowErr_le he ψ.pos _)))

end

variable {w : Fin m → Fin ψ.k → ℚ}

@[poly_side] theorem Errs.tilt (he : Errs ε ε') (hJ : 1 ≤ J) (m : ℕ) : Errs (tiltErr m J ε) ε' :=
  { he with
    pos := lt_min one_pos (by unfold sqrtUp; positivity)
    le_one := min_le_left .. }

/-- PAPER. P03 Proposition 11.4, proof. Part (b): `ε₀ ∈ [ε₁/2, ε₁]` for `ε₁ = min (1, 2π ε/(√m C_J))`. -/
theorem tiltErr_mem (hJ : 1 ≤ J) (hε : 0 < ε) (hm : 0 < m) :
    let ε₁ := min 1 (2 * π * ε / (√m * cJ J))
    (tiltErr m J ε : ℝ) ∈ Set.Icc (ε₁ / 2) ε₁ := by
  have lower : 2 * π * ε / (√m * cJ J) / 2 ≤ 6 * ε / (sqrtUp m * cJ J) := by logs [(sqrtUp_spec hm).2, cJ_pos hJ]
  have upper : (6 * ε / (sqrtUp m * cJ J) : ℝ) ≤ 2 * π * ε / (√m * cJ J) := by logs [(sqrtUp_spec hm).1, cJ_pos hJ]
  rw [tiltErr]
  push_cast
  exact ⟨le_min (by grw [min_le_left]; norm_num) (by grw [min_le_right, lower]), min_le_min_left _ upper⟩

private theorem inv_tiltErr_le (hJ : 1 ≤ J) (he : Errs ε ε') (hm : 0 < m) :
    (tiltErr m J ε : ℝ)⁻¹ ≤ √m * (1 + cJ J) / ε := by
  rw [tiltErr, inv_le_comm₀ (mod_cast (he.tilt hJ m).pos) (by positivity [he.pos, cJ_pos hJ]), Rat.cast_min, le_min_iff]
  logs [(sqrtUp_spec hm).2, he.pos, he.le_one, cJ_pos hJ, sqrtUp_pos m]

/-- The scaling factor is known up to `ε / (8 √m)`. -/
theorem abs_factor_sub_le (hm : 0 < m) (hε : 0 < ε) (x : ℝ) [known : HasApp x] :
    |dyad x (ceilLog (m / ε) + 4) - x| ≤ ε / (8 * √m) :=
  (abs_dyad_sub_le ..).trans (by logs [le_two_pow_ceilLog (m / ε)])

/-- PAPER. P03 Proposition 11.4, proof. The scaling factor has size `O(log (2 m J / ε))`: its denominator is at most
`128 m / ε`, its absolute value at most `2 J`. -/
theorem factor_size [Reals] (hm : 0 < m) (hJ : 1 ≤ J) (he : Errs ε ε') :
    let r := dyad _ (h := Reals.overTwoPi (cJ J)) (ceilLog (m / ε) + 4)
    r.den ≤ 128 * m / ε ∧ |r| ≤ 2 * J := by
  intro r
  constructor
  · have den : r.den ≤ 2 ^ (ceilLog (m / ε) + 4 + 1) :=
      Rat.den_le_of_mul_eq (z := ⌊_⌋) (by positivity) (by simp only [r, dyad]; push_cast; field)
    have digits : (2 : ℚ) ^ ceilLog (m / ε) < 2 * (m / ε) := two_pow_ceilLog_lt (by num [he.pos, he.le_one])
    logs [he.pos]
  · have near := (abs_sub_abs_le_abs_sub ..).trans (abs_factor_sub_le hm he.pos _ (known := Reals.overTwoPi (cJ J)))
    have exact : |(cJ J : ℝ) * (2 * π)⁻¹| ≤ J := by logs [cJ_pos hJ, cJ_le_two_mul (J := J)]
    have error : (ε / (8 * √m) : ℝ) ≤ J := by logs [he.pos, he.le_one]
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    linarith

theorem tilt_calls_le (hJ : 1 ≤ J) (he : Errs ε ε') : 520 * m * (tiltErr m J ε : ℝ)⁻¹ * log (2 * m / ε') ≤
    520 * m * √m * (1 + cJ J) / ε * log (2 * m / ε') := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · logs [inv_tiltErr_le hJ he hm, he.log_nonneg m, he.pos, (he.tilt hJ m).pos]

/-- Part (b) asks for `m` means. -/
theorem counts_tiltEst (hJ : 1 ≤ J) (he : Errs ε ε') : Counts (tiltEst B τ2 J hψ ψ w g t ε ε') m (tiltErr m J ε) ε'
    (40 * m ^ 2 * (1 + cJ J) ^ 2 / ε ^ 2 * log (2 * m / ε')) (520 * m * √m * (1 + cJ J) / ε * log (2 * m / ε')) := by
  refine .askAll (he.tilt hJ m) ?_ (tilt_calls_le hJ he)
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · logs [inv_tiltErr_le hJ he hm, he.log_nonneg m, he.pos, (he.tilt hJ m).pos]

/-- P03 (Precision): `h₁` is nondecreasing in `m`. -/
theorem hTarget_mono {m m' : ℕ} (hε : 0 < ε) (h : m ≤ m') : hTarget n p m J hψ ε ≤ hTarget n p m' J hψ ε := by
  have : hEst n m J ε ≤ hEst n m' J ε :=
    Nat.add_le_add_right (ceilLog_le_iff.2 (le_trans (by gcongr) (le_two_pow_ceilLog _))) _
  unfold hTarget hOne
  omega

/-! ## The probabilistic algorithm -/

theorem sure_meanC {ans} (q : (meanSig n).Query) : (meanC p q).Sure ans (MeanOk q.2.1 q.2.2) := by
  refine meanRuns_sure.mono ?_
  rintro _ ⟨h, c, rfl⟩
  refine ⟨h.trans one_le_two, ?_⟩
  obtain e | e := (copies q.2.1 q.2.2).eq_zero_or_pos
  · simp [e, Nat.one_le_two_pow]
  · refine le_max_of_le_left (Rat.den_le_of_mul_eq (z := 2 * c - copies q.2.1 q.2.2) e ?_)
    push_cast
    field_simp

variable {α : Type} {t : Alg (meanSig n) α} {ε₀ : ℚ} {R c : ℝ}

private theorem events_finiteText (e : Est n) {L} (ω) :
    (e.finiteText p ω : Alg (RunSig (Grid p n)) _).events L ≠ ⊤ :=
  ne_top_of_le_ne_top ((Est.brisk_finiteText (Γ := .of Unit) (S := fun _ => RunSig (Grid p n)) (ans := fun _ => ⊤)
    (.const e) (.un_const p) (.const ω)).events_ne_top ()) (events_mono (ans := ⊤) fun _ _ _ => trivial)

/-- A bound for the text holds for the probabilistic algorithm. -/
theorem Uses.prob_meanC_le (h : Uses t ε₀ R c) (D : Grid p n → PMF Bool) (P) :
    (t.subst (meanC p)).prob (testLaws D) P ≤ t.prob (meanTask p D).laws P := by
  have impl : (meanTask p D).Implements ⊤ (testLaws D) (meanC p) := ⟨fun q _ => sure_meanC q, fun q v =>
    (prob_mono fun _ _ => not_le.1).trans ((meanRuns_prob (Est.computes q.1 p) D v).trans_eq (by simp [meanTask]))⟩
  have total : ∀ q, (testLaws D q).Nonempty := by
    rintro (_ | _)
    exacts [⟨_, rfl⟩, ⟨_, _, rfl, rfl⟩]
  have halts (q) : (meanC p q).events (testLaws D) ≠ ⊤ := by
    let events (ω) := (q.1.finiteText p ω : Alg (RunSig (Grid p n)) _).events (testLaws D)
    have sum_finite : ∑ ω, events ω ≠ ⊤ := ENNReal.sum_ne_top.2 fun ω _ => events_finiteText q.1 ω
    have le_sum (ω) : events ω ≤ ∑ ω, events ω := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ ω)
    exact ne_top_of_le_ne_top (by finiteness) (meanRuns_events le_sum)
  have small (q) (v : Errs q.2.1 q.2.2) : 0 ≤ (meanTask p D).eps q ∧ (meanTask p D).eps q < 1 := by
    constructor <;> simp only [meanTask] <;> linarith [v.pos', v.lt_one]
  have solvable := impl.solvable (p := 1) (fun _ _ _ => trivial) total small fun q _ => halts q
  exact impl.prob_subst (fun _ _ _ => trivial) solvable h.errs.of_top P

/-- P03 (Worst-case bounds): the number of runs. -/
theorem Uses.runs_meanC_le (h : Uses t ε₀ R c) {ans} :
    (t.subst (meanC p)).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ .ofReal R :=
  (wp_subst_le_on (good_on ..) (fun _ _ _ _ => trivial) (fun _ _ => meanRuns_runs (Est.computes _ _)) 0).trans h.runs

/-- Each run pays for the events up to the next one. -/
private theorem unpaid_meanC {ans} {x : ℝ≥0∞}
    (hx : ∀ q, t.Asked meanAns q → ∀ ω, (q.1.finiteText p ω).events (.on ans) ≤ x) :
    (t.subst (meanC p)).unpaid ans ((3 + x) • queryPrice) ≤ (3 + x) * t.events (.on meanAns) :=
  (wp_subst_le_on (ans := meanAns) (T := fun _ => 3 + x) good_unpaid (fun q _ y o _ => sure_meanC q y o)
    (fun q asked => meanRuns_unpaid (hx q asked)) 0).trans
    (wp_le_mul_events (le_add_right (by norm_num)) fun _ _ => le_rfl)

end Statements

/-! ## (Precision), (Time) and (Worst-case bounds) for the classical computations -/

variable {Γ : Ctx} {n p m J hψ : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {τ2 ε ε' : Γ.ι → ℚ}
  {ψ : ∀ i, Rep ℚ (n i)}

/-- The logarithm of `1/ε` is bounded by a polynomial. -/
abbrev LogBd (Γ : Ctx) (ε : Γ.ι → ℚ) : Prop := PBd Γ fun i => ⌈1 / ε i⌉₊.size

private theorem div_le {x ε : ℚ} {a : ℕ} (h0 : 0 ≤ x) (h : x ≤ 2 ^ a) : x / ε ≤ 2 ^ (a + ⌈1 / ε⌉₊.size) := by
  grw [div_eq_mul_one_div, pow_add, Nat.le_two_pow_size_ceil (1 / ε), h]

namespace LogBd

theorem of_poly (h : Poly Γ ε) : LogBd Γ ε := PBd.size (by poly)

private theorem of_le {a : Γ.ι → ℕ} (ha : PBd Γ a) (h : ∀ i, 1 / ε i ≤ 2 ^ a i) : LogBd Γ ε :=
  (ha.add (.const 1)).of_le fun i => Nat.size_le.2 ((Nat.ceil_le.2 (mod_cast h i)).trans_lt
    (Nat.pow_lt_pow_succ one_lt_two))

private theorem div {x : Γ.ι → ℚ} {a : Γ.ι → ℕ} (h : LogBd Γ ε) (ha : PBd Γ a) (h0 : ∀ i, 0 ≤ x i)
    (le : ∀ i, x i ≤ 2 ^ a i) : LogBd Γ fun i => ε i / x i :=
  of_le (ha.add h) fun i => (one_div_div ..).trans_le (div_le (h0 i) (le i))

private theorem sqrtUp_le (k : ℕ) : (sqrtUp k : ℚ) ≤ 2 ^ k :=
  mod_cast sqrtUp_le_iff.2 ⟨k.two_pow_pos, mod_cast k.lt_two_pow_self.le.trans (Nat.le_self_pow two_ne_zero _)⟩

@[poly] private theorem rowErr (h : LogBd Γ ε) (hm : PBd Γ m) : LogBd Γ fun i => rowErr (m i) (ε i) :=
  h.div hm (fun _ => Nat.cast_nonneg _) fun _ => sqrtUp_le _

private theorem cJ_le (J : ℕ) : cJ J ≤ 2 ^ (J.size + 1) := by
  grw [pow_succ', cJ_le_two_mul, ← J.cast_le_two_pow_size]

private theorem tiltErr (h : LogBd Γ ε) (hm : PBd Γ m) (hJ : PBd Γ fun i => (J i).size) (one : ∀ i, 1 ≤ J i)
    (pos : ∀ i, 0 < ε i) : LogBd Γ fun i => tiltErr (m i) (J i) (ε i) := by
  refine of_le ((hm.add (hJ.add (.const 1))).add h) fun i => ?_
  rw [one_div_le (by unfold P03.tiltErr sqrtUp; positivity [pos i, cJ_pos (one i)]) (by positivity), P03.tiltErr,
    le_min_iff]
  logs [pos i, cJ_pos (one i), sqrtUp_pos (m i), sqrtUp_le (m i), cJ_le (J i), Nat.le_two_pow_size_ceil (1 / ε i)]

end LogBd

/-- The empirical means have sizes logarithmic in the number of copies. -/
theorem small_meanOk (h : LogBd Γ ε) (h' : LogBd Γ ε') (pos : ∀ i, 0 < ε i) :
    Small Γ (fun _ => ℚ) fun i => MeanOk (ε i) (ε' i) := by
  refine (Small.rat ((((PBd.const 2).mul h).add h').add (.const 8)) (.const 1)).mono fun i y ok =>
    ⟨ok.2.trans (max_le ?_ (Nat.pow_le_pow_right two_pos ?_)), ok.1.trans_eq (pow_one _).symm⟩
  · have sq : 8 / ε i ^ 2 ≤ 2 ^ (2 * ⌈1 / ε i⌉₊.size + 3) := by logs [pos i, Nat.le_two_pow_size_ceil (1 / ε i)]
    have lg : ceilLog (2 / ε' i) ≤ 1 + ⌈1 / ε' i⌉₊.size := ceilLog_le_iff.2 (div_le zero_le_two (by simp))
    exact (Nat.mul_le_mul (Nat.ceil_le.2 (sq.trans_eq (Nat.cast_pow 2 _).symm))
      (lg.trans Nat.lt_two_pow_self.le)).trans (by logs)
  · have : lgT (ε i) ≤ 4 + ⌈1 / ε i⌉₊.size := ceilLog_le_iff.2 (div_le (by norm_num) (by norm_num))
    omega

private theorem small_askAll (hm : PBd Γ m) (h : LogBd Γ ε) (h' : LogBd Γ ε') (he : ∀ i, Errs (ε i) (ε' i)) :
    Small Γ (fun i => Fin (m i) → ℚ) fun i y => ∃ e : Fin (m i) → Est (n i), (askAll e (ε i) (ε' i)).Out meanAns y :=
  (Small.finPi hm (small_meanOk h (h'.div hm (fun _ => Nat.cast_nonneg _) fun _ => Nat.cast_le_two_pow _)
    fun i => (he i).pos)).mono fun i y ⟨_, o⟩ j => askAll_sure y o j ((he i).div j.pos)

@[poly] private theorem brisk_askAll {e : ∀ i, Fin (m i) → Est (n i)} (hq : Poly Γ e) (hε : Poly Γ ε) (hε' : Poly Γ ε')
    (he : ∀ i, Errs (ε i) (ε' i)) : Brisk Γ (fun _ => meanAns) fun i => askAll (e i) (ε i) (ε' i) := by
  have div : Poly Γ fun i => ε' i / m i := by poly
  refine .tab hq.enum_of_fun (.ask (by poly) ?_)
  exact (small_meanOk (.of_poly hε) (.of_poly div) fun i => (he i).pos).weaken.mono
    fun x _ o => o ((he x.1).div x.2.1.pos)

derive_poly unary hEst hTarget

derive_poly rowErr tiltErr

@[poly] private theorem pbd_hEst (hn : PBd Γ n) (hm : PBd Γ fun i => (m i).size) (hJ : PBd Γ fun i => (J i).size)
    (hε : LogBd Γ ε) :
    PBd Γ fun i => hEst (n i) (m i) (J i) (ε i) := by
  refine ((((hn.add hm).add hJ).add hε).add (.const 4)).of_le fun i =>
    Nat.add_le_add_right (ceilLog_le_iff.2 (div_le (by positivity) ?_)) 4
  grw [pow_add, pow_add, ← Nat.cast_le_two_pow, ← Nat.cast_le_two_pow_size, ← Nat.cast_le_two_pow_size]

/-- P03 (Precision): `h₁` is polynomial in `p`, `h_ψ ≥ n` and the logarithms of `m`, `J`, `1/ε`. -/
theorem pbd_hTarget (hp : PBd Γ p) (hh : PBd Γ hψ) (hm : PBd Γ fun i => (m i).size) (hJ : PBd Γ fun i => (J i).size)
    (hε : LogBd Γ ε) (h : ∀ i, n i ≤ hψ i) : PBd Γ fun i => hTarget (n i) (p i) (m i) (J i) (hψ i) (ε i) := by
  have hn := hh.of_le h
  refine (((((pbd_hEst hn hm hJ hε).add hp).add ((PBd.const 2).mul hh)).add (hn.add hJ)).add (.const 6)).of_le
    fun i => ?_
  have : Nat.clog 2 (n i * J i) ≤ n i + (J i).size := (Nat.clog_le_iff_le_pow one_lt_two).2
    ((Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.lt_size_self _).le).trans_eq (pow_add ..).symm)
  unfold hTarget hOne
  omega

@[poly_side] private theorem gsSq_gram_ne {n : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 J h ψ} (s : Site B τ2 J h ψ) (j) :
    gsSq (ψ.gram B τ2) j ≠ 0 := (gsSq_pos (Matrix.posDef_map_ratCast_iff.1 s.posDef) j).ne'

section
variable {w : ∀ i, Fin (ψ i).k → ℚ}

/-- An entry of the estimate is a sum of `k` terms, each made of three numbers of at most `b` leaves. -/
private theorem small_rowRead {k c b : Γ.ι → ℕ} (hk : PBd Γ k) (hc : PBd Γ c) (hb : PBd Γ b) :
    Small Γ (fun i => Fin (k i) → ℚ) fun i g => ∃ a s y, (∀ l j, leafCount (a l j) ≤ b i) ∧
      (∀ l, leafCount (s l) ≤ b i) ∧ (∀ l, leafCount (y l) ≤ b i) ∧ g = rowRead (c i) a s y := by
  have numbers : Small Γ (fun _ => ℚ) fun i q => leafCount q ≤ b i := .of_le hb fun _ _ => id
  have places : Small Γ (fun _ => UnaryNumber) fun i u => u = ⟨c i⟩ :=
    .of_le (hc.add (.const 1)) fun _ _ e => e ▸ (BinaryTree.size_ofUnary _).le
  obtain ⟨m, hm, le⟩ := (places.prod ((numbers.prod numbers).prod numbers)).image (β := fun _ => ℚ) (f := fun _ x =>
    max (-1) (min 1 (x.2.2 / dyad _ (h := Reals.pi) x.1.n)) * dyad _ (h := Reals.root x.2.1.2⁻¹) x.1.n * x.2.1.1)
    (by poly)
  have entries : Small Γ (fun _ => ℚ) fun i q => LogHeightLE (k i * (m i + 1)) q :=
    .of_le (by poly) fun _ _ => LogHeightLE.leafCount_le
  refine (entries.finPi hk).mono ?_
  rintro i _ ⟨a, s, y, ha, hs, hy, rfl⟩ j
  simpa [rowRead] using LogHeightLE.sum (s := .univ) fun l _ =>
    (LogHeightLE.of_leafCount _).mono (le i _ ⟨(⟨c i⟩, (a l j, s l), y l), ⟨rfl, ⟨ha l j, hs l⟩, hy l⟩, rfl⟩)

@[poly] theorem poly_rowRead {k c : Γ.ι → ℕ} {a : ∀ i, Fin (k i) → Fin (k i) → ℚ} {s y : ∀ i, Fin (k i) → ℚ}
    (hc : PolyU Γ c) (ha : Poly Γ a) (hs : Poly Γ s) (hy : Poly Γ y) :
    Poly Γ fun i => rowRead (c i) (a i) (s i) (y i) := by
  have pi : Poly Γ fun i => dyad _ (h := Reals.pi) (c i) := by poly
  have hk := hs.enum_of_fun
  refine Poly.resize_small (by poly [rowRead])
    (small_rowRead hk.un.bd hc.bd ((ha.leafCount.add hs.leafCount).add hy.leafCount)) fun i =>
      ⟨a i, s i, y i, fun l j => ?_, fun l => ?_, fun l => ?_, rfl⟩
  · exact ((leafCount_apply_le (a i l) j).trans (leafCount_apply_le (a i) l)).trans (by omega)
  · exact (leafCount_apply_le (s i) l).trans (by omega)
  · exact (leafCount_apply_le (y i) l).trans (by omega)

/-- P03, proof of Proposition 11.4. The coefficients of the vectors `c̃_i` in the basis `(c_j)` have sizes polynomial in
`h_ψ`, and so have the numbers `‖c̃_i‖²`. -/
private theorem small_gsCoef (hk : PBd Γ fun i => (ψ i).k) (hh : PBd Γ hψ)
    (h : ∀ i, Site (B i) (τ2 i) (J i) (hψ i) (ψ i)) : Small Γ (fun _ => ℚ) fun i q =>
      (∃ l j, q = gsCoef ((ψ i).gram (B i) (τ2 i)) l j) ∨ ∃ l, q = gsSq ((ψ i).gram (B i) (τ2 i)) l := by
  have gram : Low Γ fun i => (ψ i).gram (B i) (τ2 i) :=
    ⟨_, ((PBd.const 17).mul hh).add (.const 1), fun i => (h i).bounded.ht_gram⟩
  have minors := gram.minors (hk.of_le fun _ => (Fintype.card_fin _).le)
  have ne i := gsSq_gram_ne (h i)
  exact (Poly.gsCoef_small ne minors).or (Poly.gsSq_small ne minors)

/-- P03 (Precision), (Worst-case bounds): the sizes of the outputs, part (a). -/
theorem small_rowEst (hn : PBd Γ n) (hh : PBd Γ hψ) (hJ : PBd Γ fun i => (J i).size) (hε : LogBd Γ ε)
    (hε' : LogBd Γ ε') (h : ∀ i, Site (B i) (τ2 i) (J i) (hψ i) (ψ i)) (he : ∀ i, Errs (ε i) (ε' i)) :
    Small Γ (fun i => Fin (ψ i).k → ℚ) fun i => (rowEst (B i) (τ2 i) (J i) (hψ i) (ψ i) (w i) (ε i) (ε' i)).Out
      meanAns := by
  have hk : PBd Γ fun i => (ψ i).k := hn.of_le fun i => (ψ i).le
  obtain ⟨b, hb, coefficients⟩ := small_gsCoef hk hh h
  obtain ⟨m, hm, means⟩ := small_askAll (n := n) hk (hε.rowErr hk) hε' fun i => (he i).row _
  have places := ((pbd_hEst (m := fun _ => 1) hn (.const _) hJ hε).add (.const 1)).add hh
  refine (small_rowRead hk places (hb.add hm)).mono fun i g out => ?_
  obtain ⟨y, o, e⟩ := out_step_bind.1 (out_step_bind.1 (out_step_bind.1 out))
  refine ⟨_, _, y, fun l j => ?_, fun l => ?_, fun l => ?_, out_step.1 e⟩
  · exact (coefficients i _ (.inl ⟨l, j, rfl⟩)).trans (Nat.le_add_right ..)
  · exact (coefficients i _ (.inr ⟨l, rfl⟩)).trans (Nat.le_add_right ..)
  · exact ((leafCount_apply_le _ l).trans (means i y ⟨_, o⟩)).trans (Nat.le_add_left ..)

@[poly] theorem poly_rowQuery {μ₀ : ∀ i, Fin (ψ i).k → Fin (ψ i).k → ℚ} (hB : Poly Γ B) (hτ : Poly Γ τ2)
    (hJ : PolyU Γ J) (hh : PolyU Γ hψ) (h₀ : Poly Γ ψ) (hw : Poly Γ w) (hμ : Poly Γ μ₀)
    (precision : Poly Γ fun i => UnaryNumber.mk (hEst (n i) 1 (J i) (ε i))) :
    Poly Γ fun i => rowQuery (B i) (τ2 i) (J i) (hψ i) (ψ i) (w i) (ε i) (μ₀ i) := by poly

/-- P03 Proposition 11.4 (Time), (Worst-case bounds) for part (a): the classical computations. -/
theorem rowEst.brisk (hB : Poly Γ B) (hτ : Poly Γ τ2) (hJ : PolyU Γ J) (hh : PolyU Γ hψ) (h₀ : Poly Γ ψ)
    (hw : Poly Γ w) (hε : Poly Γ ε) (hε' : Poly Γ ε') (h : ∀ i, Site (B i) (τ2 i) (J i) (hψ i) (ψ i))
    (he : ∀ i, Errs (ε i) (ε' i)) :
    Brisk Γ (fun _ => meanAns) fun i => rowEst (B i) (τ2 i) (J i) (hψ i) (ψ i) (w i) (ε i) (ε' i) := by
  have precision : Poly Γ fun i => UnaryNumber.mk (hEst (n i) 1 (J i) (ε i)) := by poly
  have hk := hw.enum_of_fun
  keep gram := Rep.poly_gram h₀ hB hτ
  keep vectors := gram.gsVectors (fun i => gsSq_gram_ne (h i))
  have coef := vectors.fst
  have norms := vectors.snd
  clear vectors
  poly

end

section
variable {w : ∀ i, Fin (m i) → Fin (ψ i).k → ℚ} {g : Γ.ι → Bool} {t : ∀ i, Fin (ψ i).k → ℚ}

private theorem small_dyad {a c : Γ.ι → ℕ} {x : Γ.ι → ℝ} [∀ i, HasApp (x i)] (ha : PBd Γ a) (hc : PBd Γ c)
    (hx : ∀ i, |x i| ≤ 2 ^ a i) : Small Γ (fun _ => ℚ) fun i q => q = dyad (x i) (c i) := by
  refine (Small.rat (hc.add (.const 1)) (ha.add (.const 1))).mono ?_
  rintro i _ rfl
  refine ⟨Rat.den_le_of_mul_eq (z := scaled (c i + 1) (app (x i) (c i + 1))) (by positivity)
    (by simp [dyad, scaled, field]), ?_⟩
  have near := (abs_dyad_sub_le (x i) (c i)).trans (half_pow_le_one _)
  have one : (1 : ℝ) ≤ 2 ^ a i := one_le_pow₀ one_le_two
  rw [pow_succ]
  num [abs_sub_abs_le_abs_sub (dyad (x i) (c i) : ℝ) (x i), hx i]

/-- P03 (Precision), (Worst-case bounds): the sizes of the outputs, part (b). -/
theorem small_tiltRead (hm : PBd Γ m) (hJ : PBd Γ fun i => (J i).size) (hε : LogBd Γ ε) (hε' : LogBd Γ ε')
    (h : ∀ i, 1 ≤ J i) (he : ∀ i, Errs (ε i) (ε' i)) : Small Γ (fun i => Fin (m i) → ℚ) fun i y => ∃ g t,
      (tiltEst (B i) (τ2 i) (J i) (hψ i) (ψ i) (w i) g t (ε i) (ε' i)).Out meanAns y := by
  have hy := small_askAll (n := n) hm (hε.tiltErr hm hJ h fun i => (he i).pos) hε' fun i => (he i).tilt (h i) _
  have hd := small_dyad (x := fun i => (cJ (J i) : ℝ) * (2 * Real.pi)⁻¹) (c := fun i => ceilLog (m i / ε i) + 4)
    (hJ.add (.const 1)) (((hm.add hε).add (.const 4)).of_le fun i => Nat.add_le_add_right
      (ceilLog_le_iff.2 (div_le (by positivity) (Nat.cast_le_two_pow _))) 4) fun i => by
      logs [cJ_pos (h i), LogBd.cJ_le (J i)]
  exact ((hy.prod hd).image (f := fun i (x : (Fin (m i) → ℚ) × ℚ) => x.2 • x.1) (by poly)).mono
    fun i z ⟨g, t, y, o, e⟩ => ⟨(y, _), ⟨⟨_, o⟩, rfl⟩, (out_step.1 e).trans (funext fun _ => mul_comm ..)⟩

@[poly] theorem poly_tiltQuery (hB : Poly Γ B) (hτ : Poly Γ τ2) (hJ : PolyU Γ J) (hh : PolyU Γ hψ) (h₀ : Poly Γ ψ)
    (hw : Poly Γ w) (hg : Poly Γ g) (ht : Poly Γ t) (hε : Poly Γ ε) :
    Poly Γ fun i => tiltQuery (B i) (τ2 i) (J i) (hψ i) (ψ i) (w i) (g i) (t i) (ε i) := by
  have precision : Poly Γ fun i => UnaryNumber.mk (hEst (n i) (m i) (J i) (ε i)) := by poly
  poly

/-- The factor near `C_J / 2π` is computed once. -/
private theorem poly_tiltRead_of {y : ∀ i, Fin (m i) → ℚ} (total : Poly Γ fun i => cJ (J i)) (hε : Poly Γ ε)
    (hy : Poly Γ y) : Poly Γ fun i => tiltRead (J i) (ε i) (y i) := by
  have factor : Poly Γ fun i => dyad _ (h := Reals.overTwoPi (cJ (J i))) (ceilLog (m i / ε i) + 4) := by poly
  poly [tiltRead]

@[poly] theorem poly_tiltRead {y : ∀ i, Fin (m i) → ℚ} (hJ : PolyU Γ J) (hε : Poly Γ ε) (hy : Poly Γ y) :
    Poly Γ fun i => tiltRead (J i) (ε i) (y i) := poly_tiltRead_of (cJ.poly hJ) hε hy

/-- P03 Proposition 11.4 (Time), (Worst-case bounds) for part (b); `C_J` is computed once. -/
@[poly] theorem tiltEst.brisk (hB : Poly Γ B) (hτ : Poly Γ τ2) (hJ : PolyU Γ J) (hh : PolyU Γ hψ) (h₀ : Poly Γ ψ)
    (hw : Poly Γ w) (hg : Poly Γ g) (ht : Poly Γ t) (hε : Poly Γ ε) (hε' : Poly Γ ε') (one : ∀ i, 1 ≤ J i)
    (he : ∀ i, Errs (ε i) (ε' i)) : Brisk Γ (fun _ => meanAns) fun i =>
      tiltEst (B i) (τ2 i) (J i) (hψ i) (ψ i) (w i) (g i) (t i) (ε i) (ε' i) := by
  have total := cJ.poly hJ
  have accuracy : Poly Γ fun i => tiltErr (m i) (J i) (ε i) := by
    unfold tiltErr
    poly
  have means := brisk_askAll (poly_tiltQuery hB hτ hJ hh h₀ hw hg ht hε) accuracy hε' fun i => (he i).tilt (one i) _
  exact means.bind (.step _ (poly_tiltRead_of total.weaken hε.weaken .var))

end

/-- One mean: polynomial time between two events. What does not depend on `ω` is computed before the runs. -/
private theorem feas_runs {q : ∀ i, (meanSig (n i)).Query} (hq : Poly Γ q) (hp : PolyU Γ p) :
    Feas Γ (fun _ => askAns fun _ => 2) fun i => meanC (p i) (q i) := by
  have fixed := Est.poly_fixed hq.fst
  have len : Poly Γ fun i => UnaryNumber.mk ((q i).1.finite (p i)).len := Est.polyU_len hq.fst hp
  have text := Est.brisk_finiteText_of (Γ := Γ.all fun i => Fin ((q i).1.finite (p i)).len → Bool)
    (S := fun z => RunSig (Grid (p z.1) (n z.1))) (ans := fun _ => askAns fun _ => 2) hq.fst.weaken hp.weaken .var
    fixed.weaken
  exact feas_meanRuns (T := fun i => (q i).1.finiteText (p i)) len text.feas hq.snd.fst hq.snd.snd

/-- The same, and polynomially many events in the text of Lemma A.2. -/
private theorem feas_meanC {q : ∀ i, (meanSig (n i)).Query} (hq : Poly Γ q) (hp : PolyU Γ p) :
    Feas Γ (fun _ => askAns fun _ => 2) (fun i => meanC (p i) (q i)) ∧ ∃ x, PBd Γ x ∧ ∀ i ω,
      ((q i).1.finiteText (p i) ω : Alg (RunSig (Grid (p i) (n i))) _).events (.on (askAns fun _ => 2)) ≤ x i := by
  have len := Est.polyU_len hq.fst hp
  have text := Est.brisk_finiteText (Γ := Γ.all fun i => Fin ((q i).1.finite (p i)).len → Bool)
    (S := fun z => RunSig (Grid (p z.1) (n z.1))) (ans := fun _ => askAns fun _ => 2) hq.fst.weaken hp.weaken .var
  obtain ⟨_, each, steps⟩ := text.events
  obtain ⟨x, hx, le⟩ := each.of_ext (by size)
  exact ⟨feas_runs hq hp, x, hx, fun i ω => (steps ⟨i, ω, trivial⟩).trans (Nat.cast_le.2 (le i ω trivial))⟩

/-- P03 (Time), (Worst-case bounds), for runs: the time of an execution with `Q` runs is `1 + Q` times a polynomial in
the length of the input (`Feas`: polynomial time between two events). -/
theorem time_meanC {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg (meanSig (n i)) (β i)}
    (ht : Brisk Γ (fun _ => meanAns) t) (hp : PolyU Γ p) :
    Feas Γ (fun _ => askAns fun _ => 2) (fun i => (t i).subst (meanC (p i))) ∧ ∃ E, PBd Γ E ∧
    ∀ i, ((t i).subst (meanC (p i))).unpaid (askAns fun _ => 2) ((E i : ℝ≥0∞) • queryPrice) ≤ E i := by
  obtain ⟨E, hE, events⟩ := ht.events
  obtain ⟨mean, _, each, steps⟩ := feas_meanC (Γ := Γ.query (fun i => meanSig (n i)) fun i q => (t i).Asked meanAns q)
    .var hp.weaken
  obtain ⟨x, hx, le⟩ := each.of_ext ht.feas.asks
  refine ⟨ht.feas.subst mean (fun _ q _ y o _ => sure_meanC q y o) fun _ _ => trivial, _,
    ((PBd.const 3).add hx).mul (hE.add (.const 1)), fun i => ?_⟩
  have paid := unpaid_meanC (t := t i) (p := p i) (ans := askAns fun _ => 2) (x := x i) fun q asked ω =>
    (steps ⟨i, q, asked⟩ ω).trans (Nat.cast_le.2 (le i q asked))
  push_cast
  exact (unpaid_anti (smul_le_smul_of_nonneg_right (le_mul_of_one_le_right' le_add_self) zero_le)).trans
    (paid.trans (mul_le_mul_right ((events i).trans le_self_add) _))

end QL.P03
