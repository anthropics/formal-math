/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Alg
public import QLStatement.P02.Lemmas.Three.Iterate
public import QL.Algo.Lattice.Rat.Chol
public import QL.Data.Real.Rounding
public import QL.Algo.Draw.Gaussian.Half
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Appendix B.2 (iii) and proof of Proposition 22.2: the parameters and the numbers -/

public section

namespace QL.P02

open Real Euclid

/-! ## Appendix B.2 (iii): rational approximations of the real parameters -/

section
variable {β β' x y x' y' c : ℝ}

theorem Above.mono (h : Above β x y) (le : β ≤ β') (hy : 0 ≤ y) : Above β' x y := ⟨h.1, h.2.trans (by gcongr)⟩
theorem Under.mono (h : Under β x y) (le : β ≤ β') (hy : 0 ≤ y) : Under β' x y := ⟨h.1.trans' (by gcongr), h.2⟩
theorem Within.mono (h : Within β x y) (le : β ≤ β') (hy : 0 ≤ y) : Within β' x y :=
  ⟨h.1.trans' (by gcongr), h.2.trans (by gcongr)⟩

theorem Above.refl (hβ : 0 ≤ β) (hy : 0 ≤ y) : Above β y y := ⟨le_rfl, by nlinarith⟩

theorem Above.within (h : Above β x y) (le : β ≤ β') (hβ : 0 ≤ β') (hy : 0 ≤ y) : Within β' x y :=
  ⟨by nlinarith [h.1], (h.mono le hy).2⟩

theorem Above.add (h : Above β x y) (h' : Above β x' y') : Above β (x + x') (y + y') :=
  ⟨add_le_add h.1 h'.1, by linarith [h.2, h'.2]⟩

theorem Above.const_mul (h : Above β x y) (hc : 0 ≤ c) : Above β (c * x) (c * y) :=
  ⟨by gcongr; exact h.1, (mul_le_mul_of_nonneg_left h.2 hc).trans_eq (by ring)⟩

theorem Above.mul_const (h : Above β x y) (hc : 0 ≤ c) : Above β (x * c) (y * c) := by
  simpa only [mul_comm c] using h.const_mul hc

theorem Above.mul (h : Above β x y) (h' : Above β' x' y') (hβ : 0 ≤ β) (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    Above (β + β' + β * β') (x * x') (y * y') :=
  ⟨mul_le_mul h.1 h'.1 hy' (hy.trans h.1), (mul_le_mul h.2 h'.2 (hy'.trans h'.1) (by positivity)).trans_eq (by ring)⟩

theorem Above.trans (h : Above β x y) (h' : Above β' y y') (hβ : 0 ≤ β) : Above (β + β' + β * β') x y' :=
  ⟨h'.1.trans h.1, h.2.trans ((mul_le_mul_of_nonneg_left h'.2 (by positivity)).trans_eq (by ring))⟩

theorem Above.max (h : Above β x y) (h' : Above β x' y') (hβ : 0 ≤ β) : Above β (max x x') (max y y') :=
  ⟨max_le_max h.1 h'.1, (max_le_max h.2 h'.2).trans_eq (mul_max_of_nonneg _ _ (by positivity)).symm⟩

theorem Above.div (h : Above β x y) (hy : 0 < y) (hc : 0 ≤ c) : Under β (c / x) (c / y) := by
  refine ⟨?_, div_le_div_of_nonneg_left hc hy h.1⟩
  have x_pos : 0 < x := hy.trans_le h.1
  have shrunk_le : (1 - β) * x ≤ y := by
    rcases le_total β 1 with small | large
    · nlinarith [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.2 small), mul_nonneg (sq_nonneg β) hy.le]
    · logs
  logs

theorem Above.sqrt (h : Above β x y) (hβ : 0 ≤ β) (hy : 0 ≤ y) : Above β √x √y :=
  ⟨sqrt_le_sqrt h.1, by logs [h.1, h.2]⟩

theorem Above.log_mem (h : Above β x y) (hy : 0 < y) : log x ∈ Set.Icc (log y) (log y + β) := by
  have factor_pos : 0 < 1 + β := (mul_pos_iff_of_pos_right hy).1 (hy.trans_le (h.1.trans h.2))
  exact ⟨log_le_log hy h.1, by logs [h.1, h.2]⟩

theorem Above.count (h : Above β x y) (le : β ≤ 1) (hy : 0 ≤ y) : Count ⌈x⌉₊ y :=
  ⟨Nat.ceil_mono h.1, Nat.ceil_le.2 ((h.mono le hy).2.trans (by push_cast; linarith [Nat.le_ceil y]))⟩

theorem above_appUp [HasApp x] {j m : ℕ} (h : 2⁻¹ ^ m ≤ x) : Above (2⁻¹ ^ j) (appUp x (j + 1 + m)) x := by
  obtain ⟨lower, upper⟩ := appUp_spec x (j + 1 + m)
  exact ⟨lower, by logs [2 * 2⁻¹ ^ (j + 1 + m) ≤ 2⁻¹ ^ j * x]⟩

end

/-! ### The operations of the programs: rational approximations with errors at most `2^(-j)` -/

/-- The square root, rounded up. -/
@[expose] def sqrtAt (j : ℕ) (x : ℚ) : ℚ := (1 + 2⁻¹ ^ j) * sqrtBelow (j + 1) x

/-- The logarithm, rounded up. -/
@[expose] noncomputable def lnAt (j : ℕ) (x : ℚ) : ℚ := appUp (log x) (j + 1 + (⌈x / (x - 1)⌉₊.size + 1))

/-- The exponential function, rounded up. -/
@[expose] noncomputable def expAt (j : ℕ) (x : ℚ) : ℚ := appUp (exp x) (j + 1)

theorem lnAt_mem_add (j : ℕ) (x : ℚ) : (lnAt j x : ℝ) ∈ Set.Icc (log x) (log x + 2⁻¹ ^ j / 2) := by
  obtain ⟨lower, upper⟩ := appUp_spec (log x) (j + 1 + (⌈x / (x - 1)⌉₊.size + 1))
  exact ⟨lower, upper.trans (by gcongr; logs)⟩

theorem above_lnAt (j : ℕ) {x : ℚ} (hx : 1 < x) : Above (2⁻¹ ^ j) (lnAt j x) (log x) := by
  refine above_appUp ?_
  calc (2⁻¹ : ℝ) ^ (⌈x / (x - 1)⌉₊.size + 1) ≤ (x - 1) / x := by logs [Nat.le_two_pow_size_ceil (x / (x - 1))]
    _ = 1 - (x : ℝ)⁻¹ := by field_simp
    _ ≤ log x := one_sub_inv_le_log_of_pos (by num)

theorem above_sqrtAt (j : ℕ) {x : ℚ} {y : ℝ} (hy : 0 ≤ y) (e : x = y ^ 2) : Above (2⁻¹ ^ j) (sqrtAt j x) y := by
  obtain ⟨near, le⟩ := abs_sqrtBelow_sub (j + 1) (x := x) (Rat.cast_nonneg (K := ℝ).1 (e ▸ sq_nonneg y))
  rw [e, sqrt_sq hy] at near le
  have lower : (1 - 2⁻¹ ^ j / 2) * y ≤ sqrtBelow (j + 1) x := by logs [y / 2 ^ (j + 1) = 2⁻¹ ^ j / 2 * y]
  constructor <;> logs [sqrtAt, half_pow_le_one (K := ℝ) j]

theorem above_expAt (j : ℕ) {x : ℚ} (hx : 0 ≤ x) : Above (2⁻¹ ^ j) (expAt j x) (exp x) :=
  above_appUp (m := 0) (by simpa using hx)

/-! ### The smoothing parameter of `ℤ` -/

/-- The mass `ρ_(1/t)(ℤ)` to `k` places, rounded up. -/
@[expose] noncomputable def massUp (k : ℕ) (t : ℚ) : ℚ := appUp (intMass √((t ^ 2)⁻¹ : ℚ) (0 : ℚ)) k

/-- `η_ε(ℤ)`, rounded up: bisection in `[1, 1 + ⌈1/ε⌉]` for the number `t` with `ρ_(1/t)(ℤ ∖ 0) = ε`. -/
@[expose] noncomputable def etaQ (j : ℕ) (ε : ℚ) : ℚ :=
  let k := j + 5 + ⌈ε⁻¹⌉₊.size
  1 + (bisectUnit (fun u => ε < massUp (k + 1) (1 + u * ⌈ε⁻¹⌉₊) - 1) k + 2⁻¹ ^ k) * ⌈ε⁻¹⌉₊

private theorem massUp_mem (k : ℕ) {t : ℚ} (ht : (0 : ℝ) < t) :
    intMass (t : ℝ)⁻¹ 0 ≤ massUp (k + 1) t ∧ massUp (k + 1) t ≤ intMass (t : ℝ)⁻¹ 0 + 2⁻¹ ^ k := by
  have bounds := appUp_spec (intMass √((t ^ 2)⁻¹ : ℚ) (0 : ℚ)) (k + 1)
  rw [← massUp, Rat.cast_inv, Rat.cast_pow, sqrt_inv, sqrt_sq ht.le, Rat.cast_zero] at bounds
  exact bounds.imp_right (·.trans_eq (by ring))

/-- The mass `ρ_(1/t)(ℤ ∖ 0)` falls by a factor `1 - γ` from `t ≥ 1` to `(1 + γ) t`. -/
private theorem mass_le_of_le {t t' γ : ℝ} (ht : 1 ≤ t) (hγ : γ ∈ Set.Icc 0 (1 / 2)) (le : (1 + γ) * t ≤ t') :
    intMass t'⁻¹ 0 - 1 ≤ (1 - γ) * (intMass t⁻¹ 0 - 1) := by
  have summable {s : ℝ} (hs : 0 < s) : Summable fun n : ℕ => exp (-π * (((n : ℝ) + 1) ^ 2 * s ^ 2)) := by
    simpa [div_eq_mul_inv, Function.comp_def] using (gaussSummable_int (inv_pos.2 hs) 0).comp_injective
      (i := fun n : ℕ => (n + 1 : ℤ)) fun _ _ => by simp
  have gain : t ^ 2 + 2 * γ ≤ t' ^ 2 := by logs [((1 + γ) * t) ^ 2 ≤ t' ^ 2, 1 ≤ t ^ 2]
  have t'_pos : 0 < t' := by logs
  rw [intMass_inv_sub_one t'_pos, intMass_inv_sub_one (by linarith), mul_left_comm, ← tsum_mul_left (a := 1 - γ)]
  gcongr 2 * ?_
  refine (summable t'_pos).tsum_le_tsum (fun n => ?_) ((summable (by linarith)).mul_left _)
  grw [← exp_neg_two_mul_le hγ.1 hγ.2, ← exp_add, exp_le_exp]
  have one_le : 1 ≤ π * ((n : ℝ) + 1) ^ 2 := by logs
  nlinarith [mul_le_mul_of_nonneg_left gain (zero_le_one.trans one_le), hγ.1]

theorem above_etaQ (j : ℕ) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) :
    Above (8 * 2⁻¹ ^ (j + 5)) (etaQ j ε) (integerSmoothing ε) := by
  have ε_pos : (0 : ℝ) < ε := mod_cast hε
  have one_le := one_le_etaZ ε_pos (by num)
  have γ_mem : (2⁻¹ : ℝ) ^ (j + 5) ∈ Set.Icc 0 (1 / 2) := ⟨by positivity, by logs⟩
  have inv_le : (ε : ℝ)⁻¹ ≤ ⌈ε⁻¹⌉₊ := mod_cast Nat.le_ceil ε⁻¹
  rw [etaQ]
  generalize ⌈ε⁻¹⌉₊ = T at *
  set k := j + 5 + T.size
  have step_le : (2⁻¹ : ℝ) ^ k * T ≤ 2⁻¹ ^ (j + 5) := by grw [T.cast_le_two_pow_size, half_pow_add]
  have error_le : (2⁻¹ : ℝ) ^ k ≤ 2⁻¹ ^ (j + 5) * ε := by grw [← step_le, ← inv_le, inv_mul_cancel_right₀ ε_pos.ne']
  obtain ⟨nonneg, -, left, right⟩ := bisectUnit_spec (fun u => ε < massUp (k + 1) (1 + u * T) - 1) k
  generalize bisectUnit _ k = u at *
  generalize (2⁻¹ : ℝ) ^ (j + 5) = γ at *
  have lower : integerSmoothing ε ≤ (1 + (u + 2⁻¹ ^ k) * T : ℚ) := by
    refine (etaZ_le_iff ε_pos (by positivity)).2 (right.elim (fun last => ?_) fun high => ?_)
    · rw [last]
      push_cast
      have large : 3 * (ε : ℝ)⁻¹ ≤ π * (1 + 1 * T) ^ 2 := by logs
      grw [intMass_inv_le (by simp), neg_mul, exp_neg_le_inv_add_one (by positivity) large]
      field_simp
      linarith
    · rw [decide_eq_true_iff, not_lt, ← Rat.cast_le (K := ℝ), Rat.cast_sub, Rat.cast_one] at high
      linarith [(massUp_mem k (t := 1 + (u + 2⁻¹ ^ k) * T) (by positivity)).1]
  have upper : (1 + u * T : ℚ) ≤ (1 + γ) * integerSmoothing ε := by
    refine left.elim (fun zero => by simpa [zero] using by nlinarith [γ_mem.1]) fun low => le_of_not_ge fun far => ?_
    rw [decide_eq_true_iff, ← Rat.cast_lt (K := ℝ), Rat.cast_sub, Rat.cast_one] at low
    have mass_le := mul_le_mul_of_nonneg_left (isLeast_etaZ ε_pos).1.2 (by linarith [γ_mem.2] : 0 ≤ 1 - γ)
    linarith [(massUp_mem k (t := 1 + u * T) (by positivity)).2, mass_le_of_le one_le γ_mem far]
  exact ⟨lower, by logs⟩

section

/-! ### Running times -/

variable {Γ : Ctx} {j : Γ.ι → ℕ} {x ε : Γ.ι → ℚ}

derive_poly sqrtAt

@[poly] theorem poly_lnAt (hj : PolyU Γ j) (hx : Poly Γ x) : Poly Γ fun i => lnAt (j i) (x i) := by poly [lnAt, appUp]

@[poly] theorem poly_expAt (hj : PolyU Γ j) (hx : Poly Γ x) (bd : PBdR Γ fun i => x i) :
    Poly Γ fun i => expAt (j i) (x i) := by poly [expAt, appUp]

@[poly] theorem pbdR_lnAt (hx : Poly Γ x) : PBdR Γ fun i => (lnAt (j i) (x i) : ℝ) := by
  refine ((PLog.ratCast hx).abs.add .one).of_le fun i => ?_
  obtain ⟨lo, hi⟩ := lnAt_mem_add (j i) (x i)
  have := half_pow_le_one (K := ℝ) (j i)
  grind

/-- A number that is computed as a ceiling and is polynomially bounded can be written in unary. -/
theorem polyU_ceil (hx : Poly Γ x) (h : PBdR Γ fun i => x i) : PolyU Γ fun i => ⌈x i⌉₊ :=
  .of_bd hx.rat_natCeil (h.ceil.of_le fun i => (ceil_re (x i)).ge)

@[poly] theorem poly_etaQ (hj : PolyU Γ j) (hε : Poly Γ ε) : Poly Γ fun i => etaQ (j i) (ε i) := by
  have places : PolyU Γ fun i => j i + 5 + ⌈(ε i)⁻¹⌉₊.size := by poly
  have mass : Poly (Γ.ext (fun _ => ℚ) fun _ u => 0 ≤ u) fun p =>
      massUp (j p.1 + 5 + ⌈(ε p.1)⁻¹⌉₊.size + 1) (1 + p.2.1 * ⌈(ε p.1)⁻¹⌉₊) :=
    poly_appUp (BLPRS.polyA_intMass (by poly) (.const 0) fun p => by positivity [p.2.2]) (by poly)
  have found := Poly.bisectUnit
    (low := fun i u => ε i < massUp (j i + 5 + ⌈(ε i)⁻¹⌉₊.size + 1) (1 + u * ⌈(ε i)⁻¹⌉₊) - 1) (by poly) places
  dsimp only [etaQ]
  poly

end

/-! ## Proof of Proposition 22.2: the numbers, and (22.1) -/

variable {K : Type} [Field K] [LinearOrder K] [Emb K] {n k m q : ℕ}

namespace Nums

variable {α δ ε ε₁ : ℝ} (h : Nums n m q α δ ε ε₁)
include h

theorem q0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_two.trans_le h.q_ge

theorem n2 : (2 : ℝ) ≤ n := by exact_mod_cast h.two_le

theorem m1 : (1 : ℝ) ≤ m := by exact_mod_cast h.m_pos

theorem one_le_lenH : 1 ≤ lenH m δ α := P02.one_le_lenH h.m_pos h.α_pos h.α_lt h.δ_pos h.δ_le

theorem varpi_pos : 0 < varpi δ := mul_pos (by norm_num) h.δ_pos

/-- The choice of `ε`. -/
theorem le_inv : 2 * 10 ^ 5 * n ^ 3 * m * (lenH m δ α / varpi δ) ≤ ε⁻¹ := by
  have le : (epsMax n m δ α)⁻¹ ≤ ε⁻¹ := inv_anti₀ h.ε_pos h.ε_le
  rwa [epsMax, inv_div, mul_div_assoc] at le

theorem len_div : lenH m δ α ≤ lenH m δ α / varpi δ ∧ (varpi δ)⁻¹ ≤ lenH m δ α / varpi δ := by
  have varpi_le : varpi δ ≤ 1 := by linarith [h.δ_le, h.δ_pos, show varpi δ = 3 / 8 * δ from rfl]
  refine ⟨le_div_self (zero_le_one.trans h.one_le_lenH) h.varpi_pos varpi_le, ?_⟩
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right h.one_le_lenH h.varpi_pos.le

theorem one_le_len_div : 1 ≤ lenH m δ α / varpi δ := h.one_le_lenH.trans h.len_div.1

theorem small : 10 ^ 5 * (n + m + lenH m δ α / varpi δ) ≤ ε⁻¹ := by
  refine le_trans ?_ h.le_inv
  obtain ⟨hn, hm, hy⟩ := And.intro h.n2 (And.intro h.m1 h.one_le_len_div)
  generalize lenH m δ α / varpi δ = y at hy
  logs

/-- P02, proof of Proposition 22.2: the numbers `n`, `m`, `h` and `1/ϖ` are at most `1/ε`. -/
theorem numbers_le_inv : n ≤ ε⁻¹ ∧ m ≤ ε⁻¹ ∧ lenH m δ α ≤ ε⁻¹ ∧ (varpi δ)⁻¹ ≤ ε⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.small, h.n2, h.m1, h.one_le_len_div, h.len_div.1, h.len_div.2]

theorem le_inv_ε : 10 ^ 5 ≤ ε⁻¹ := by linarith [h.small, h.n2, h.m1, h.one_le_len_div]

theorem mul_ε_le : n * ε ≤ 1 / 10 ^ 5 := by logs [h.small, h.m_pos, h.one_le_len_div, h.ε_pos]

theorem ε_small : ε ≤ 1 / 10 ^ 5 := by nlinarith [h.mul_ε_le, h.n2, h.ε_pos]

theorem ε_lt : ε < 1 := h.ε_small.trans_lt (by norm_num)

theorem one_le_etaZ : 1 ≤ integerSmoothing ε := QL.one_le_etaZ h.ε_pos (by linarith [h.ε_small])

/-- A crude bound for `η_ε(ℤ)`. -/
theorem etaZ_le_inv : integerSmoothing ε ≤ ε⁻¹ / 150 := by
  have large : 10 ^ 5 ≤ ε⁻¹ := h.le_inv_ε
  refine (etaZ_mem h.ε_pos (by linarith [h.ε_small])).2.trans (sqrt_le_iff.2 ⟨by linarith, ?_⟩)
  logs [log (2.001 / ε) ≤ 2.001 * ε⁻¹]

theorem K0_le : (K0 m n : ℝ) ≤ 86 * (m * n ^ 2) := by
  logs [K0, h.two_le, ((n : ℝ) + 1) ^ 2 ≤ 2.25 * n ^ 2]

end Nums

theorem Iter.exactUp_eq (I : Iter K n) (m q : ℕ) : I.exactUp m q =
    10 * (exp (lenH m (re I.δ) (re I.α)) + integerSmoothing (re I.ε)) *
      (max (q * re I.ϱ) (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B)) / q + maxGramSchmidtNorm (fam I.B)) :=
  rfl

theorem Iter.exactUp_nonneg (I : Iter K n) (m q : ℕ) (hε : 0 < re I.ε) : 0 ≤ I.exactUp m q := by
  rw [Iter.exactUp_eq]
  positivity [etaZ_pos hε]

/-- The real parameters are rounded with errors at most `η`; `η = 0` is the printed case. -/
structure Iter.Near (I : Iter K n) (k m q : ℕ) (η : ℝ) : Prop extends I.Ok k m q where
  η_nonneg : 0 ≤ η
  η_le : η ≤ re I.ε
  arith : I.A.Good n m (re I.α) (re I.δ) η
  above_floor : Above η (re I.floor) (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B))
  above_sigmaUp : Above η (re I.sigmaUp) (√2 * integerSmoothing (re I.ε) * maxGramSchmidtNorm (fam I.B))
  within_rhoUp : Within η (re I.rhoUp) (I.exactUp m q)

/-- All numbers of Algorithm 22.1, up to rounding. -/
structure Iter.Good (I : Iter K n) (k m q : ℕ) (η : ℝ) : Prop extends I.Near k m q η, I.Counts m q

/-- The constant `C` of (22.1) and of Proposition 22.2 (b). -/
@[expose] def largeC : ℕ := 100

theorem vecCount_le (m N c : ℕ) {t : ℕ} (h : t ≤ 2 * Nat.clog 2 (32 * (N * c))) :
    vecCount m N c t ≤ 128 * m * (N * c) ^ 2 := by
  have tries_le : t ≤ 2 * (32 * (N * c)) := h.trans (Nat.mul_le_mul_left _ (Nat.clog_le_self ..))
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ tries_le)).trans_eq (by ring)

/-- The size of the batches along a segment; `u = 1/ε`, `y = h/ϖ`, `κ = K₀`. -/
private theorem ray_le {n m y b u κ θ c : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hy : 1 ≤ y) (hb : 2 ≤ b)
    (hu : 2 * 10 ^ 5 * n ^ 3 * m * y ≤ u) (κ_nonneg : 0 ≤ κ) (hκ : κ ≤ 86 * (m * n ^ 2)) (θ_nonneg : 0 ≤ θ⁻¹)
    (hθ : θ⁻¹ ≤ 16 * y ^ 2) (c_nonneg : 0 ≤ c) (hc : c ≤ 24000 * n ^ 2) :
    2 * (2 * (5 * κ ^ 2 / (θ / c) ^ 2 + 1)) ≤ (u * b) ^ 4 := by
  rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow]
  generalize θ⁻¹ = t at *
  logs

/-- The size of the batches along a path of length at most `H`; `v = ϖ`. -/
private theorem path_le {n m y b u κ v H : ℝ} (hm : 1 ≤ m) (hb : 2 ≤ b) (u_large : 10 ^ 5 ≤ u)
    (hu : 2 * 10 ^ 5 * n ^ 3 * m * y ≤ u) (_κ_nonneg : 0 ≤ κ) (hκ : κ ≤ 86 * (m * n ^ 2)) (v_nonneg : 0 ≤ v⁻¹)
    (hv : v⁻¹ ≤ y) (H_nonneg : 0 ≤ H) (hH : H ≤ u + b) (hn : 0 ≤ n) :
    2 * (5 * (2 * H ^ 2 * κ) / (v / (300 * n ^ 2)) ^ 2 + 1) ≤ (u * b) ^ 4 := by
  have y_nonneg : 0 ≤ y := v_nonneg.trans hv
  have H_le : H ≤ u * b := by logs
  rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow]
  generalize v⁻¹ = w at *
  have ratio_le : 40 * (κ * (300 * n ^ 2 * w) ^ 2) ≤ (2 * 10 ^ 5 * n ^ 3 * m * y) ^ 2 := by
    grw [hκ, hv]
    logs
  calc _ = H ^ 2 * (40 * (κ * (300 * n ^ 2 * w) ^ 2)) / 2 + 2 := by ring
    _ ≤ (u * b) ^ 2 * u ^ 2 / 2 + 2 := by grw [ratio_le, hu, H_le]
    _ ≤ (u * b) ^ 4 := by logs

namespace Iter.Near

variable {I : Iter K n} {η : ℝ} (hI : I.Near k m q η)
include hI

theorem ϱ0 : 0 < re I.ϱ := re_pos.2 hI.ϱ_pos

theorem η_small : η ≤ 1 / 10 ^ 5 := hI.η_le.trans hI.ε_small

theorem len_mem : re I.A.h ∈ Set.Icc (lenH m (re I.δ) (re I.α) - η) (lenH m (re I.δ) (re I.α) + η) :=
  ⟨by linarith [(abs_le.1 hI.arith.h).1], by linarith [(abs_le.1 hI.arith.h).2]⟩

theorem len_pos : 0 < re I.A.h := by linarith [hI.len_mem.1, hI.one_le_lenH, hI.η_small]

theorem χ_mem : 0 < re I.A.χ₀ ∧ re I.A.χ₀ ≤ 1 :=
  ⟨pos_of_mul_pos_right ((div_pos hI.α_pos (by positivity)).trans_le hI.arith.le_χ) (by linarith [hI.η_nonneg]),
    hI.arith.χ_le.trans ((div_le_self hI.α_pos.le (one_le_sqrt.2 one_le_two)).trans hI.α_lt.le)⟩

section
variable {x : K} (hx : 0 < x)
include hx

private theorem exact_s_pos : 0 < re I.α / (√(2 * n) * re x) := by positivity [hI.α_pos, hI.n2, re_pos.2 hx]

theorem s_pos : 0 < re ((I.setup q).s x) := (hI.exact_s_pos hx).trans_le (hI.arith.s x hx).1

theorem inv_s_le : 1 / re ((I.setup q).s x) ≤ √(2 * n) * re x / re I.α :=
  (one_div_le_one_div_of_le (hI.exact_s_pos hx) (hI.arith.s x hx).1).trans_eq (one_div_div ..)

/-- P02, proof of Proposition 22.2, with `r = q x`: `1/s(x) = √(2n) r / (α q) ≤ r / √2`, as `α q ≥ 2 √n`; the rounding
lowers `1/s(x)`. -/
theorem inv_s_le_div : 1 / re ((I.setup q).s x) ≤ q * re x / √2 := by
  have q_pos : (0 : ℝ) < q := hI.q0
  have x_pos : 0 < re x := re_pos.2 hx
  have root_pos : 0 < √n := sqrt_pos.2 (by linarith [hI.n2])
  calc _ ≤ √(2 * n) * re x / re I.α := hI.inv_s_le hx
    _ = √(2 * n) * (q * re x) / (re I.α * q) := by field_simp
    _ ≤ √(2 * n) * (q * re x) / (2 * √n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hI.rate
    _ = _ := by
      rw [sqrt_mul zero_le_two]
      field_simp
      rw [sq_sqrt zero_le_two]

theorem sqrt_two_div_s_le : √2 / re ((I.setup q).s x) ≤ q * re x := by
  have := (le_div_iff₀ (by positivity)).1 (hI.inv_s_le_div hx)
  rwa [one_div_mul_eq_div] at this

end

theorem q_pos : (0 : K) < q := re_pos.1 (by simpa using hI.q0)

theorem mul_rho (i) : q * I.rho q i = I.r q i := mul_div_cancel₀ _ hI.q_pos.ne'

theorem le_rho (i) : I.ϱ ≤ I.rho q i := (le_div_iff₀' hI.q_pos).2 (le_max_left ..)

theorem rho_pos (i) : 0 < I.rho q i := hI.ϱ_pos.trans_le (hI.le_rho i)

theorem r₀_pos : 0 < I.r₀ q := (mul_pos hI.q_pos hI.ϱ_pos).trans_le (le_max_left ..)

theorem rho_le (i) : I.rho q i ≤ I.rho q 0 := by
  have power_le : (3 / 4 : K) ^ i ≤ (3 / 4) ^ 0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) i.zero_le
  exact div_le_div_of_nonneg_right (max_le_max le_rfl (mul_le_mul_of_nonneg_right power_le hI.r₀_pos.le)) hI.q_pos.le

theorem le_rho_succ (i) : 3 / 4 * I.rho q i ≤ I.rho q (i + 1) := by
  have target_pos : 0 < q * I.ϱ := mul_pos hI.q_pos hI.ϱ_pos
  rw [rho, rho, ← mul_div_assoc, r, r, mul_max_of_nonneg _ _ (by norm_num), pow_succ']
  exact div_le_div_of_nonneg_right (max_le_max (by linarith) (mul_assoc ..).ge) hI.q_pos.le

omit hI [Emb K] in
theorem r_zero : I.r q 0 = I.r₀ q := by
  rw [r, pow_zero, one_mul]
  exact max_eq_right (le_max_left ..)

/-- `ϱ₀ ≤ ϱ + P₁ ‖B̃‖`, with a crude bound for `P₁`. -/
theorem rho_zero_le : re (I.rho q 0) ≤ re I.ϱ + (n + 3) * maxGramSchmidtNorm (fam I.B) := by
  have two_le_q : (2 : ℝ) ≤ q := mod_cast hI.q_ge
  have factor_le : √(log (2 * n + 4) / π) ≤ n + 3 := sqrt_le_iff.2 ⟨by positivity, by logs⟩
  have floor_le : re I.floor ≤ q * ((n + 3) * maxGramSchmidtNorm (fam I.B)) :=
    hI.above_floor.2.trans (by gcongr; linarith [hI.η_small])
  rw [rho, Iter.Near.r_zero, r₀, map_div₀, map_natCast, div_le_iff₀' hI.q0, re_max, map_mul, map_natCast, mul_add]
  exact max_le (le_add_of_nonneg_right (by positivity))
    (floor_le.trans (le_add_of_nonneg_left (by positivity [hI.ϱ0])))

/-- The rounded `ϱ₀` lies above the exact one. -/
private theorem above_rho_zero :
    Above η (re (I.rho q 0)) (max (q * re I.ϱ) (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B)) / q) := by
  have target : Above η (q * re I.ϱ) (q * re I.ϱ) := .refl hI.η_nonneg (by positivity [hI.ϱ0])
  have width := (target.max hI.above_floor hI.η_nonneg).mul_const (inv_pos.2 hI.q0).le
  rwa [Iter.rho, Iter.Near.r_zero, r₀, map_div₀, map_natCast, re_max, map_mul, map_natCast]

/-- The widths that occur are at most `ϱ⁺`; in particular `σ⁺ ≤ ϱ⁺` (P02, proof of Proposition 22.2). -/
theorem le_rhoUp : 9 * (exp (re I.A.h) * (re (I.rho q 0) + maxGramSchmidtNorm (fam I.B))) ≤ re I.rhoUp ∧
    5 * re I.sigmaUp ≤ re I.rhoUp ∧ re (I.rho q 0) ≤ re I.rhoUp := by
  have one_le_eta : 1 ≤ integerSmoothing (re I.ε) := hI.one_le_etaZ
  have gs_nonneg : 0 ≤ maxGramSchmidtNorm (fam I.B) := maxGramSchmidtNorm_nonneg _
  have rho_pos : 0 < re (I.rho q 0) := re_pos.2 (hI.rho_pos 0)
  have η_small := hI.η_small
  have η_nonneg := hI.η_nonneg
  have exp_le : exp (re I.A.h) ≤ 1.01 * exp (lenH m (re I.δ) (re I.α)) := by logs [hI.len_mem.2]
  have lower :
      9.8 * (exp (lenH m (re I.δ) (re I.α)) + integerSmoothing (re I.ε)) *
        (re (I.rho q 0) + maxGramSchmidtNorm (fam I.B)) ≤
      re I.rhoUp := by
    refine le_trans ?_ hI.within_rhoUp.1
    obtain ⟨-, rho_le⟩ := hI.above_rho_zero
    have exact_nonneg : 0 ≤ max (q * re I.ϱ) (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B)) / q := by
      positivity
    rw [exactUp_eq, mul_assoc, mul_assoc, mul_left_comm 9.8, mul_left_comm 10, mul_left_comm (1 - η)]
    gcongr _ * ?_
    nlinarith
  have sigma_le : re I.sigmaUp ≤ 1.6 * (integerSmoothing (re I.ε) * maxGramSchmidtNorm (fam I.B)) :=
    hI.above_sigmaUp.2.trans (by logs [√2 ≤ 1.5])
  exact ⟨le_trans (by logs) lower, le_trans (by logs) lower, le_trans (by logs) lower⟩

theorem rho_le_rhoUp (i) : re (I.rho q i) ≤ re I.rhoUp := (re_le_re.2 (hI.rho_le i)).trans hI.le_rhoUp.2.2

theorem rhoUp_pos : 0 < re I.rhoUp := (re_pos.2 (hI.rho_pos 0)).trans_le (hI.rho_le_rhoUp 0)

private theorem gs_div_nonneg :
    0 ≤ maxGramSchmidtNorm (fam I.B) / re I.ϱ := div_nonneg (maxGramSchmidtNorm_nonneg _) hI.ϱ0.le

theorem two_le_bits : 2 ≤ I.bits := le_logb_of_two_pow_le (k := 2) (by linarith [hI.gs_div_nonneg])

private theorem rhoUp_div_le : re I.rhoUp / re I.ϱ ≤
    20 * (n + 5) * (1 + integerSmoothing (re I.ε)) * exp (lenH m (re I.δ) (re I.α)) *
      (4 + maxGramSchmidtNorm (fam I.B) / re I.ϱ) := by
  have gs_nonneg : 0 ≤ maxGramSchmidtNorm (fam I.B) := maxGramSchmidtNorm_nonneg _
  have eta_pos : 0 < integerSmoothing (re I.ε) := etaZ_pos hI.ε_pos
  have one_le_exp : 1 ≤ exp (lenH m (re I.δ) (re I.α)) := one_le_exp (zero_le_one.trans hI.one_le_lenH)
  have first : exp (lenH m (re I.δ) (re I.α)) + integerSmoothing (re I.ε) ≤
      (1 + integerSmoothing (re I.ε)) * exp (lenH m (re I.δ) (re I.α)) := by nlinarith
  have second :
      max (q * re I.ϱ) (√(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam I.B)) / q + maxGramSchmidtNorm (fam I.B) ≤
      (n + 5) * (4 * re I.ϱ + maxGramSchmidtNorm (fam I.B)) := by
        nlinarith [hI.above_rho_zero.1, hI.rho_zero_le, hI.ϱ0, hI.n2]
  have ϱ_pos : 0 < re I.ϱ := hI.ϱ0
  rw [div_le_iff₀ ϱ_pos]
  calc _ ≤ (1 + η) * I.exactUp m q := hI.within_rhoUp.2
    _ ≤ 2 * (10 * ((1 + integerSmoothing (re I.ε)) * exp (lenH m (re I.δ) (re I.α))) *
        ((n + 5) * (4 * re I.ϱ + maxGramSchmidtNorm (fam I.B)))) := by
        rw [exactUp_eq]
        gcongr
        linarith [hI.η_small]
    _ = _ := by field_simp; ring

/-- P02, proof of Proposition 22.2: `ln (ϱ⁺/ϱ) = O(h + ln (1/ε) + b)`. -/
theorem log_rhoUp_le_add : log (re I.rhoUp / re I.ϱ) ≤ lenH m (re I.δ) (re I.α) + 2 * log (re I.ε)⁻¹ + I.bits := by
  have eta_pos : 0 < integerSmoothing (re I.ε) := etaZ_pos hI.ε_pos
  have ratio_nonneg : 0 ≤ maxGramSchmidtNorm (fam I.B) / re I.ϱ := hI.gs_div_nonneg
  have ε_pos : 0 < re I.ε := hI.ε_pos
  have rank_le : 20 * (n + 5) ≤ (re I.ε)⁻¹ := by linarith [hI.small, hI.n2, hI.m1, hI.one_le_len_div]
  have eta_le : 1 + integerSmoothing (re I.ε) ≤ (re I.ε)⁻¹ := by linarith [hI.etaZ_le_inv, hI.le_inv_ε]
  calc _ ≤ log
        ((re I.ε)⁻¹ * (re I.ε)⁻¹ * exp (lenH m (re I.δ) (re I.α)) * (4 + maxGramSchmidtNorm (fam I.B) / re I.ϱ)) :=
        log_le_log (div_pos hI.rhoUp_pos hI.ϱ0) (hI.rhoUp_div_le.trans (by gcongr))
    _ ≤ _ := by
        unfold Iter.bits
        logs

theorem log_rhoUp_le : log (re I.rhoUp / re I.ϱ) ≤ (re I.ε)⁻¹ + I.bits := by
  have log_le : log (re I.ε)⁻¹ ≤ (re I.ε)⁻¹ / 4 := by
    have large := hI.le_inv_ε
    generalize (re I.ε)⁻¹ = u at *
    logs
  linarith [hI.log_rhoUp_le_add, hI.small, hI.n2, hI.m1, hI.one_le_len_div, hI.len_div.1]

theorem rho_last [FloorRing K] {i : ℕ} (last : i + 1 = I.rounds q) : I.rho q i = I.ϱ := by
  obtain rfl : i = sInf {j | I.r q j = q * I.ϱ} := Nat.succ_injective last
  have ne : {j | I.r q j = q * I.ϱ}.Nonempty := by
    obtain ⟨j, hj⟩ :=
      exists_pow_lt_of_lt_one (div_pos (mul_pos hI.q_pos hI.ϱ_pos) hI.r₀_pos) (by norm_num : (3 / 4 : K) < 1)
    exact ⟨j, max_eq_left ((lt_div_iff₀ hI.r₀_pos).1 hj).le⟩
  rw [rho, Nat.sInf_mem ne, mul_div_cancel_left₀ _ hI.q_pos.ne']

theorem ε₀_mem [FloorRing K] : 0 < I.ε₀ q ∧ I.ε₀ q ≤ 1 / 4 := by
  have one_le_rounds : (1 : K) ≤ I.rounds q := by exact_mod_cast Nat.le_add_left ..
  have ε₁_lt : I.ε₁ < 1 := re_lt_re.1 (by simpa using hI.ε₁_lt)
  refine ⟨div_pos (re_pos.1 hI.ε₁_pos) (by linarith), ?_⟩
  rw [ε₀, div_le_iff₀ (by linarith)]
  linarith

omit hI in
/-- PAPER. P02 Algorithm 22.1: `R` is the least power of two, from `2` on, with (Discretization) for `r = q ϱ⁺`. -/
theorem _root_.QL.P02.Iter.isLeast_lgR {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Emb K] {n : ℕ} (I : Iter K n)
    (q : ℕ) (indep : Indep I.B) (nonneg : 0 ≤ I.rhoUp) :
    IsLeast {l | 1 ≤ l ∧ Fine (fam I.B) l n (q * re I.rhoUp)} (I.lgR q) := by
  have width_nonneg : 0 ≤ q * re I.rhoUp := by positivity [re_nonneg.2 nonneg]
  obtain ⟨len, dual_eq⟩ := indep.dualL
  have squared (l) (j : Fin (dualL I.B).length) :
      4 * √n * (q * re I.rhoUp) * ‖dualFamily (fam I.B) (j.cast len)‖ ≤ 2 ^ l ↔
        16 * n * (q * re I.rhoUp) ^ 2 * normSq (dualL I.B)[j] ≤ 4 ^ l := by
    rw [← norm_vecR_sq, show toSpace (dualL I.B)[j] = dualFamily (fam I.B) (j.cast len) from congrFun dual_eq j,
      ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow, mul_pow,
      sq_sqrt n.cast_nonneg, ← four_pow_eq]
    norm_num
  have longest (l : ℕ) : 16 * n * (q * re I.rhoUp) ^ 2 * (((dualL I.B).map normSq).foldr max 0 : ℚ) ≤ 4 ^ l ↔
      Fine (fam I.B) l n (q * re I.rhoUp) := by
    refine ⟨fun le j => (squared l (j.cast len.symm)).2 (le_trans ?_ le), fun fine => ?_⟩
    · gcongr
      exact Crypto.le_foldr_max (List.mem_map_of_mem (List.getElem_mem _))
    · obtain zero | mem := List.foldr_max_eq_or_mem ((dualL I.B).map normSq) 0
      · simp [zero]
      · obtain ⟨_, hb, e⟩ := List.mem_map.1 mem
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hb
        exact e ▸ (squared l j).1 (fine _)
  have le_iff (l) : I.lgR q ≤ l ↔ 1 ≤ l ∧ Fine (fam I.B) l n (q * re I.rhoUp) := by
    rw [lgR, max_le_iff, Nat.clog_le_iff_le_pow (by norm_num), ← ceil_re, Nat.ceil_le, ← longest]
    simp [map_ofNat]
  exact ⟨(le_iff _).1 le_rfl, fun l => (le_iff l).2⟩

/-- (Discretization) holds for all widths up to `q ϱ⁺`. -/
theorem fine [FloorRing K] {r : ℝ} (hr : r ≤ q * re I.rhoUp) : Fine (fam I.B) (I.lgR q) n r := fun j =>
  le_trans (by gcongr) ((I.isLeast_lgR q hI.indep (re_pos.1 hI.rhoUp_pos).le).1.2 j)

/-- P02, proof of Proposition 22.2, the choice of `I`: `4^I x ≤ max {x, 8.4 χ₀ ‖B̃‖}`. -/
theorem stages_le [FloorRing K] {x : K} (hx : 0 < x) :
    4 ^ (I.setup q).stages x * re x ≤ max (re x) (8.4 * re I.A.χ₀ * maxGramSchmidtNorm (fam I.B)) := by
  rcases Nat.eq_zero_or_eq_succ_pred ((I.setup q).stages x) with zero | succ
  · simp [zero]
  have x_pos : 0 < re x := re_pos.2 hx
  have χ_pos := hI.χ_mem.1
  have root_lt : 4 ^ ((I.setup q).stages x).pred < 2.1 * maxGramSchmidtNorm (fam I.B) * (re I.A.χ₀ / re x) := by
    have d_eq : re ((I.setup q).d x 0) = re I.A.χ₀ / re x := by rw [Setup.d, pow_zero, one_mul, map_div₀]
    exact d_eq ▸ not_le.1 (mt (Setup.stages_le_iff (P := I.setup q) hI.indep (by rw [d_eq]; positivity)).2 (by omega))
  refine le_max_of_le_right ?_
  calc 4 ^ (I.setup q).stages x * re x = 4 * 4 ^ ((I.setup q).stages x).pred * re x := by
        rw [succ, pow_succ', Nat.pred_succ]
    _ ≤ 4 * (2.1 * maxGramSchmidtNorm (fam I.B) * (re I.A.χ₀ / re x)) * re x := by gcongr
    _ = _ := by field

private theorem re_size_le {v e : K} (hv : 0 ≤ v) : (I.A.size v e : ℝ) ≤ 2 * (5 * re v / re e ^ 2 + 1) :=
  (hI.arith.size v e hv).le_two_mul (by positivity [re_nonneg.2 hv])

private theorem inv_θ₀_le :
    (re (I.setup q).θ₀)⁻¹ ≤ 16 * (lenH m (re I.δ) (re I.α) / varpi (re I.δ)) ^ 2 := by
  have varpi_pos : 0 < varpi (re I.δ) := hI.varpi_pos
  obtain ⟨-, len_le⟩ := hI.len_mem
  have len_pos : 0 < re I.A.h := hI.len_pos
  calc (re (I.setup q).θ₀)⁻¹ = (2 * re I.A.h / varpi (re I.δ)) ^ 2 := by
        rw [← inv_div, inv_pow]
        simp [Setup.θ₀, theta0, varpi, setup, map_ofNat]
    _ ≤ _ := by logs [hI.η_small, hI.one_le_lenH, re I.A.h ≤ 2 * lenH m (re I.δ) (re I.α)]

private theorem size_ray_le {c : K} (c_nonneg : 0 ≤ re c) (hc : re c ≤ 24000 * n ^ 2) :
    2 * (I.A.size (K0 m n ^ 2 : K) ((I.setup q).θ₀ / c) : ℝ) ≤ ((re I.ε)⁻¹ * I.bits) ^ 4 := by
  refine (mul_le_mul_of_nonneg_left (hI.re_size_le (sq_nonneg _)) zero_le_two).trans ?_
  rw [map_pow, map_natCast, map_div₀]
  exact ray_le hI.n2 hI.m1 hI.one_le_len_div hI.two_le_bits hI.le_inv (Nat.cast_nonneg _) hI.K0_le
    (inv_nonneg.2 (re_nonneg.2 (sq_nonneg _))) hI.inv_θ₀_le c_nonneg hc

private theorem inv_ε_le : (re I.ε)⁻¹ ≤ (re I.ε)⁻¹ * I.bits :=
  le_mul_of_one_le_right (inv_pos.2 hI.ε_pos).le (one_le_two.trans hI.two_le_bits)

/-- The numbers of vectors that are drawn for a batch are polynomially bounded in `1/ε` and `b`. -/
theorem two_mul_le_of_drawn {N : ℕ} (h : I.Drawn m N) : (2 * N : ℝ) ≤ ((re I.ε)⁻¹ * I.bits) ^ 9 := by
  have vectors_le {N c : ℕ} (h : (c : ℝ) * N ≤ ((re I.ε)⁻¹ * I.bits) ^ 4) :
      (2 * I.A.vecs m N c : ℝ) ≤ ((re I.ε)⁻¹ * I.bits) ^ 9 :=
    calc (2 * I.A.vecs m N c : ℝ) ≤ 2 * (128 * m * (N * c) ^ 2) := by
          gcongr
          exact_mod_cast vecCount_le m N c (hI.arith.tries _).2
      _ = 256 * m * (c * N) ^ 2 := by ring
      _ ≤ _ := by
          have m_le : 256 * m ≤ (re I.ε)⁻¹ * I.bits := by
            linarith [hI.small, hI.n2, hI.m1, hI.one_le_len_div, hI.inv_ε_le]
          logs [hI.m_pos]
  obtain ⟨c, hc, rfl⟩ | ⟨x, hx, le, rfl⟩ := h
  · refine vectors_le (hI.size_ray_le ?_ ?_) <;> rcases List.mem_pair.1 hc with rfl | rfl <;> simp [map_ofNat]
    nlinarith [hI.n2]
  · have re_varpi : re (varpi I.δ) = varpi (re I.δ) := by simp [varpi, map_ofNat]
    have len_nonneg : 0 ≤ re (I.A.path x) :=
      (log_nonneg (by simpa using re_le_re.2 hx.le)).trans (hI.arith.path x hx).1
    refine vectors_le ?_
    rw [Nat.cast_one, one_mul]
    refine (hI.re_size_le (by positivity)).trans ?_
    simpa only [map_pow, map_natCast, map_div₀, map_ofNat, map_mul, re_varpi] using
      path_le hI.m1 hI.two_le_bits hI.le_inv_ε hI.le_inv (Nat.cast_nonneg _) hI.K0_le (inv_nonneg.2 hI.varpi_pos.le)
        hI.len_div.2 len_nonneg (le.trans hI.log_rhoUp_le) n.cast_nonneg

/-- There is a largest number of vectors for a batch. -/
theorem exists_isGreatest_drawn : ∃ x, IsGreatest {N | I.Drawn m N} x := by
  have bounded : BddAbove {N | I.Drawn m N} := ⟨⌈((re I.ε)⁻¹ * I.bits) ^ 9⌉₊, fun N h => Nat.cast_le (α := ℝ).1
    (by linarith [hI.two_mul_le_of_drawn h, Nat.le_ceil (((re I.ε)⁻¹ * I.bits) ^ 9), N.cast_nonneg (α := ℝ)])⟩
  exact ⟨_, Nat.sSup_mem ⟨_, .inl ⟨_, List.mem_cons_self, rfl⟩⟩ bounded, fun _ => le_csSup bounded⟩

end Iter.Near

namespace Iter.Good

variable {I : Iter K n} {η : ℝ} (hI : I.Good k m q η)
include hI

theorem le_count {N : ℕ} (h : I.Drawn m N) : N ≤ I.count :=
  have ⟨_, greatest, le, _⟩ := hI.count
  (greatest.2 h).trans le

variable [FloorRing K]

theorem count_pos : 1 ≤ I.count := by
  have m_pos : 0 < m := hI.m_pos
  have len_pos : 0 < I.A.h := re_pos.1 hI.len_pos
  have θ_pos : 0 < (I.setup q).θ₀ :=
    pow_pos (div_pos (mul_pos (by norm_num) (re_pos.1 hI.δ_pos)) (mul_pos two_pos len_pos)) 2
  have K0_pos : (0 : K) < K0 m n := by
    rw [K0]
    positivity
  have size_pos : 0 < I.A.size (K0 m n ^ 2 : K) ((I.setup q).θ₀ / 240) := by
    refine (Nat.ceil_pos.2 ?_).trans_le (hI.arith.size _ _ (sq_nonneg _)).1
    positivity [re_pos.2 (pow_pos K0_pos 2), re_pos.2 (div_pos θ_pos (by norm_num : (0 : K) < 240))]
  have tries_pos : 0 < I.A.tries (I.A.size (K0 m n ^ 2 : K) ((I.setup q).θ₀ / 240) * 2) :=
    (Nat.clog_pos one_lt_two (by omega)).trans_le (hI.arith.tries _).1
  refine le_trans (Nat.succ_le_of_lt ?_) (hI.le_count (.inl ⟨_, List.mem_cons_self, rfl⟩))
  rw [Arith.vecs, vecCount]
  positivity

omit hI [FloorRing K] in
theorem re_f₀ : re I.f₀ = min (re I.ε / 2) (1 / (3072 * I.count)) := by simp [f₀, map_ofNat]

theorem f₀_pos : 0 < re I.f₀ := by
  rw [re_f₀]
  positivity [hI.count_pos, hI.ε_pos]

omit hI [FloorRing K] in
theorem f₀_le : re I.f₀ ≤ re I.ε / 2 := re_f₀.trans_le (min_le_left ..)

omit [FloorRing K] in
/-- P02, proof of Proposition 22.2: `f₀ ≤ 0.003`. -/
theorem f₀_small : re I.f₀ ≤ 0.003 := by linarith [Iter.Good.f₀_le (I := I), hI.ε_small]

theorem le_tests : 2 * (log (5 / re (I.ε₀ q)) + 2.1 * n) / re I.f₀ ≤ I.tests ∧ 0 ≤ log (5 / re (I.ε₀ q)) := by
  obtain ⟨ε₀_pos, ε₀_le⟩ := hI.ε₀_mem
  have one_le : 1 ≤ 5 / I.ε₀ q := (one_le_div ε₀_pos).2 (by linarith)
  refine ⟨hI.tests.le, log_nonneg ?_⟩
  simpa [map_ofNat] using re_le_re.2 one_le

omit [FloorRing K] in
/-- P02, proof of Proposition 22.2: the numbers `N` and `1/f₀` are polynomially bounded in `1/ε` and `b`. -/
theorem count_le : (I.count : ℝ) ≤ ((re I.ε)⁻¹ * I.bits) ^ 9 ∧ (re I.f₀)⁻¹ ≤ ((re I.ε)⁻¹ * I.bits) ^ 10 := by
  have count_le : (I.count : ℝ) ≤ ((re I.ε)⁻¹ * I.bits) ^ 9 := by
    obtain ⟨x, greatest, -, le⟩ := hI.count
    exact le_trans (mod_cast le) (hI.two_mul_le_of_drawn greatest.1)
  have inv_le : (re I.ε)⁻¹ ≤ (re I.ε)⁻¹ * I.bits := hI.inv_ε_le
  have large : 10 ^ 5 ≤ (re I.ε)⁻¹ := hI.le_inv_ε
  generalize (re I.ε)⁻¹ * I.bits = x at *
  refine ⟨count_le, ?_⟩
  rw [re_f₀]
  rcases min_choice (re I.ε / 2) (1 / (3072 * I.count)) with h | h <;> rw [h, inv_div] <;> logs [hI.ε_pos]

/-- P02 (22.1) holds if `n ≥ C ln (b/ε)`. -/
theorem large (h : largeC * log (I.bits / re I.ε) ≤ n) : I.Large := by
  obtain ⟨count_le, inv_f₀_le⟩ := hI.count_le
  have large : 10 ^ 5 ≤ (re I.ε)⁻¹ * I.bits := hI.le_inv_ε.trans hI.inv_ε_le
  rw [largeC, div_eq_inv_mul, Nat.cast_ofNat] at h
  generalize (re I.ε)⁻¹ * I.bits = x at *
  refine ⟨by logs, re_le_re.1 ?_, by logs⟩
  rw [map_pow, re_ofScientific, map_div₀, map_ofNat]
  logs [hI.f₀_pos]

end Iter.Good

end QL.P02
