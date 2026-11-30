/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Elementary.Rules
import QL.P01.Data.Low
import QL.P01.Data.Poly.Form
import QL.P01.Data.Check.Text
import QL.P01.Data.Invariants
import QL.P01.Data.Input.Place
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Num.Logs.Basic

/-! # Majorized forms in polynomial time; bit lengths of the forms that loops pass on (Lemma 17.4; Proposition D.4, Step
1, third item, and Step 2, last item) -/

public section

set_option linter.unusedSectionVars false

namespace QL

open Matrix
open scoped MatrixOrder Low

section
variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : NLat (EN k) ι)

/-- `s` is the product of a power of two and a natural number that is at most `n`. -/
@[expose] def Dyadic (n : ℕ) (s : ℚ) : Prop := ∃ (a : ℕ) (z : ℤ), a ≤ n ∧ s = a * 2 ^ z

theorem IsPow2.dyadic {s : ℚ} {n : ℕ} (h : IsPow2 s) (hn : 1 ≤ n) : Dyadic n s :=
  have ⟨z, e⟩ := h
  ⟨1, z, hn, Rat.cast_injective (α := ℝ) (by simpa using e)⟩

/-- A positive lower bound for a dyadic number bounds its denominator. -/
theorem Dyadic.den_le {s : ℚ} {n m y : ℕ} (h : Dyadic n s) (hn : n ≤ 2 ^ y) (hm : 1 ≤ 2 ^ m * s) :
    s.den ≤ 2 ^ (m + y) := by
  obtain ⟨a, z, ha, rfl⟩ := h
  have ha : (a : ℚ) ≤ 2 ^ y := mod_cast ha.trans hn
  have one_le : (1 : ℚ) ≤ 2 ^ ((m + y : ℕ) + z) := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast, pow_add, mul_assoc]
    exact hm.trans (by gcongr)
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le ((one_le_zpow_iff_right₀ one_lt_two).1 one_le)
  refine Rat.den_le_of_mul_eq (z := a * 2 ^ l) (by positivity) ?_
  push_cast
  rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero, hl, zpow_natCast]

section
variable [Enumeration ι] [Enc ι]

/-- The forms that loops pass on: majorized forms as in Definition 17.5 and forms `(φ, s T, s)`, with a dyadic bound
`s`. -/
structure NLat.Tidy (c : MForm (EN k) ι) : Prop where
  dyadic : Dyadic (8 * Fintype.card ι) c.s
  shape : c.G = (c.s : EN k) • S.T ∨ Normalized S c

/-- A majorized form of this kind with a bound `s ≤ 2^y`. -/
structure NLat.Neat (y : ℕ) (c : MForm (EN k) ι) : Prop extends S.Tidy c where
  maj : S.IsMajorized c
  le : c.s ≤ 2 ^ y

theorem Normalized.tidy [Nonempty ι] {S : NLat (EN k) ι} {c : MForm (EN k) ι} (h : Normalized S c) : S.Tidy c :=
  ⟨h.pow.dyadic (by have := Fintype.card_pos (α := ι); omega), .inr h⟩

end

variable {S} {c : MForm (EN k) ι}

/-- Proposition D.4, Step 1: the logarithm of the bound is at least `2 μ(Σ) - log rk Σ`. -/
theorem NLat.IsMajorized.le_logBound [Nonempty ι] (h : S.IsMajorized c) (ho : S.Orbits) :
    2 * S.toHermitianLattice.slopeOfLattice - Real.log (Fintype.card ι) ≤ c.logBound := by
  have hs : (0 : ℝ) < c.s := mod_cast h.s_pos
  have hr : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have := h.integral.two_mul_mu_le le_rfl (Ω := fun _ => Real.log (c.s * Fintype.card ι)) (fun e => ?_) fun v x _ => ?_
  · rw [mean_const, Real.log_mul hs.ne' hr.ne'] at this
    exact sub_le_iff_le_add.2 this
  · exact Fintype.card_ne_zero (S.rk_eq_card.symm.trans (moduleRank_eq_zero_iff.2 e))
  · rw [Real.exp_log (mul_pos hs hr), S.over v]
    exact quad_mono ((h.le v).trans (h.le_of_orbit (ho v))) x

/-- A lower bound for `s` that depends on the lattice only. -/
private theorem NLat.IsMajorized.one_le_mul [Nonempty ι] (h : S.IsMajorized c) (ho : S.Orbits) {n : ℕ}
    (hn : |S.toHermitianLattice.slopeOfLattice| ≤ n) : 1 ≤ 2 ^ (4 * n + Fintype.card ι) * c.s := by
  have h₁ := Real.exp_le_exp.2 (h.le_logBound ho)
  rw [h.exp_logBound] at h₁
  logs [h.s_pos, Fintype.card_pos (α := ι), (Fintype.card ι).lt_two_pow_self,
    neg_abs_le S.toHermitianLattice.slopeOfLattice]

end

namespace NormalBits

open Real

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : NLat (EN k) ι} {c : MForm (EN k) ι}
  {T : Matrix ι ι (EN k)} {s τ₀ ε s' : ℚ} {t : ℝ}

/-- Proof of 17.4: the coordinates of the entries of `G'` are at most `C s r |T|`, with `C = 20/3`; `t` is any bound for
`|T|`. -/
theorem abs_coord_le (h : S.IsMajorized c) (ho : S.Orbits) (hε : NormalStep S.T c.s τ₀ ε) (hs : 4 * c.s ≤ s')
    (ht : 0 ≤ t) (hT : PlaceLe (Function.uncurry S.T) t) (a b : ι) (j : Fin (2 ^ k)) :
    |(coord ((c.normal S.T ε s').G a b) j : ℝ)| ≤ 20 / 3 * (c.s * Fintype.card ι * t) := by
  have hs₀ : (0 : ℝ) < c.s := mod_cast h.s_pos
  have hr : (1 : ℝ) ≤ Fintype.card ι := mod_cast Fintype.card_pos
  have := placeLe_of_le hT (by have := h.s_pos; positivity)
    (fun v => ((h.normal hε hs).pos v).posSemidef) (totLe_smul_iff.1 (h.normal_le ho hε s').2)
  refine (QL.abs_coord_le (fun v => this v (a, b)) j).trans ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hs₀.le ht)]

omit [Nonempty ι] in
/-- Proof of 17.4: `s r |T| / ε ≤ 8 r² N |T| / τ₀`. -/
theorem div_le (hε : NormalStep T s τ₀ ε) (ht : 0 ≤ t) :
    s * Fintype.card ι * t / ε ≤ 8 * Fintype.card ι ^ 2 * 2 ^ k * t / τ₀ := by logs [hε.lt, hε.pow_ε.pos, hε.pow_τ.pos]

/-- Proof of 17.4: the coordinates of the entries of `G'` are multiples `4/3 ε z`, and the two bounds above bound
`z`. -/
theorem exists_coord_eq (h : S.IsMajorized c) (ho : S.Orbits) (hε : NormalStep S.T c.s τ₀ ε) (hs : 4 * c.s ≤ s')
    (ht : 0 ≤ t) (hT : PlaceLe (Function.uncurry S.T) t) (a b : ι) (j : Fin (2 ^ k)) : ∃ z : ℤ,
    coord ((c.normal S.T ε s').G a b) j = 4 / 3 * ε * z ∧
      |(z : ℝ)| ≤ 5 * (8 * Fintype.card ι ^ 2 * 2 ^ k * t / τ₀) := by
  obtain ⟨z, hz⟩ := c.coord_normal S.T ε s' a b j
  have h₁ := abs_coord_le h ho hε hs ht hT a b j
  have h0 := hε.pow_ε.pos
  rw [hz] at h₁
  push_cast at h₁
  rw [abs_mul, abs_of_pos (by positivity)] at h₁
  refine ⟨z, hz, le_trans ?_ (mul_le_mul_of_nonneg_left (div_le hε ht) (by norm_num))⟩
  rw [← mul_div_assoc, le_div_iff₀ h0]; linarith

/-- Proof of 17.4: `|lg ε| ≤ |lg s| + |lg τ₀| + lg(8 r N)`. -/
theorem abs_logb_le (hε : NormalStep T s τ₀ ε) (hs : 0 < s) :
    |logb 2 ε| ≤ |logb 2 s| + (|logb 2 τ₀| + logb 2 (8 * (Fintype.card ι * 2 ^ k))) := by
  have e₁ : logb 2 s + logb 2 τ₀ ≤ logb 2 (8 * (Fintype.card ι * 2 ^ k)) + logb 2 ε := by
    logs [hε.lt, hε.pow_ε.pos, hε.pow_τ.pos, Fintype.card_pos (α := ι)]
  have e₂ : logb 2 ε ≤ logb 2 s + logb 2 τ₀ := by logs [hε.le, hε.pow_ε.pos, hε.pow_τ.pos, Fintype.card_pos (α := ι)]
  have e₃ : 0 ≤ logb 2 (8 * (Fintype.card ι * 2 ^ k)) := by logs [Fintype.card_pos (α := ι)]
  rw [abs_le]
  constructor <;> linarith [le_abs_self (logb 2 s), le_abs_self (logb 2 τ₀), neg_abs_le (logb 2 s),
    neg_abs_le (logb 2 τ₀)]

theorem natAbs_eq {w : ℤ} : (w.natAbs : ℝ) = |logb 2 ((2 : ℝ) ^ w)| := by
  rw [← rpow_intCast, logb_rpow two_pos (by norm_num), Nat.cast_natAbs, Int.cast_abs]

private theorem abs_logb_le_add {x : ℚ} {m y : ℕ} (h₁ : 1 ≤ 2 ^ m * x) (h₂ : x ≤ 2 ^ y) : |logb 2 x| ≤ m + y := by
  have pos : 0 < x := by logs
  exact abs_le.2 ⟨by logs, by logs⟩

/-- Proof of 17.4, last paragraph: denominators and absolute values of the coordinates of `G'`, from bounds for
`|lg s|`, `|lg τ₀|` and `|T|`. -/
private theorem coord_le (h : S.IsMajorized c) (ho : S.Orbits) (hε : NormalStep S.T c.s τ₀ ε) (hs : 4 * c.s ≤ s')
    {n u β : ℕ} (h₁ : |logb 2 c.s| ≤ n) (h₃ : 1 ≤ 2 ^ u * τ₀) (h₄ : τ₀ ≤ 2 ^ u)
    (hT : PlaceLe (Function.uncurry S.T) (2 ^ β)) (a b : ι) (j : Fin (2 ^ k)) {W : ℕ}
    (hW : n + (u + u + (3 + (Fintype.card ι + 2 ^ k))) ≤ W) :
    (coord ((c.normal S.T ε s').G a b) j).den ≤ 2 ^ (W + 2) ∧
      |coord ((c.normal S.T ε s').G a b) j| ≤ 2 ^ (W + (W + (Fintype.card ι + β + 4))) := by
  obtain ⟨z, hz, hz'⟩ := exists_coord_eq h ho hε hs (by positivity) hT a b j
  obtain ⟨w, hw⟩ := hε.pow_ε
  have hr : (Fintype.card ι : ℝ) ≤ 2 ^ Fintype.card ι := mod_cast Nat.lt_two_pow_self.le
  have hN : (2 ^ k : ℝ) ≤ 2 ^ 2 ^ k := mod_cast Nat.lt_two_pow_self.le
  have hwW : w.natAbs ≤ W := by
    have e := abs_logb_le hε h.s_pos
    have e' := logb_le_logb_of_le one_lt_two (by positivity) (show (8 * (Fintype.card ι * 2 ^ k) : ℝ) ≤
      2 ^ (3 + (Fintype.card ι + 2 ^ k)) by rw [pow_add, pow_add]; gcongr; norm_num)
    rw [logb_pow, logb_self_eq_one one_lt_two, mul_one] at e'
    rw [hw, ← natAbs_eq] at e
    exact le_trans (mod_cast e.trans (add_le_add h₁ (add_le_add (abs_logb_le_add h₃ h₄) e'))) hW
  obtain rfl : ε = 2 ^ w := Rat.cast_injective (α := ℝ) (hw.trans (by simp))
  have hz₁ : |(z : ℝ)| ≤ 2 ^ (W + (Fintype.card ι + β + 3)) := by
    have h₅ : (τ₀ : ℝ)⁻¹ ≤ 2 ^ u := (inv_le_iff_one_le_mul₀ hε.pow_τ.pos).2 (mod_cast h₃)
    have := hε.pow_τ.pos
    calc _ ≤ 8 * (8 * (2 ^ Fintype.card ι) ^ 2 * 2 ^ 2 ^ k * 2 ^ β * 2 ^ u : ℝ) := by
          refine hz'.trans ?_
          rw [div_eq_mul_inv]
          gcongr
          norm_num
      _ = 2 ^ (u + (3 + (Fintype.card ι + 2 ^ k)) + (Fintype.card ι + β + 3)) := by ring
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
  have hz₂ : |(z : ℚ)| ≤ 2 ^ (W + (Fintype.card ι + β + 3)) := mod_cast hz₁
  have e : (2 : ℚ) ^ W * 2 ^ w = (2 ^ (W + w).toNat : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
      Int.toNat_of_nonneg (by omega)]
  have h₆ : (2 : ℚ) ^ w ≤ 2 ^ W := by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega)
  rw [hz]
  constructor
  · refine (Rat.den_le_of_mul_eq (d := 3 * 2 ^ W) (z := 4 * (2 ^ (W + w).toNat : ℕ) * z) (by positivity) ?_).trans
      (by rw [pow_add]; omega)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← e]
    push_cast
    ring
  · rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 2 * 2 ^ W * (2 : ℚ) ^ (W + (Fintype.card ι + β + 3)) := by gcongr; norm_num
      _ = _ := by ring

end NormalBits

variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι : Γ.ι → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  {c : ∀ i, MForm (EN (k i)) (ι i)} {T : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {s ε : Γ.ι → ℚ}

derive_poly leastPow2

variable (hk : PolyU Γ fun i => 2 ^ k i)
include hk

@[poly] theorem Poly.roundTo {x : ∀ i, EN (k i)} (hε : Poly Γ ε) (hx : Poly Γ x) :
    Poly Γ fun i => roundTo (ε i) (x i) :=
  (TableAlg.poly_smul hε (TableAlg.poly_smul hε.rat_inv hx).en_roundInt).congr
    fun _ => (roundTo_eq ..).symm

derive_poly MForm.ofForm given (1 : E)

section
variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} (hι : PolyEnum Γ ι)
  (hc : Poly Γ c) (hT : Poly Γ T)
include hι hc hT

/-- Lemma 17.4: the algorithm takes polynomial time. -/
@[poly] theorem Feas.normalText {pace : Pace} (hs : Poly Γ s) :
    Feas Γ (pace := pace) ans fun i => (c i).normalText (T i) (s i) := by
  poly [MForm.normalText]

@[poly] theorem Feas.normalizationText : Feas Γ ans fun i => (c i).normalizationText (T i) :=
  .step_let (by poly) (normalText hk.weaken hι.weaken hc.weaken hT.weaken .var)

end

variable [∀ i, Nonempty (ι i)] {S : ∀ i, NLat (EN (k i)) (ι i)} (hS : Poly Γ S) (orbits : ∀ i, (S i).Orbits)
include hS orbits

/-- Lemma 17.4, for families: the bit lengths of `φ` and `G'` depend on the lattice and on `|lg s|` only. -/
theorem Small.normalize (hι : PolyEnum Γ ι) {n : Γ.ι → ℕ} (hn : PBd Γ n) :
    Small Γ (fun i => Matrix (ι i) (ι i) (EN (k i)) × Matrix (ι i) (ι i) (EN (k i))) fun i p => ∃ c s',
      (S i).IsMajorized c ∧ 4 * c.s ≤ s' ∧ |Real.logb 2 c.s| ≤ n i ∧ p = (c.φ, (c.normalize (S i).T s').G) := by
  have hT := NLat.poly_T hS
  obtain ⟨m, hm, tau⟩ := exists_le_tau0 hk hι hT
  have hu := hm.add hT.leafCount
  have hW := hn.add ((hu.add hu).add ((PBd.const 3).add (hι.card_bd.add hk.bd)))
  have coords := Small.finPi hk.bd (.rat (hW.add (.const 2))
    (hW.add (hW.add ((hι.card_bd.add hT.leafCount).add (.const 4)))))
  have entries : Small Γ (fun i => EN (k i)) _ := coords.of_leafCount_le fun _ x (h : _) => ⟨coord x, h, le_rfl⟩
  have forms := Small.integralForm hk hι (NLat.poly_data hS) ((hn.add hι.card_bd).add (.const 1))
  refine (forms.prod (.matrix hι hι entries)).mono ?_
  rintro i _ ⟨c, s', h, hs, log_le, rfl⟩
  have step := normalStep_normalEps (S i).totPos h.s_pos
  constructor
  · have le := h.normal_le (orbits i) step s'
    have s_le : c.s ≤ 2 ^ n i := by
      rw [← Rat.cast_le (K := ℝ), Rat.cast_pow, Rat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.logb_le_iff_le_rpow one_lt_two (mod_cast h.s_pos)]
      exact (le_abs_self _).trans log_le
    have card_le : (Fintype.card (ι i) + 1 : ℚ) ≤ 2 ^ Fintype.card (ι i) := mod_cast Nat.lt_two_pow_self
    have s_pos := h.s_pos
    refine ⟨(S i).lat_data ▸ h.integral, _, ?_, le.1.trans le.2⟩
    rw [pow_succ', pow_add, ← mul_assoc]
    gcongr
    norm_num
  · intro a b j
    have lower : 1 ≤ 2 ^ (m i + leafCount (S i).T) * tau0 (S i).T :=
      ((inv_le_iff_one_le_mul₀' (by positivity)).1 (tau i (S i).totPos)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_add_right ..)) (tau0_pos _).le)
    have upper : tau0 (S i).T ≤ 2 ^ (m i + leafCount (S i).T) := by
      obtain ⟨v⟩ : Nonempty (Place (EN (k i))) := inferInstance
      have entry : (tau0 (S i).T : ℝ) ≤ v ((S i).T a a) := by simpa using tau0_mul_le (S i).totPos v (Pi.single a 1)
      exact_mod_cast entry.trans ((le_abs_self _).trans ((placeLe_uncurry_leafCount _ v (a, a)).trans
        (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))))
    exact
      NormalBits.coord_le h (orbits i) step hs log_le lower upper (placeLe_uncurry_leafCount _) a b j le_rfl

/-- Proof of D.4, Step 2, last item: the bit lengths of the normalized forms (Lemma 17.4) and of the forms `φ ≤ s T`
(Lemma C.6 (d)) depend on the lattice and on `y` only; the lower bound for `s` is that of Step 1. -/
theorem Small.neat (hι : PolyEnum Γ ι) {y : Γ.ι → ℕ} (hy : PBd Γ y) :
    Small Γ (fun i => MForm (EN (k i)) (ι i)) fun i => (S i).Neat (y i) := by
  obtain ⟨n, hn, hμ⟩ := PBdR.lat_mu hk hι (NLat.poly_data hS)
  simp only [NLat.lat_data] at hμ
  have hT := NLat.poly_T hS
  have hm := ((PBd.const 4).mul hn).add hι.card_bd
  have bounds := Small.rat (hm.add (hι.card_bd.add (.const 3))) hy
  have multiples := bounds.image (f := fun i (s : ℚ) => (s : EN (k i)) • (S i).T)
    (.smul_matrix ((Poly.en_one hk).weaken.field_ratCast .var) hT.weaken)
  have plain := (Small.integralForm hk hι (NLat.poly_data hS) hy).prod multiples
  refine ((plain.or (.normalize hk hS orbits hι (hm.add hy))).prod bounds).of_leafCount_le fun i c hc => ?_
  have card : 8 * Fintype.card (ι i) ≤ 2 ^ (Fintype.card (ι i) + 3) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have bound := And.intro (hc.dyadic.den_le card (hc.maj.one_le_mul (orbits i) (hμ i)))
    ((abs_of_pos hc.maj.s_pos).trans_le hc.le)
  refine ⟨((c.φ, c.G), c.s), ⟨hc.shape.imp (fun e => ?_) fun normalized => ?_, bound⟩, (add_assoc ..).ge⟩
  · exact ⟨⟨(S i).lat_data ▸ hc.maj.integral, c.s, hc.le, e ▸ hc.maj.le⟩, _, bound, e⟩
  · obtain ⟨c₀, h₀, -, h₄, e⟩ := normalized_iff.1 normalized
    refine ⟨c₀, c.s, h₀, h₄, ?_, Prod.ext (congrArg MForm.φ e :) (congrArg MForm.G e)⟩
    exact_mod_cast NormalBits.abs_logb_le_add (h₀.one_le_mul (orbits i) (hμ i))
      (le_trans (by linarith [h₀.s_pos]) hc.le)

end QL
