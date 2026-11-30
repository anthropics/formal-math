/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Maps.Under
public import QL.P01.Descent.Step
import QL.P01.Constants
public import QL.P01.Maps.Text
import QL.P01.Weyl.Dim
import QL.P01.Shape.Basic
import QL.P01.DescentSetup.Forms
import QL.P01.Weyl.Tab
import QL.Num.Logs.Basic

/-! # The improvement procedure on `L_{m,g}` (Theorem 22.4; (Improvement) of Proposition 17.9)

The trusted form of the results of Section 22 on its algorithms is `Descent.Results`. -/

public section

namespace QL.Descent

open Alg Shape Square Real
open scoped ENNReal

/-! ## The number `Θ` of Definition 22.2 satisfies the lower bounds of Section 22 -/

section Theta

variable {N δ D g j R : ℕ} {a₀ Θ : ℝ} (hN : 1 ≤ N) (h0 : 0 < g) (hg : g < δ) (hj : 4 ≤ 2 * j) (hD : 2 * j ≤ D)
  (hR : 1 ≤ R) (hR' : R ≤ (3 * j) ^ tg δ g)

include hN h0 hg hj hD hR hR' in
/-- The text after Convention 22.3: `log n_Z = O(δ² log(δ m))` and `rk Σ ≤ (3j)^{t_g}` give bounds by powers of `Δ`. -/
private theorem small : Small N (tg δ g) R (nZ δ (2 * j)) (cLow δ) (Delta N δ D) := by
  have hδ : 2 ≤ δ := by omega
  have four_le := hj.trans hD
  have le_Δ := le_Delta hN hδ four_le
  have one_le_N : (1 : ℝ) ≤ N := mod_cast hN
  have tg_le : 4 * tg δ g ≤ δ ^ 2 := four_mul_tg_le
  have N_le : N ≤ Delta N δ D := by linarith [mul_le_Delta (N := N) hδ four_le]
  have pow_le : 2 ^ δ ^ 2 ≤ Delta N δ D :=
    calc (2 : ℝ) ^ δ ^ 2 = 2 ^ δ ^ 2 * 1 * 1 := by ring
      _ ≤ 2 ^ δ ^ 2 * N * 2 := by gcongr; exact one_le_two
      _ ≤ _ := two_mul_le_Delta four_le
  have logb_le : logb 2 D ≤ Delta N δ D := le_mul_of_one_le_left (zero_le_two.trans (two_le_lg four_le))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) one_le_N)
  have sq_le : (δ : ℝ) ^ 2 ≤ Delta N δ D := le_trans (mod_cast Nat.lt_two_pow_self.le) pow_le
  have log_le : log (δ * (2 * j : ℕ)) ≤ 2 * Delta N δ D :=
    calc _ ≤ log (δ * D) := by gcongr
      _ = log δ + log D := log_mul (by positivity) (by positivity)
      _ ≤ δ ^ 2 + logb 2 D := by gcongr <;> logs
      _ ≤ _ := by linarith
  have mul_le : δ ^ 2 * log (δ * (2 * j : ℕ)) ≤ 2 * Delta N δ D ^ 2 :=
    (mul_le_mul_of_nonneg_left log_le (sq_nonneg _)).trans (by nlinarith)
  have cube : 32 * Delta N δ D ^ 2 ≤ Delta N δ D ^ 3 := by rw [pow_succ' _ 2]; gcongr
  have cLow_eq : (cLow δ : ℝ) = (2 ^ δ ^ 2) ^ 10 := by rw [cLow, mul_comm, pow_mul, Nat.cast_pow, Nat.cast_pow]; rfl
  refine ⟨le_Δ, hN, Nat.pow_pos (by positivity), hR, N_le, ?_, cLow_eq.trans_le (by gcongr), ?_, ?_⟩
  · rw [cLow_eq, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  · calc log (N * nZ δ (2 * j)) = log N + 8 * (δ ^ 2 * log (δ * (2 * j : ℕ))) := by
          rw [log_mul (by positivity) (by unfold nZ; positivity), log_nZ, mul_assoc]
      _ ≤ Delta N δ D + 8 * (2 * Delta N δ D ^ 2) := by gcongr; exact (log_le_self N.cast_nonneg).trans N_le
      _ ≤ _ := by nlinarith
  · calc log R ≤ log ((3 * j : ℕ) ^ tg δ g) := by gcongr; exact_mod_cast hR'
      _ = tg δ g * log (3 * j : ℕ) := log_pow ..
      _ ≤ δ ^ 2 * log (δ * (2 * j : ℕ)) := by
          have t_le : (tg δ g : ℝ) ≤ δ ^ 2 := mod_cast (show tg δ g ≤ δ ^ 2 by omega)
          have three_le : ((3 * j : ℕ) : ℝ) ≤ δ * (2 * j : ℕ) := mod_cast (show 3 * j ≤ δ * (2 * j) by nlinarith)
          have j_pos : 0 < j := by omega
          gcongr
      _ ≤ _ := by linarith [sq_nonneg (Delta N δ D)]

/-- PAPER. The text after Convention 22.3: `a_0`, `Θ_0(N, n_Z)`, `log(N n_Z)` and `log rk Σ` are at most `c Δ^c`, for
`c = 181`; here `R = rk Σ ≤ (3j)^{t_g}`. -/
theorem small_le (hN : 1 ≤ N) (h0 : 0 < g) (hg : g < δ) (hj : 4 ≤ 2 * j) (hD : 2 * j ≤ D) (hR : 1 ≤ R)
    (hR' : R ≤ (3 * j) ^ tg δ g) (ha : Near a₀ (Const.Ca * Theta0 N N ^ 4)) :
    ∀ x ∈ [a₀, Theta0 N (nZ δ (2 * j)), logb 2 (N * nZ δ (2 * j)), logb 2 R], x ≤ 181 * Delta N δ D ^ 181 := by
  have small := small hN h0 hg hj hD hR hR'
  have one_le : 1 ≤ Delta N δ D := by linarith [small.le_Δ]
  have pow_le {n : ℕ} (hn : n ≤ 181) : Delta N δ D ^ n ≤ 181 * Delta N δ D ^ 181 :=
    (pow_le_pow_right₀ one_le hn).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have binary {x : ℝ} (h : log x ≤ Delta N δ D ^ 3) : logb 2 x ≤ 181 * Delta N δ D ^ 181 := by
    have cube : Delta N δ D ^ 3 ≤ Delta N δ D ^ 181 := pow_le_pow_right₀ one_le (by norm_num)
    rw [logb, div_le_iff₀ (log_pos one_lt_two)]
    nlinarith [log_two_gt_d9, pow_pos (one_pos.trans_le one_le) 181]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨(Const.a₀_le_Delta_pow hN (by omega) (hj.trans hD) ha).trans (pow_le le_rfl),
    small.Theta0_le.trans (pow_le (by norm_num)), binary small.log_mul_le, binary small.log_R_le⟩

/-- PAPER. The text after Definition 22.2: the lower bounds for `Θ`, among them `Θ ≥ 2^{δ²} a_0`, follow from
`Θ^{1/8} ≥ c Δ^c`, for `c = 87/4`. -/
theorem large_of_root (hN : 1 ≤ N) (h0 : 0 < g) (hg : g < δ) (hj : 4 ≤ 2 * j) (hD : 2 * j ≤ D) (hR : 1 ≤ R)
    (hR' : R ≤ (3 * j) ^ tg δ g) (ha : Near a₀ (Const.Ca * Theta0 N N ^ 4)) (pow : IsPow2 Θ)
    (root : 87 / 4 * Delta N δ D ^ (87 / 4 : ℝ) ≤ Θ ^ (1 / 8 : ℝ)) :
    2 ^ δ ^ 2 * a₀ ≤ Θ ∧ Large N (tg δ g) R (nZ δ (2 * j)) (cLow δ) a₀ Θ := by
  have one_le_N : (1 : ℝ) ≤ N := mod_cast hN
  have small := small hN h0 hg hj hD hR hR'
  have one_le_Δ : 1 ≤ Delta N δ D := by linarith [small.le_Δ]
  have one_le_a₀ : 1 ≤ a₀ := le_trans (one_le_mul_of_one_le_of_one_le (mod_cast le_trans (by norm_num) Const.six_le_Ca)
    (one_le_pow₀ (by linarith [le_Theta0 one_le_N one_le_N]))) ha.le
  have mul_le := Const.two_pow_mul_le_of_root hN (by omega) (hj.trans hD) ha pow.pos.le root
  have pow_le : Delta N δ D ^ 152 ≤ Θ :=
    calc _ ≤ Delta N δ D ^ 174 := pow_le_pow_right₀ one_le_Δ (by norm_num)
      _ ≤ 2 ^ 33 * Delta N δ D ^ 174 := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ Θ := Const.pow_le_of_root (by linarith) pow.pos.le root
  exact ⟨mul_le, small.large pow_le pow one_le_a₀
    ((le_mul_of_one_le_left ha.pos.le (one_le_pow₀ one_le_two)).trans mul_le)⟩

/-- PAPER. Definition 22.2, last sentence: for `Θ ≃ Δ^{C_Θ}` the lower bounds hold, for all `0 < g < δ`, `4 ≤ 2j ≤ D`
and `R = rk Σ ≤ (3j)^{t_g}`. -/
theorem large_of_near (hN : 1 ≤ N) (h0 : 0 < g) (hg : g < δ) (hj : 4 ≤ 2 * j) (hD : 2 * j ≤ D) (hR : 1 ≤ R)
    (hR' : R ≤ (3 * j) ^ tg δ g) (ha : Near a₀ (Const.Ca * Theta0 N N ^ 4)) (hΘ : Near Θ (Delta N δ D ^ Const.CTheta)) :
    Large N (tg δ g) R (nZ δ (2 * j)) (cLow δ) a₀ Θ :=
  (large_of_root hN h0 hg hj hD hR hR' ha hΘ.pow (Const.root_le hN (by omega) (hj.trans hD) hΘ.le)).2

end Theta

/-! ## The rule -/

variable {k δ g j D : ℕ} (U : LatData (EN k) (Fin δ)) (P : Par)

theorem under_text {m : ℕ} (hg : g ≤ δ) (y : SST (m • ω δ g) → EN k) :
    (Under.of U).text y = Maps.underText hg y := dite_eq_left hg

variable [Part3.Apps] [Pow2Rule]

instance (hg : g ∈ Set.Ioo 0 δ) : (calculus U hg j).Lined (under := .of U) :=
  letI : Under k (SST ((2 * j) • ω δ g)) (Fin δ) := .of U
  ⟨fun y h0 => under_text U hg.2.le y ▸ (Maps.plain_underText hg.2.le y).congr (Maps.underLine_span _ h0).symm⟩

variable {U P} {c : MForm (EN k) (SST ((2 * j) • ω δ g))}
  {cs : ∀ α : Pset δ g j, MForm (EN k) (SST (nuOf g (2 * j) α.1))} {x : ℚ}

namespace Input

/-- The dimensions of the sampling instances are at most `N (2D + 1)^{δ(δ-1)/2}`. -/
theorem dimLe_of (hg : g ∈ Set.Ioo 0 δ) (hD : 2 * j ≤ D) :
    (calculus U hg j).DimLe (2 ^ k * (1 + 2 * D) ^ (δ * (δ - 1) / 2)) := by
  have e {ν : Shape δ} (hν : ν.cols ≤ 2 * D) : 2 ^ k * Fintype.card (SST ν) ≤ 2 ^ k * (1 + 2 * D) ^ (δ * (δ - 1) / 2) :=
    Nat.mul_le_mul_left _ (dimV_eq_card ν ▸ (dimV_le ν).trans (Nat.pow_le_pow_left (by omega) _))
  exact ⟨e (by rw [cols_smul, cols_ω hg.1 hg.2.le]; omega),
    fun α _ => ⟨(dimV_pos _).trans_eq (dimV_eq_card _), e ((cols_nuOf_le hg.1 hg.2 α.1.mem).trans (by omega))⟩⟩

variable (h : Input U D g j c cs x)
include h

theorem valid [Pow2Rule.Sound] : (calculus U h.mem j).Valid := valid_calculus U h.mem j (by have := h.four_le; omega)

theorem large [Pow2Rule.Sound] (hP : P.For k δ D) : (calculus U h.mem j).Large P.a₀ P.Θ :=
  large_of_near Nat.one_le_two_pow h.mem.1 h.mem.2 h.four_le h.le (one_le_two.trans h.valid.two_le_card) h.valid.card_le
    hP.a₀ hP.theta

theorem pos : 0 < x := by exact_mod_cast h.pow.pos

theorem onEven : (calculus U h.mem j).Pieces (onEven h.mem cs) x := by
  have e (α) (hα : α ≠ ⊥) : Descent.onEven h.mem cs α = cs (psetEquiv h.mem j ⟨α, hα⟩) := dite_eq_right hα
  refine ⟨fun α hα => ?_, le_trans (le_of_eq ?_) h.hyp⟩
  · rw [e α hα]
    exact h.pieces (psetEquiv h.mem j ⟨α, hα⟩)
  · rw [Finset.sum_subtype (p := (· ≠ ⊥)) _ (by simp)]
    refine Fintype.sum_equiv (psetEquiv h.mem j) _ _ fun α => ?_
    rw [calculus_w, e α.1 α.2]
    rfl

theorem descentOn_eq : descentOn U P g j c cs x =
    (calculusText U h.mem j).bind fun C => C.descent (under := .of U) P (Descent.onEven h.mem cs) x c :=
  dite_eq_left h.mem

variable (hP : P.For k δ D)
include hP

omit h hP in
/-- Proof of Theorem 22.4, first assertion; the trusted forms are `Scene.Descends.out` and, for Proposition 17.9,
`descent_rule`. -/
theorem descentOn_sure [Pow2Rule.Sound] (h : Input U D g j c cs x) (hP : P.For k δ D) :
    Sure ⊤ (descentOn U P g j c cs x) (Sum.elim
    (fun c' => (U.weylN _).IsMajorized c' ∧ Normalized (U.weylN _) c' ∧ c'.logBound ≤ log x + 22 * log P.Θ)
    fun S => moduleRank (U.lat.saturatedCut S).1 = g ∧
      log x ≤ 2 * (2 * j : ℕ) * U.lat.metric.degree (U.lat.saturatedCut S).1) :=
  h.descentOn_eq ▸ (plain_calculusText U h.mem).sure_bind
    (Calculus.descent_sure (under := .of U) h.valid (h.large hP) h.maj h.onEven h.pos)

/-- Proof of Theorem 22.4, last assertion: the calls. -/
theorem descentOn_asks [Pow2Rule.Sound] :
    Asks ⊤ (descentOn U P g j c cs x) (P.Calls k (2 ^ k * (1 + 2 * D) ^ (δ * (δ - 1) / 2))) :=
  h.descentOn_eq ▸ (plain_calculusText U h.mem).asks_bind
    (Calculus.descent_asks (under := .of U) h.valid (h.large hP) h.maj h.onEven (dimLe_of h.mem h.le))

theorem descentOn_wp [Pow2Rule.Sound] {p : (Two (EN k)).Query → ℝ≥0∞} {τ y : ℝ≥0∞} (hp : ∀ q, p q ≤ y) :
    (descentOn U P g j c cs x).wp ((gaussTwo P.a₀).fn p) τ 0 ≤ ENNReal.ofReal (2 + max 0 (c.logBound - log x)) *
      ((6 + 3 * numRounds P.Θ (dimV ((2 * j) • ω δ g)) + 3 * Fintype.card (AlphaEven h.mem (2 * j)) +
        32 * dimV ((2 * j) • ω δ g)) * (τ + y)) := by
  rw [h.descentOn_eq, wp_bind, (plain_calculusText U h.mem).wp, dimV_eq_card]
  exact Calculus.descent_wp (under := .of U) h.valid (h.large hP) h.maj h.onEven h.pos hp

end Input

/-- Proof of Lemma 22.13 (c) for `L_{m,g}`: a line that passes the tests of 2 (e) is `(∧^g W)^{⊗ m}` for the `W` that is
returned; for its rank and degree see `Calculus.Valid.lineTest`. -/
theorem cut_eq_flagLine [Pow2Rule.Sound] (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    {J : Submodule (EN k) (SST ((2 * j) • ω δ g) → EN k)}
    (hJ : (calculus U hg j).LineTest x J ((U.weyl _).lat.intersection J)) : (U.weyl _).lat.intersection J =
      flagLineFull ((2 * j) • ω δ g) fun _ => U.lat.saturatedCut ((calculus U hg j).under J) := by
  obtain ⟨y, h0, rfl⟩ := exists_eq_span_singleton hJ.finrank_eq
  have flag := (valid_calculus U hg j hj).flag_of_pure y h0 (hJ.pure y (Submodule.mem_span_singleton_self y))
  exact (line_eq_of_isFlagSS U hg (by omega) h0 flag).2

end QL.Descent
