/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Slopes
import Mathlib.Order.Filter.Cofinite
public import QL.Tactic.Small
import QL.Comb.Sequence

/-! # Rank and degree on a bounded lattice: slopes, the maximal and the minimal slope

`Degree α` is what P01 Section 10 uses of the saturated submodules of a lattice: the rank, the degree, and (Additivity),
(Finiteness) of Lemma 10.5 and Lemma 10.10 (a). For `a ≤ b` the quotient `b / a` is described by differences. -/

public section

namespace QL.Degree

variable {α : Type} [Lattice α] [BoundedOrder α] (D : Degree α) {a b c w : α} {t : ℝ}

/-- The slope `μ(M)` of the whole lattice. -/
@[expose] noncomputable def mu : ℝ := D.slope ⊥ ⊤

/-! ## Slopes without division -/

theorem rk_mono (h : a ≤ b) : D.rk a ≤ D.rk b := D.rk_strictMono.monotone h

theorem rk_le_top (a : α) : D.rk a ≤ D.rk ⊤ := D.rk_mono le_top

theorem eq_of_le_of_rk_eq (h : a ≤ b) (e : D.rk a = D.rk b) : a = b :=
  h.eq_or_lt.resolve_right fun h' => (D.rk_strictMono h').ne e

theorem eq_bot_of_rk (h : D.rk w = 0) : w = ⊥ := (D.eq_of_le_of_rk_eq bot_le (D.rk_bot.trans h.symm)).symm

theorem eq_top_of_rk (h : D.rk ⊤ ≤ D.rk w) : w = ⊤ := D.eq_of_le_of_rk_eq le_top ((D.rk_le_top w).antisymm h)

theorem rk_sub_pos (h : a < b) : (0 : ℝ) < (D.rk b : ℝ) - D.rk a := sub_pos.2 (Nat.cast_lt.2 (D.rk_strictMono h))

/-- The modular law of the rank in `ℝ`, times `m`: the form in which `linarith` needs it. -/
theorem mul_rk_modular (m : ℝ) (a b : α) :
    m * D.rk a + m * D.rk b = m * D.rk (a ⊓ b) + m * D.rk (a ⊔ b) := by
  rw [← mul_add, ← mul_add]
  exact congrArg _ (mod_cast D.rk_modular a b)

theorem slope_bot (a : α) : D.slope ⊥ a = D.deg a / D.rk a := by simp [slope, D.rk_bot, D.deg_bot]

theorem mu_eq : D.mu = D.deg ⊤ / D.rk ⊤ := D.slope_bot ⊤

theorem slope_le_iff (h : a < b) : D.slope a b ≤ t ↔ D.deg b - D.deg a ≤ t * ((D.rk b : ℝ) - D.rk a) :=
  div_le_iff₀ (D.rk_sub_pos h)

theorem slope_lt_iff (h : a < b) : D.slope a b < t ↔ D.deg b - D.deg a < t * ((D.rk b : ℝ) - D.rk a) :=
  div_lt_iff₀ (D.rk_sub_pos h)

theorem le_slope_iff (h : a < b) : t ≤ D.slope a b ↔ t * ((D.rk b : ℝ) - D.rk a) ≤ D.deg b - D.deg a :=
  le_div_iff₀ (D.rk_sub_pos h)

theorem slope_mul (h : a < b) : D.slope a b * ((D.rk b : ℝ) - D.rk a) = D.deg b - D.deg a :=
  div_mul_cancel₀ _ (D.rk_sub_pos h).ne'

/-- (Finiteness) for `H(W) = deg W - t rk W`. -/
theorem finite_le_sub (t c : ℝ) : {x | c ≤ D.deg x - t * D.rk x}.Finite :=
  (D.finite_le (c - |t| * D.rk ⊤)).subset fun x (h : c ≤ _) => by
    have : -t * D.rk x ≤ |t| * D.rk ⊤ := by gcongr; exacts [neg_le_abs t, D.rk_le_top x]
    change _ ≤ D.deg x
    linarith

/-- By (Finiteness) the function `H` attains a maximum on every set of saturated submodules. -/
theorem exists_max_sub (t : ℝ) {S : Set α} (hS : S.Nonempty) :
    ∃ w ∈ S, ∀ x ∈ S, D.deg x - t * D.rk x ≤ D.deg w - t * D.rk w :=
  Filter.Tendsto.exists_within_forall_ge hS (Filter.tendsto_atBot.2 fun c =>
    Filter.eventually_cofinite.2 ((D.finite_le_sub t c).subset fun _ h => le_of_not_ge h))

/-! ## The maximal and the minimal slope -/

theorem slope_le_muMaxOn (h : a < c) (h' : c ≤ b) : (D.slope a c : EReal) ≤ D.muMaxOn a b :=
  le_iSup₂ (f := fun x (_ : a < x ∧ x ≤ b) => (D.slope a x : EReal)) c ⟨h, h'⟩

theorem muMinOn_le_slope (h : a ≤ c) (h' : c < b) : D.muMinOn a b ≤ D.slope c b :=
  iInf₂_le (f := fun x (_ : a ≤ x ∧ x < b) => (D.slope x b : EReal)) c ⟨h, h'⟩

/-- The maximal slope is attained. -/
theorem exists_muMaxOn_eq (h : a < b) : ∃ c, a < c ∧ c ≤ b ∧ D.muMaxOn a b = D.slope a c := by
  set m := D.slope a b
  have hf : {x | (a < x ∧ x ≤ b) ∧ m ≤ D.slope a x}.Finite :=
    (D.finite_le_sub m (D.deg a - m * D.rk a)).subset fun x ⟨hx, hm⟩ =>
      show _ ≤ _ by linarith [(D.le_slope_iff hx.1).1 hm]
  obtain ⟨c, hc, greatest⟩ := Set.exists_max_of_finite_ge (D.slope a) (s := {x | a < x ∧ x ≤ b}) ⟨h, le_rfl⟩ hf
  exact ⟨c, hc.1, hc.2, le_antisymm (iSup₂_le fun x hx => EReal.coe_le_coe_iff.2 (greatest x hx))
    (D.slope_le_muMaxOn hc.1 hc.2)⟩

/-- The minimal slope is attained. -/
theorem exists_muMinOn_eq (h : a < b) : ∃ c, a ≤ c ∧ c < b ∧ D.muMinOn a b = D.slope c b := by
  set m := D.slope a b
  have hf : {x | (a ≤ x ∧ x < b) ∧ D.slope x b ≤ m}.Finite :=
    (D.finite_le_sub m (D.deg b - m * D.rk b)).subset fun x ⟨hx, hm⟩ =>
      show _ ≤ _ by linarith [(D.slope_le_iff hx.2).1 hm]
  obtain ⟨c, hc, least⟩ := Set.exists_min_of_finite_le (D.slope · b) (s := {x | a ≤ x ∧ x < b}) ⟨le_rfl, h⟩ hf
  exact ⟨c, hc.1, hc.2, le_antisymm (D.muMinOn_le_slope hc.1 hc.2)
    (le_iInf₂ fun x hx => EReal.coe_le_coe_iff.2 (least x hx))⟩

theorem muMaxOn_self (a : α) : D.muMaxOn a a = ⊥ := iSup₂_eq_bot.2 fun _ h => absurd h.2 h.1.not_ge

theorem muMinOn_self (a : α) : D.muMinOn a a = ⊤ := iInf₂_eq_top.2 fun _ h => absurd h.1 h.2.not_ge

theorem muMaxOn_le_iff : D.muMaxOn a b ≤ t ↔ ∀ x, a < x → x ≤ b → D.slope a x ≤ t := by
  simp only [muMaxOn, iSup_le_iff, EReal.coe_le_coe_iff, and_imp]

theorem muMaxOn_lt_iff : D.muMaxOn a b < t ↔ ∀ x, a < x → x ≤ b → D.slope a x < t := by
  refine ⟨fun h x h1 h2 => EReal.coe_lt_coe_iff.1 ((D.slope_le_muMaxOn h1 h2).trans_lt h), fun h => ?_⟩
  by_cases hab : a < b
  · obtain ⟨c, h1, h2, e⟩ := D.exists_muMaxOn_eq hab
    exact e ▸ EReal.coe_lt_coe_iff.2 (h c h1 h2)
  · exact (iSup₂_eq_bot.2 fun _ h => absurd (h.1.trans_le h.2) hab).trans_lt (EReal.bot_lt_coe t)

theorem le_muMinOn_iff : (t : EReal) ≤ D.muMinOn a b ↔ ∀ x, a ≤ x → x < b → t ≤ D.slope x b := by
  simp only [muMinOn, le_iInf_iff, EReal.coe_le_coe_iff, and_imp]

/-- `μ_max(b / a) ≤ t` without division. -/
theorem muMaxOn_le_iff_deg :
    D.muMaxOn a b ≤ t ↔ ∀ x, a ≤ x → x ≤ b → D.deg x - D.deg a ≤ t * ((D.rk x : ℝ) - D.rk a) := by
  refine D.muMaxOn_le_iff.trans ⟨fun h x h1 h2 => ?_, fun h x h1 h2 => (D.slope_le_iff h1).2 (h x h1.le h2)⟩
  rcases h1.eq_or_lt with rfl | h1
  · simp
  · exact (D.slope_le_iff h1).1 (h x h1 h2)

/-- `t ≤ μ_min(b / a)` without division. -/
theorem le_muMinOn_iff_deg :
    (t : EReal) ≤ D.muMinOn a b ↔ ∀ x, a ≤ x → x ≤ b → t * ((D.rk b : ℝ) - D.rk x) ≤ D.deg b - D.deg x := by
  refine D.le_muMinOn_iff.trans ⟨fun h x h1 h2 => ?_, fun h x h1 h2 => (D.le_slope_iff h2).2 (h x h1 h2.le)⟩
  rcases h2.eq_or_lt with rfl | h2
  · simp
  · exact (D.le_slope_iff h2).1 (h x h1 h2)

theorem semistableOn_iff_muMaxOn : D.SemistableOn a b ↔ a < b ∧ D.muMaxOn a b = D.slope a b :=
  and_congr_right fun h => by rw [← D.muMaxOn_le_iff, (D.slope_le_muMaxOn h le_rfl).ge_iff_eq']

/-- The remark after P01 Lemma 10.5: semistable if and only if `μ_min = μ`. -/
theorem semistableOn_iff_muMinOn : D.SemistableOn a b ↔ a < b ∧ D.muMinOn a b = D.slope a b := by
  refine and_congr_right fun h => ?_
  rw [← D.muMaxOn_le_iff, ← (D.muMinOn_le_slope le_rfl h).ge_iff_eq, muMaxOn_le_iff_deg, le_muMinOn_iff_deg]
  refine forall₃_congr fun x _ _ => ⟨fun _ => ?_, fun _ => ?_⟩ <;> linarith [D.slope_mul h]

/-- A quotient of rank one is semistable. -/
theorem semistableOn_of_rk (h : a ≤ b) (e : D.rk b = D.rk a + 1) : D.SemistableOn a b := by
  refine ⟨h.lt_of_ne fun e' => by simp [e'] at e, fun x h1 h2 => ?_⟩
  have above := D.rk_strictMono h1
  have below := D.rk_mono h2
  rw [D.eq_of_le_of_rk_eq h2 (by omega)]

/-- Text after P01 Lemma 10.5: `μ(c / a)` lies between `μ(b / a)` and `μ(c / b)`. -/
theorem slope_mem_uIcc (h : a < b) (h' : b < c) : D.slope a c ∈ Set.uIcc (D.slope a b) (D.slope b c) := by
  have lower_pos := D.rk_sub_pos h
  have upper_pos := D.rk_sub_pos h'
  have lower := D.slope_mul h
  have upper := D.slope_mul h'
  rw [Set.mem_uIcc, D.le_slope_iff (h.trans h'), D.slope_le_iff (h.trans h'), D.le_slope_iff (h.trans h'),
    D.slope_le_iff (h.trans h')]
  rcases le_total (D.slope a b) (D.slope b c) with le | le
  · exact .inl ⟨by linarith [mul_le_mul_of_nonneg_right le upper_pos.le],
      by linarith [mul_le_mul_of_nonneg_right le lower_pos.le]⟩
  · exact .inr ⟨by linarith [mul_le_mul_of_nonneg_right le lower_pos.le],
      by linarith [mul_le_mul_of_nonneg_right le upper_pos.le]⟩

/-! ## The slope inequality -/

/-- The slope does not fall along the canonical map `w / (w ⊓ b) → (w ⊔ b) / b`: supermodularity, which is (Images) and
(Index) of P01 Lemma 10.5 for this map (Lemma 10.10 (a)). -/
theorem slope_inf_le_slope_sup (w b : α) : D.slope (w ⊓ b) w ≤ D.slope b (w ⊔ b) := by
  have rank : (D.rk (w ⊔ b) : ℝ) - D.rk b = D.rk w - D.rk (w ⊓ b) := by linarith [D.mul_rk_modular 1 w b]
  rw [slope, slope, rank]
  exact div_le_div_of_nonneg_right (by linarith [D.supermodular w b])
    (sub_nonneg.2 (Nat.cast_le.2 (D.rk_mono inf_le_left)))

/-- P01 Lemma 10.6 for the canonical map `w / a → d / b`, whose norm is at most one and whose kernel is `(w ⊓ b) /
a`. -/
theorem le_of_slopes {d : α} (h₁ : a ≤ w) (h₂ : a ≤ b) (h₃ : w ⊔ b ≤ d) (lt : D.muMaxOn b d < D.muMinOn a w) :
    w ≤ b := by
  by_contra ne
  refine lt.not_ge ?_
  calc D.muMinOn a w ≤ D.slope (w ⊓ b) w := D.muMinOn_le_slope (le_inf h₁ h₂) (inf_lt_left.2 ne)
    _ ≤ D.slope b (w ⊔ b) := EReal.coe_le_coe_iff.2 (D.slope_inf_le_slope_sup w b)
    _ ≤ D.muMaxOn b d := D.slope_le_muMaxOn (right_lt_sup.2 ne) h₃

end QL.Degree
