/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Course.Plain
public import QLStatement.P01.Three.Descent
import QL.P01.Major.Basic
import QL.P01.Data.Input.Checks
import QL.Num.Logs.Basic
import QL.Analysis.Matrix.OpNorm
public import QL.P01.Data.Poly.Mod
import QL.Poly.Tactic.Enc.Derive
import QL.P01.Data.Input.Bits
import QL.LinAlg.Positive.Sup

/-! # Normalization of majorized forms (Lemma 17.4, Definition 17.5); encodings -/

public section

namespace QL

open Matrix
open scoped MatrixOrder

/-- `leastPow2 x` is the least power of two that is at least `x`. -/
theorem leastPow2_spec {x : ℚ} (hx : 0 < x) : IsPow2 (leastPow2 x) ∧ x ≤ leastPow2 x ∧ leastPow2 x < 2 * x :=
  ⟨⟨_, by rw [leastPow2]; push_cast; rfl⟩, Int.self_le_zpow_clog one_lt_two x, Int.zpow_clog_lt_mul one_lt_two hx⟩

/-! ## One step of rounding -/

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Definition 17.5: `(φ, G', s')` with `G' = 4/3 G₂`, where `G₂` is `G₁ = G + s T` rounded to multiples of `ε`. -/
@[expose] noncomputable def MForm.normal (c : MForm (EN k) ι) (T : Matrix ι ι (EN k)) (ε s' : ℚ) : MForm (EN k) ι :=
  ⟨c.φ, (4 / 3 : EN k) • (c.G + (c.s : EN k) • T).map (roundTo ε), s'⟩

/-- The power of two `ε` with `s τ₀ / 8 < r N ε ≤ s τ₀ / 4` (proof of Lemma 17.4). -/
@[expose] noncomputable def normalEps (T : Matrix ι ι (EN k)) (s : ℚ) : ℚ :=
  2 ^ Int.log 2 (s * tau0 T / (4 * (Fintype.card ι * 2 ^ k)))

/-- Lemma 17.4: the algorithm; Definition 17.5: the majorized form with the bound `s'`. -/
@[expose] noncomputable def MForm.normalize (c : MForm (EN k) ι) (T : Matrix ι ι (EN k)) (s' : ℚ) : MForm (EN k) ι :=
  c.normal T (normalEps T c.s) s'

/-- Definition 17.5: the normalization. -/
@[expose] noncomputable def MForm.normalization (c : MForm (EN k) ι) (T : Matrix ι ι (EN k)) : MForm (EN k) ι :=
  c.normalize T (leastPow2 (4 * c.s))

theorem plain_tauText {S : Interface} [Enumeration ι] [Enc ι] (T : Matrix ι ι (EN k)) :
    (tauText (S := S) T).Plain (tau0 T) :=
  .step_bind (.step_bind .step)

theorem MForm.plain_normalText {S : Interface} [Enumeration ι] [Enc ι] (c : MForm (EN k) ι) (T s') :
    (c.normalText (S := S) T s').Plain (c.normalize T s') :=
  .step_bind ((plain_tauText T).bind (.step_bind (.step_bind .step)))

theorem MForm.plain_normalizationText {S : Interface} [Enumeration ι] [Enc ι] (c : MForm (EN k) ι) (T) :
    (c.normalizationText (S := S) T).Plain (c.normalization T) := .step_bind (c.plain_normalText ..)

theorem abs_roundTo_sub_le {ε : ℚ} (hε : 0 < ε) (x : EN k) (v : Place (EN k)) :
    |v (roundTo ε x - x)| ≤ 2 ^ k * ε := by
  have : roundTo ε x - x = ε • (roundInt (ε⁻¹ • x) - ε⁻¹ • x) := by rw [smul_sub, smul_inv_smul₀ hε.ne', roundTo_eq]
  have hε' : (0 : ℝ) < ε := mod_cast hε
  rw [this, map_rat_smul, map_sub, Rat.smul_def, abs_mul, abs_of_pos hε', mul_comm, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (abs_sub_roundInt_le _ v) hε'.le

/-- A symmetric matrix of size `r` with entries at most `e` in absolute value is at most `r e` times the identity. -/
private theorem le_smul_one_of_abs_le {D : Matrix ι ι ℝ} (hD : D.IsSymm) {e : ℝ} (he : 0 ≤ e) (h : ∀ i j, |D i j| ≤ e) :
    D ≤ (Fintype.card ι * e) • (1 : Matrix ι ι ℝ) := le_of_quad hD (isSymm_one.smul _) fun x => by
  rw [map_smul, Pi.smul_apply, quad_one]
  exact (le_abs_self _).trans ((abs_quad_le D x).trans (mul_le_mul_of_nonneg_right
    ((l2_opNorm_le_frob D).trans (frob_le_card_mul he h)) (dotProduct_self_star_nonneg x)))

/-- The numbers in the proof of Lemma 17.4: `τ₀` is a lower bound for the eigenvalues of the `T_v`, and `ε` is the power
of two with `s τ₀ / 8 < r N ε ≤ s τ₀ / 4`. -/
structure NormalStep (T : Matrix ι ι (EN k)) (s τ₀ ε : ℚ) : Prop where
  pow_τ : IsPow2 τ₀
  le_T : ∀ v : Place (EN k), (τ₀ : ℝ) • (1 : Matrix ι ι ℝ) ≤ T.map v
  pow_ε : IsPow2 ε
  lt : s * τ₀ / 8 < Fintype.card ι * 2 ^ k * ε
  le : Fintype.card ι * 2 ^ k * ε ≤ s * τ₀ / 4

/-- PAPER. Proof of Lemma 17.4: for `x = s τ₀ > 0` and `n = r N > 0` there is exactly one power of two `ε` with
`x / 8 < n ε ≤ x / 4`; the text `normalText` takes it. -/
theorem existsUnique_eps {x n : ℚ} (hx : 0 < x) (hn : 0 < n) (ε : ℚ) :
    IsPow2 ε ∧ x / 8 < n * ε ∧ n * ε ≤ x / 4 ↔ ε = 2 ^ Int.log 2 (x / (4 * n)) := by
  have size_pos : 0 < 4 * n := by positivity
  have greatest : x / (4 * n) < 2 ^ Int.log 2 (x / (4 * n)) * 2 :=
    (Int.lt_zpow_succ_log_self one_lt_two _).trans_eq (zpow_add_one₀ two_ne_zero _)
  have below : 2 ^ Int.log 2 (x / (4 * n)) ≤ x / (4 * n) := Int.zpow_log_le_self one_lt_two (by positivity)
  rw [div_lt_iff₀ size_pos] at greatest
  rw [le_div_iff₀ size_pos] at below
  generalize Int.log 2 (x / (4 * n)) = z at *
  refine ⟨fun ⟨⟨m, hm⟩, lt, le⟩ => ?_, fun e => e ▸ ⟨⟨z, by simp⟩, by linarith, by linarith⟩⟩
  obtain rfl : ε = 2 ^ m := Rat.cast_injective (α := ℝ) (by simp [hm])
  have close {a b : ℤ} (h : n * 2 ^ a < n * (2 ^ b * 2)) : a < b + 1 := by
    rw [← zpow_add_one₀ two_ne_zero] at h
    exact (zpow_lt_zpow_iff_right₀ one_lt_two).1 (lt_of_mul_lt_mul_left h hn.le)
  rw [show m = z by have := close (a := m) (b := z) (by linarith); have := close (a := z) (b := m) (by linarith); omega]

theorem normalStep_normalEps [Nonempty ι] {T : Matrix ι ι (EN k)} (hT : TotPos T) {s : ℚ} (hs : 0 < s) :
    NormalStep T s (tau0 T) (normalEps T s) :=
  have τ_pos : 0 < tau0 T := mod_cast (isPow2_tau0 T).pos
  have ⟨pow, lt, le⟩ := (existsUnique_eps (mul_pos hs τ_pos) (by positivity) (normalEps T s)).2 rfl
  ⟨isPow2_tau0 T, tau0_le hT, pow, lt, le⟩

namespace NLat.IsMajorized

variable {S : NLat (EN k) ι} {c : MForm (EN k) ι} {τ₀ ε s' : ℚ}

omit [DecidableEq ι] in
private theorem map_add_smul (S : NLat (EN k) ι) (c : MForm (EN k) ι) (v : Place (EN k)) :
    (c.G + (c.s : EN k) • S.T).map v = c.G.map v + (c.s : ℝ) • S.T.map v := by
  rw [Matrix.map_add _ (map_add v), map_smul_ringHom, map_ratCast]

/-- Proof of Lemma 17.4: `G ≤ G₁`. -/
theorem le_add_smul (h : S.IsMajorized c) : TotLe c.G (c.G + (c.s : EN k) • S.T) := fun v =>
  map_add_smul S c v ▸ le_add_of_nonneg_right ((S.totPos v).posSemidef.smul (mod_cast h.s_pos.le)).nonneg

/-- Proof of Lemma 17.4: `s T ≤ G₁`. -/
private theorem smul_le_add (h : S.IsMajorized c) (v : Place (EN k)) :
    (c.s : ℝ) • S.T.map v ≤ (c.G + (c.s : EN k) • S.T).map v :=
  map_add_smul S c v ▸ le_add_of_nonneg_left (h.pos v).posSemidef.nonneg

/-- Proof of Lemma 17.4: `G₁ ≤ s (r + 1) T`, by 17.2 (a). -/
private theorem add_le_smul (h : S.IsMajorized c) (ho : S.Orbits) (v : Place (EN k)) :
    (c.G + (c.s : EN k) • S.T).map v ≤ (c.s * (Fintype.card ι + 1) : ℝ) • S.T.map v :=
  map_add_smul S c v ▸ (add_le_add_left (h.le_of_orbit (ho v)) _).trans_eq (by module)

/-- Proof of Lemma 17.4: `‖G₁‖_P ≤ 2 s`. -/
private theorem supForm_add_le (h : S.IsMajorized c) (v : Place (EN k)) :
    supForm (S.P v) ((c.G + (c.s : EN k) • S.T).map v) ≤ 2 * c.s := by
  refine QL.supForm_le (mod_cast (mul_pos two_pos h.s_pos).le) fun p hp => ?_
  simp only [map_add_smul, hermitianProduct_smul, map_add, Pi.add_apply, S.unit v p hp]
  linarith [h.herm_le hp]

/-- Proof of Lemma 17.4: `G₁ ≤ G' ≤ 5/3 G₁`, from the display `±(G₂ - G₁) ≤ (r N ε / τ₀) T ≤ s T / 4 ≤ G₁ / 4`. -/
theorem normal_between (h : S.IsMajorized c) (hε : NormalStep S.T c.s τ₀ ε) (s' : ℚ) :
    TotLe (c.G + (c.s : EN k) • S.T) (c.normal S.T ε s').G ∧
      TotLe (c.normal S.T ε s').G ((5 / 3 : EN k) • (c.G + (c.s : EN k) • S.T)) := by
  have hG := (h.le_add_smul.totPos h.pos).isSymm
  have lower := h.smul_le_add
  simp only [MForm.normal]
  generalize c.G + (c.s : EN k) • S.T = G at hG lower
  have display (v : Place (EN k)) {D : Matrix ι ι ℝ} (hD : D.IsSymm) (entries : ∀ i j, |D i j| ≤ 2 ^ k * ε) :
      D ≤ (1 / 4 : ℝ) • G.map v :=
    have τ_pos := hε.pow_τ.pos
    have ε_pos := hε.pow_ε.pos
    calc D ≤ (Fintype.card ι * (2 ^ k * ε) : ℝ) • 1 := le_smul_one_of_abs_le hD (by positivity) entries
      _ ≤ (Fintype.card ι * (2 ^ k * ε) / τ₀ : ℝ) • S.T.map v := by
        rw [← div_mul_cancel₀ (Fintype.card ι * (2 ^ k * ε) : ℝ) hε.pow_τ.pos.ne', mul_smul, mul_div_cancel_right₀ _
          hε.pow_τ.pos.ne']
        gcongr
        exact hε.le_T v
      _ ≤ (1 / 4 * c.s : ℝ) • S.T.map v :=
        smul_le_smul_of_nonneg_right (by logs [hε.le]) (S.totPos v).posSemidef.nonneg
      _ ≤ (1 / 4 : ℝ) • G.map v := by
        rw [mul_smul]
        gcongr
        exact lower v
  have hD (v : Place (EN k)) : ((G.map (roundTo ε)).map v - G.map v).IsSymm := ((hG.map _).map v).sub (hG.map v)
  have entries (v : Place (EN k)) (i j) : |((G.map (roundTo ε)).map v - G.map v) i j| ≤ 2 ^ k * ε := by
    simpa using abs_roundTo_sub_le (mod_cast hε.pow_ε.pos) (G i j) v
  refine ⟨fun v => ?_, fun v => ?_⟩ <;> simp only [Matrix.map_smul_ringHom, map_div₀, map_ofNat]
  · linear_combination (norm := (apply le_of_eq; module))
      (4 / 3 : ℝ) • display v (hD v).neg fun i j => (abs_neg _).trans_le (entries v i j)
  · linear_combination (norm := (apply le_of_eq; module)) (4 / 3 : ℝ) • display v (hD v) (entries v)

/-- Lemma 17.4, the output: `(φ, G', s')` is a majorized form if `s' ≥ 4 s`. -/
theorem normal (h : S.IsMajorized c) (hε : NormalStep S.T c.s τ₀ ε) (hs : 4 * c.s ≤ s') :
    S.IsMajorized (c.normal S.T ε s') := by
  obtain ⟨lower, upper⟩ := h.normal_between hε s'
  have G_le : TotLe c.G (c.normal S.T ε s').G := h.le_add_smul.trans lower
  have s_pos : (0 : ℝ) < c.s := mod_cast h.s_pos
  have bound_le : 10 / 3 * c.s ≤ (s' : ℝ) := by linarith [show (4 : ℝ) * c.s ≤ s' from mod_cast hs]
  have sup_le (v : Place (EN k)) : supForm (S.P v) ((c.normal S.T ε s').G.map v) ≤ 10 / 3 * c.s :=
    QL.supForm_le (by linarith) fun p hp => (hermitianProduct_mono (upper v) p).trans <| by
      simp only [Matrix.map_smul_ringHom v (5 / 3), map_div₀, map_ofNat, hermitianProduct_smul]
      linarith [(le_supForm (S.compact v) _ hp).trans (h.supForm_add_le v)]
  exact {
    pos := G_le.totPos h.pos
    s_pos := (mul_pos four_pos h.s_pos).trans_le hs
    trace_le v := (Matrix.trace_inv_mul_anti (h.pos v) (h.integral.totPos v).posSemidef (G_le v)).trans (h.trace_le v)
    sup_le v := (sup_le v).trans bound_le
    integral := h.integral }

/-- Lemma 17.4, for the bit length: `φ ≤ G' ≤ 5/3 s (r + 1) T`. -/
theorem normal_le (h : S.IsMajorized c) (ho : S.Orbits) (hε : NormalStep S.T c.s τ₀ ε) (s' : ℚ) :
    TotLe c.φ (c.normal S.T ε s').G ∧
      TotLe (c.normal S.T ε s').G (((5 / 3 * c.s * (Fintype.card ι + 1) : ℚ) : EN k) • S.T) := by
  obtain ⟨lower, upper⟩ := h.normal_between hε s'
  refine ⟨(h.le.trans h.le_add_smul).trans lower, upper.trans (totLe_smul_iff.2 fun v => ?_)⟩
  simp only [Matrix.map_smul_ringHom v (5 / 3), map_div₀, map_ofNat]
  refine (smul_le_smul_of_nonneg_left (h.add_le_smul ho v) (by norm_num)).trans_eq ?_
  push_cast
  module

end NLat.IsMajorized

omit [Fintype ι] [DecidableEq ι] in
/-- Lemma 17.4, for the bit length: the coordinates of the entries of `G'` are multiples of `4/3 ε`. -/
theorem MForm.coord_normal (c : MForm (EN k) ι) (T : Matrix ι ι (EN k)) (ε s' : ℚ) (a b : ι) (j : Fin (2 ^ k)) :
    ∃ z : ℤ, coord ((c.normal T ε s').G a b) j = 4 / 3 * ε * z := by
  have (x : EN k) : (4 / 3 : EN k) * x = (4 / 3 : ℚ) • x := by simp [Rat.smul_def]
  exact ⟨_, by simp [normal, this, roundTo_eq, roundInt, coord_smul, mul_assoc]; exact .inl rfl⟩

/-! ## Normalization as a function of the majorized form -/

/-- An irreducible representation is not zero. -/
theorem NLat.Orbits.nonempty {S : NLat (EN k) ι} (h : S.Orbits) : Nonempty ι := by
  obtain ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  obtain ⟨_, _, _, _, _, _, irred, -⟩ := h v
  exact not_isEmpty_iff.1 fun _ => irred.ne_bot (Subsingleton.elim ..)

namespace NLat.IsMajorized

variable [Nonempty ι] {S : NLat (EN k) ι} {c : MForm (EN k) ι} {s' : ℚ} (h : S.IsMajorized c)
include h

/-- Lemma 17.4: the output is a majorized form. -/
theorem normalize (hs : 4 * c.s ≤ s') : S.IsMajorized (c.normalize S.T s') :=
  h.normal (normalStep_normalEps S.totPos h.s_pos) hs

omit [Nonempty ι] in
/-- After Definition 17.5: the least power of two `s' ≥ 4 s` is less than `8 s`. -/
theorem normalization_lt : (c.normalization S.T).s < 8 * c.s :=
  (leastPow2_spec (mul_pos four_pos h.s_pos)).2.2.trans_eq (by ring)

omit [Nonempty ι] in
/-- After Definition 17.5: as the power of two is less than `8 s`, the logarithm of the bound grows by at most `log
8`. -/
theorem logBound_normalization_le : (c.normalization S.T).logBound ≤ c.logBound + Real.log 8 := by
  have s_pos : (0 : ℝ) < c.s := mod_cast h.s_pos
  rw [MForm.logBound, MForm.logBound, ← Real.log_mul s_pos.ne' (by norm_num), mul_comm]
  exact Real.log_le_log (leastPow2_spec (mul_pos four_pos h.s_pos)).1.pos (mod_cast h.normalization_lt.le)

/-- After Definition 17.5: the normalization is a majorized form, with a logarithm of the bound larger by at most
`log 8 ≤ 3`. -/
theorem normalization : S.IsMajorized (c.normalization S.T) ∧ (c.normalization S.T).logBound ≤ c.logBound + 3 :=
  have log_eight : Real.log 8 ≤ 3 := by interval
  ⟨h.normalize (leastPow2_spec (mul_pos four_pos h.s_pos)).2.1,
    h.logBound_normalization_le.trans (add_le_add_right log_eight _)⟩

end NLat.IsMajorized

variable [Enumeration ι] [Enc ι] {S : NLat (EN k) ι} {c : MForm (EN k) ι}

theorem normalized_iff :
    Normalized S c ↔ ∃ c₀, S.IsMajorized c₀ ∧ IsPow2 c.s ∧ 4 * c₀.s ≤ c.s ∧ c = c₀.normalize S.T c.s := by
  simp only [Normalized, (MForm.plain_normalText ..).out]

theorem Normalized.isMajorized [Nonempty ι] (h : Normalized S c) : S.IsMajorized c :=
  have ⟨_, hc, _, hs, e⟩ := normalized_iff.1 h
  e ▸ hc.normalize hs

theorem Normalized.pow (h : Normalized S c) : IsPow2 c.s := h.choose_spec.2.1

theorem Normalized.normalization (h : S.IsMajorized c) : Normalized S (c.normalization S.T) :=
  have := leastPow2_spec (mul_pos four_pos h.s_pos)
  normalized_iff.2 ⟨c, h, this.1, this.2.1, rfl⟩

/-! ## Encodings of lattices with norming sets, of majorized forms (Definition C.2) and of filtered spaces of forms
(Lemma D.3: the `Σ_α`, `ι_α`, `ϑ_α`, `F ↦ [F]_α`) -/

attribute [fields] instEncMForm instEncFiltered

variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
  {S : ∀ i, NLat (EN (k i)) (ι i)}

@[poly] theorem NLat.poly_data (h : Poly Γ S) : Poly Γ fun i => (S i).data := h

@[poly] theorem NLat.poly_T (h : Poly Γ S) : Poly Γ fun i => (S i).T := LatData.poly_T (NLat.poly_data h)

end QL
