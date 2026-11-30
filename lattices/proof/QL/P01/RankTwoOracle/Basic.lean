/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Oracles
public import QL.Text.Alg.Semantics.Wp
import QL.Lattice.Hermitian.Degree.Additivity
import QL.Text.Alg.Semantics.Rules

/-! # The metrics 𝔤_{r,t}; inputs, correct answers and calls of a rank-two oracle (Definition 17.7) -/

public section

namespace QL.RankTwo

open Matrix NumberField

attribute [sign] Descent.Par

variable {E : Type} [Field E] [NumberField E]

theorem dot_gram (r : ℚ) (t : E) (y z : Fin 2 → E) :
    y ⬝ᵥ gram r t *ᵥ z = r * ((y 0 - t * y 1) * (z 0 - t * z 1)) + y 1 * z 1 / r := by
  simp only [gram, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one]
  ring

variable {r : ℚ} (hr : 0 < r) (t : E)
include hr

theorem plane_over : (plane hr t).metric.Over (gram r t) := fun _ => rfl

/-- The Gram determinant of 𝔤_{r,t} is one. -/
theorem det_gram : (gram r t).det = 1 := by
  have : (r : E) ≠ 0 := Rat.cast_ne_zero.2 hr.ne'
  rw [gram, det_fin_two_of]
  field

instance : (plane hr t).Full := inferInstanceAs (HermitianLattice.free _).Full

theorem mem_plane {z : Fin 2 → E} : z ∈ (plane hr t).carrierModule ↔ ∀ i, IsIntegral ℤ (z i) :=
  HermitianLattice.mem_free

theorem rk_plane : (plane hr t).rank = 2 := (plane hr t).rk_eq_card

omit hr in
/-- PAPER. Definition 17.7: the Gram determinant of 𝔤_{r,t} is one at every place. -/
theorem det_gram_map (hr : 0 < r) (t : E) (v : Place E) : ((gram r t).map v).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_gram hr, map_one]

omit hr in
/-- PAPER. After Definition 17.7: the lattices (𝓞², 𝔤_{r,t}) have degree zero. -/
theorem deg_plane (hr : 0 < r) (t : E) [IsTotallyReal E] : (plane hr t).deg = 0 := by
  simp [plane, HermitianLattice.deg_free, Metric.ofE, Metric.ofReal, det_gram_map hr]

omit hr

namespace Query

variable (q : Query E)

instance : q.lat.Full := inferInstanceAs (plane q.r_pos q.t).Full

omit [Field E] [NumberField E] in
theorem kappa_nonneg : 0 ≤ q.kappa := div_nonneg (Real.log_nonneg (by exact_mod_cast q.one_le_x)) zero_le_two

omit [Field E] [NumberField E] in
theorem exp_two_mul_kappa : Real.exp (2 * q.kappa) = q.x := by
  rw [kappa, mul_div_cancel₀ _ two_ne_zero, Real.exp_log q.x_pow.pos]

@[simp] theorem correct_inl {a₀ : ℚ} {H : Matrix (Fin 2) (Fin 2) E} : q.Correct a₀ (.inl H) ↔ q.IsForm a₀ H := Iff.rfl

end Query

end QL.RankTwo

/-! ## Algorithms with a sampling oracle and a rank-two oracle (Convention 17.8) -/

namespace QL

open scoped ENNReal

variable {E : Type} [Field E] [NumberField E] {q : RankTwo.Query E} {ans : AllowedAnswers (Two E)}

theorem asks_askPlane {ok} (h : ok (.inr q)) : (askPlane q).Asks ans ok := .ask h

theorem wp_askPlane_le {a₀ : ℚ} {p : (Two E).Query → ℝ≥0∞} {τ x : ℝ≥0∞} {f} (h : ∀ a, q.Correct a₀ a → f a ≤ x) :
    (askPlane q).wp ((gaussTwo a₀).fn p) τ f ≤ p (.inr q) + x :=
  Laws.fn_le_const (L := gaussTwo a₀) (q := .inr q) fun a ⟨_, hμ, ha⟩ => h a (hμ a ha)

/-- An algorithm that does not call the rank-two oracle. -/
theorem wp_inl_gaussTwo {α : Type} (t : Alg SamplingAndCoins α) (a₀ : ℚ) (p : (Two E).Query → ℝ≥0∞) (τ f) :
    t.inl.wp ((gaussTwo a₀).fn p) τ f = t.wp (gauss.fn fun q => p (.inl q)) τ f := Alg.wp_inl ..

end QL
