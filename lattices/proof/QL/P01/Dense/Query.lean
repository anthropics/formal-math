/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Decode.Lattice.VJ
public import QL.Data.Real.Fun
public import QL.P01.Oracle.Filtration
import QL.Lattice.Gauss.Mass.Basic
import QL.Poly.Tactic.Enc.Derive
import QL.P01.Decode.Radius
import QL.Run.Texts.Hosted
import QL.Data.Real.Rounding
public import QL.P01.Decode.Correct
public import QLStatement.Base.Routines.Rounding
public import QLStatement.P01.Text.Two.Gauss
import QL.Num.Logs.Basic
public import QLStatement.Base.Lattice.Form
import QL.Lattice.Filtration.NdMax

/-! # The numbers and the calls of the algorithms of Section 13 -/

public section

namespace QL

/-! ## The numbers in Sections 13.2 and 13.3 -/

section

open Real

/-- `λ₀²` in the proof of Theorem B (d), Step 1, from `ς²`. -/
@[expose] noncomputable def lam0Sq (r : ℕ) (ε sq : ℚ) : ℚ :=
  appUp ((√r + √(2 * log (2 / missBound ε : ℚ))) ^ 2 / (2 * π)) (r.size + 4) / sq

/-- `ς²` in the proof of Corollary 13.2, Step 1, from `L = λ^(2a)`. -/
@[expose] noncomputable def denseWidthSq (r a : ℕ) (L : ℚ) : ℚ :=
  appUp ((√r + 6.97) ^ 2 / (2 * π)) (r.size + 3) * rootAbove L a (4 * r)

/-- `τ²` in the proof of Corollary 13.2, Step 1. -/
@[expose] noncomputable def denseBoundSq (r a : ℕ) (L : ℚ) : ℚ :=
  appUp ((√r + 3.17) ^ 2 / (2 * π)) (r.size + 3) * denseWidthSq r a L

/-- `ϱ_i²` in the proof of Theorem B (c), Step 1, from `D = α^(2g)`. -/
@[expose] def halfGapSq (r : ℕ) (D : ℚ) (g : ℕ) : ℚ := rootAbove D g (31 * r) / (4 * kappa r)

variable {r r' a : ℕ} {L ε sq : ℚ} {l : ℝ}

/-- (13.2): such a number `λ₀` is found by rounding up within `2⁻³`. -/
theorem lam0Sq_spec (hr : 1 ≤ r) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hs : 0 < sq) :
    √r + √(2 * log (2 / missBound ε)) ≤ √(2 * π) * √sq * √(lam0Sq r ε sq) ∧
      √(2 * π) * √sq * √(lam0Sq r ε sq) ≤ (1 + 1 / (33 * √r)) * (√r + √(2 * log (2 / missBound ε))) := by
  obtain ⟨le_rounded, rounded_le⟩ :=
    appUp_spec ((√r + √(2 * log (2 / missBound ε : ℚ))) ^ 2 / (2 * π)) (r.size + 4)
  have product : √(2 * π) * √sq * √(lam0Sq r ε sq) =
      √(2 * π * appUp ((√r + √(2 * log (2 / missBound ε : ℚ))) ^ 2 / (2 * π)) (r.size + 4)) := by
    have : (0 : ℝ) < sq := mod_cast hs
    rw [← sqrt_mul two_pi_pos.le, ← sqrt_mul (by positivity), lam0Sq, Rat.cast_div, mul_assoc,
      mul_div_cancel₀ _ this.ne']
  have le_tail : 3.5 ≤ √(2 * log (2 / missBound ε)) := le_sqrt_of_sq_le (by logs [missBound])
  have one_le_root : 1 ≤ √r := one_le_sqrt.2 (mod_cast hr)
  rw [product]
  clear product
  generalize @appUp _ (_) _ = U at le_rounded rounded_le ⊢
  push_cast at le_rounded rounded_le
  generalize √(2 * log (2 / missBound ε)) = v at *
  generalize √r = s at *
  have error_le := half_pow_le (K := ℝ) (show 4 ≤ r.size + 4 by omega)
  refine ⟨le_sqrt_of_sq_le ((div_le_iff₀' two_pi_pos).1 le_rounded), sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  have room : 14 / 33 ≤ 1 / (33 * s) * (s + v) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (s - v)]
  have scaled := mul_le_mul_of_nonneg_left rounded_le two_pi_pos.le
  rw [mul_add, mul_div_cancel₀ _ two_pi_pos.ne'] at scaled
  nlinarith [sq_nonneg (1 / (33 * s) * (s + v)), pi_lt_d2, pi_pos]

/-- Proof of Theorem B (d), Step 3: `(6 δ)^(1/2) < ε/2`. -/
theorem sqrt_missBound_lt (h : 0 < ε) : √(6 * missBound ε) < ε / 2 := by logs [missBound]

/-- Proof of Theorem B (d), Step 1: `2x = 4ℓ + 14 log 2` for `x = log (2/δ)` and `ℓ = log (2/ε)`. -/
theorem two_mul_log_missBound (h0 : 0 < ε) : 2 * log (2 / missBound ε) = 4 * log (2 / ε) + 14 * log 2 := by
  logs [missBound]

/-- Proof of Theorem B (d), Step 1, the first two inequalities of the first display; `u = 1/(33 √r)`. -/
theorem radius_room (hr : 1 ≤ r) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    (1 + 3 * (1 / (33 * √r))) * (√r + √(2 * log (2 / missBound ε))) ≤ √r + √(14 * log (2 / ε)) := by
  have le_ell : 2 * log 2 ≤ log (2 / ε) := by logs
  have two_x_le : 2 * log (2 / missBound ε) ≤ 11 * log (2 / ε) := by linarith [two_mul_log_missBound h0]
  generalize log (2 / ε) = ℓ, log (2 / missBound ε) = x at *
  have one_le_root : 1 ≤ √r := one_le_sqrt.2 (mod_cast hr)
  have u_mul_root : 1 / (33 * √r) * √r = 1 / 33 := by field_simp
  have u_le : 1 / (33 * √r) ≤ 1 / 33 := by gcongr; linarith
  have gap : 0.12 * 1.17 < (√14 - 12 / 11 * √11) * √ℓ := by
    have : 3.741 ≤ √14 := le_sqrt_of_sq_le (by norm_num)
    have : √11 ≤ 3.317 := sqrt_le_iff.2 (by norm_num)
    exact mul_lt_mul'' (by linarith) (lt_sqrt_of_sq_lt (by linarith [log_two_gt_d9])) (by norm_num) (by norm_num)
  have eleventh_lt : (1 / 11 : ℝ) < 0.12 * 1.17 := by norm_num
  calc _ ≤ √r + 1 / 11 + 12 / 11 * √(11 * ℓ) := by
        linarith [mul_le_mul_of_nonneg_right u_le (sqrt_nonneg (2 * x)), sqrt_le_sqrt two_x_le]
    _ ≤ √r + √(14 * ℓ) := by
        rw [sqrt_mul (by norm_num), sqrt_mul (by norm_num)]
        linarith

/-- Proof of Corollary 13.2, Step 1, the first display. -/
theorem dense_room (hr : 1 ≤ r) :
    (√r + 6.97) * (√r + 3.17) * (1 + 1 / (2 * r)) * (1 + 1 / (30 * r)) ≤ (√r + 7 : ℝ) ^ 2 := by
  have rank : (1 : ℝ) ≤ r := mod_cast hr
  have root : 1 ≤ √r := one_le_sqrt.2 rank
  have root_sq := sq_sqrt (r.cast_nonneg (α := ℝ))
  have last_two : (1 + 1 / (2 * r)) * (1 + 1 / (30 * r)) ≤ (1 + 0.55 / r : ℝ) := by field_simp; nlinarith
  have root_div : √r / r ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have one_div : (1 / r : ℝ) ≤ 1 := (div_le_one (by positivity)).2 rank
  calc _ = (√r + 6.97) * (√r + 3.17) * ((1 + 1 / (2 * r)) * (1 + 1 / (30 * r))) := by ring
    _ ≤ (r + 10.14 * √r + 22.1) * (1 + 0.55 / r) := by gcongr; nlinarith
    _ = r + 10.14 * √r + 22.1 + 0.55 + 10.14 * 0.55 * (√r / r) + 22.1 * 0.55 * (1 / r) := by field_simp; ring
    _ ≤ r + 10.14 * √r + 22.1 + 0.55 + 5.58 + 12.2 := by linarith
    _ ≤ r + 14 * √r + 49 := by linarith
    _ = _ := by rw [add_sq, root_sq]; ring

private theorem appUp_size (hr : 1 ≤ r) {A : ℝ} [HasApp (A / (2 * π))] (hA : 8 ≤ A) :
    A ≤ 2 * π * appUp (A / (2 * π)) (r.size + 3) ∧ 2 * π * appUp (A / (2 * π)) (r.size + 3) ≤
      A * (1 + 1 / (4 * r)) := by
  obtain ⟨le_rounded, rounded_le⟩ := appUp_spec (A / (2 * π)) (r.size + 3)
  have error_le : 2 * 2⁻¹ ^ (r.size + 3) ≤ (1 / (4 * r) : ℝ) := by logs
  have scaled := mul_le_mul_of_nonneg_left (rounded_le.trans (add_le_add_right error_le _)) two_pi_pos.le
  rw [mul_add, mul_div_cancel₀ _ two_pi_pos.ne'] at scaled
  exact ⟨(div_le_iff₀' two_pi_pos).1 le_rounded,
    by nlinarith [pi_le_four, show (0 : ℝ) < 1 / (4 * r) by positivity]⟩

/-- The second display of Step 1 in the proof of Corollary 13.2, for `λ = l`, `ς² = s` and `τ² = t`. -/
structure DenseNumbers (r : ℕ) (l : ℝ) (s t : ℚ) : Prop where
  width_pos : 0 < s
  bound_pos : 0 < t
  wide : (√r + 6.97) * l ≤ √(2 * π) * √s
  between : (√r + 3.17) * √s ≤ √(2 * π) * √t
  short : √t ≤ Phi r * l / kappa r

/-- Proof of Corollary 13.2, Step 1: because of the factor `1 + 1/(2r)` there are such numbers. -/
theorem dense_spec (hr : 1 ≤ r) (hl : 0 < l) (ha : 1 ≤ a) (hL : l ^ (2 * a) = L) :
    DenseNumbers r l (denseWidthSq r a L) (denseBoundSq r a L) := by
  have rank : (1 : ℝ) ≤ r := mod_cast hr
  have root : 1 ≤ √r := one_le_sqrt.2 rank
  obtain ⟨le_U, U_le⟩ := appUp_size hr (A := (√r + 6.97) ^ 2) (by nlinarith)
  obtain ⟨le_V, V_le⟩ := appUp_size hr (A := (√r + 3.17) ^ 2) (by nlinarith)
  obtain ⟨lt_R, R_le⟩ := rootAbove_spec (pow_pos hl 2) ha (p := 4 * r) (by omega) (pow_mul l 2 a ▸ hL)
  have hπ := two_pi_pos
  rw [denseBoundSq, denseWidthSq]
  push_cast at R_le
  generalize appUp ((√r + 6.97) ^ 2 / (2 * π)) (r.size + 3) = U at *
  generalize appUp ((√r + 3.17) ^ 2 / (2 * π)) (r.size + 3) = V at *
  generalize rootAbove L a (4 * r) = R at *
  have U_pos : (0 : ℝ) < U := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) le_U) hπ.le
  have V_pos : (0 : ℝ) < V := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) le_V) hπ.le
  have R_pos : (0 : ℝ) < R := (pow_pos hl 2).trans lt_R
  refine ⟨by exact_mod_cast mul_pos U_pos R_pos, by exact_mod_cast mul_pos V_pos (mul_pos U_pos R_pos), ?_, ?_, ?_⟩ <;>
    push_cast
  · rw [← sqrt_mul hπ.le]
    exact le_sqrt_of_sq_le (by rw [mul_pow, ← mul_assoc]; gcongr)
  · rw [← sqrt_mul hπ.le]
    exact le_sqrt_of_sq_le (by rw [mul_pow, sq_sqrt (by positivity), ← mul_assoc _ (V : ℝ)]; gcongr)
  · have three_roundings : (1 + 1 / (4 * r)) ^ 3 ≤ (1 + 1 / (2 * r) : ℝ) ^ 2 := by field_simp; nlinarith
    rw [Phi, kappa]
    push_cast
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ ((√r + 6.97) * (√r + 3.17) * l / (2 * π)) ^ 2 * (1 + 1 / (4 * r)) ^ 3 := by
          clear three_roundings
          logs
      _ ≤ ((√r + 6.97) * (√r + 3.17) * l / (2 * π)) ^ 2 * (1 + 1 / (2 * r)) ^ 2 := by gcongr
      _ = ((√r + 6.97) * (√r + 3.17) * (1 + 1 / (2 * r)) * (1 + 1 / (30 * r)) / (2 * π) * l /
          (1 + 1 / (30 * r))) ^ 2 := by field_simp
      _ ≤ _ := by gcongr; exact dense_room hr

/-- Proofs of Corollary 13.2, Step 1, and of Theorem D (a), Step 2: `(14 log(2/ε))^(1/2) ≤ 6.97` for `ε = 2⁻⁴`. -/
theorem sqrt_log_sixteenth_le : √(14 * log (2 / (1 / 16))) ≤ 6.97 := by
  rw [show (2 : ℝ) / (1 / 16) = 2 ^ 5 by norm_num, log_pow]
  exact sqrt_le_iff.2 ⟨by norm_num, by push_cast; linarith [log_two_lt_d9]⟩

/-- Proof of Corollary 13.2, Step 1: `(2 · 5)^(1/2) ≤ 3.17`. -/
theorem sqrt_ten_le : √(2 * 5) ≤ 3.17 := sqrt_le_iff.2 (by norm_num)

/-- Proof of Corollary 13.2, Step 1: `(2π)^(1/2) ς_ε(r) ≤ √r + 6.97` for `ε = 2⁻⁴`. -/
theorem sqrt_mul_minWidth_le (r : ℕ) : √(2 * π) * minWidth (1 / 16) r ≤ √r + 6.97 := by
  rw [minWidth, mul_div_cancel₀ _ (by positivity)]
  exact add_le_add_right sqrt_log_sixteenth_le _

/-- Proof of Theorem B (c), Step 1: `½ κ_r^(-1/2) α ≤ ϱ < ½ α`. -/
theorem halfGapSq_spec (hr : 1 ≤ r) (hl : 0 < l) (ha : 1 ≤ a) (hL : l ^ (2 * a) = L) :
    l / √(kappa r) / 2 ≤ √(halfGapSq r L a) ∧ √(halfGapSq r L a) < l / 2 := by
  obtain ⟨lt_root, root_le⟩ := rootAbove_spec (pow_pos hl 2) ha (p := 31 * r) (by omega) (pow_mul l 2 a ▸ hL)
  have rank : (0 : ℝ) < r := mod_cast hr
  have kappa_eq : (kappa r : ℝ) = 1 + 1 / (30 * r) := by simp [kappa]
  have radius_eq : (halfGapSq r L a : ℝ) = rootAbove L a (31 * r) / (4 * kappa r) := by simp [halfGapSq]
  push_cast at root_le
  rw [radius_eq, kappa_eq]
  refine ⟨le_sqrt_of_sq_le ?_, (sqrt_lt' (by positivity)).2 ?_⟩
  · calc (l / √(1 + 1 / (30 * r)) / 2) ^ 2 = l ^ 2 / (4 * (1 + 1 / (30 * r))) := by
          rw [div_pow, div_pow, sq_sqrt (by positivity)]
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  · calc _ ≤ (1 + 1 / (31 * r)) * l ^ 2 / (4 * (1 + 1 / (30 * r))) := by gcongr
      _ < (1 + 1 / (30 * r)) * l ^ 2 / (4 * (1 + 1 / (30 * r))) := by gcongr; norm_num
      _ = (l / 2) ^ 2 := by
          field_simp
          norm_num

/-- PAPER. Section 13.3, "Terms and quotients", third item: `r ↦ Φ_r/κ_r` increases strictly. -/
theorem strictMonoOn_Phi_div_kappa : StrictMonoOn (fun r => Phi r / kappa r) (Set.Ici 1) := by
  intro r hr r' hr' h
  have hr : (0 : ℝ) < r := mod_cast hr
  simp only [Phi, kappa]
  push_cast
  refine lt_of_lt_of_le (b := (√r' + 7) ^ 2 / (2 * Real.pi) / (1 + 1 / (30 * r))) ?_ ?_ <;> gcongr

@[sign] theorem one_le_kappa (r : ℕ) : (1 : ℝ) ≤ kappa r :=
  mod_cast show 1 ≤ kappa r from le_add_of_nonneg_right (by positivity)

theorem kappa_le (hr : 1 ≤ r) : (kappa r : ℝ) ≤ 1 + 1 / 30 := by
  have : (1 : ℝ) ≤ r := mod_cast hr
  rw [kappa]
  push_cast
  gcongr
  linarith

@[sign] theorem Phi_pos (r : ℕ) : 0 < Phi r := by unfold Phi; positivity

theorem Phi_div_kappa_mono (hr : 1 ≤ r) (h : r ≤ r') :
    Phi r / kappa r ≤ Phi r' / kappa r' :=
  strictMonoOn_Phi_div_kappa.monotoneOn hr (hr.trans h) h

noncomputable instance : lam0Task.Method where
  out x := lam0Sq x.1 x.2.1 x.2.2
  spec := fun _ ⟨hr, h0, h1, hs⟩ => lam0Sq_spec hr h0 h1 hs

/-- The two numbers in the proof of Corollary 13.2. -/
noncomputable instance : denseTask.Method where
  out x := (denseWidthSq x.1 x.2.1 x.2.2, denseBoundSq x.1 x.2.1 x.2.2)
  spec := by
    rintro ⟨_, a, L⟩ ⟨hr, ha, hL⟩
    have root := dense_spec (l := L ^ ((2 * a : ℕ) : ℝ)⁻¹) hr
      (rpow_pos_of_pos (mod_cast hL) _) ha (rpow_inv_natCast_pow (mod_cast hL.le) (by omega))
    exact ⟨root.width_pos, root.bound_pos, root.between, fun _ hl e =>
      ⟨(dense_spec hr hl ha e).wide, (dense_spec hr hl ha e).short⟩⟩

instance : halfGapTask.Method where
  out x := halfGapSq x.1 x.2.1 x.2.2
  spec := fun _ ⟨hr, _, hg⟩ _ hl e => halfGapSq_spec hr hl hg e

derive_poly kappa missBound halfGapSq

derive_poly lam0Sq denseWidthSq [appUp]

variable {Γ : Ctx} {r a : Γ.ι → ℕ} {L ε sq : Γ.ι → ℚ} (hr : PolyU Γ r)
include hr

@[poly] theorem Poly.lam0Task (hε : Poly Γ ε) (hs : Poly Γ sq) : Poly Γ fun i => lam0Task.run (r i, ε i, sq i) :=
  show Poly Γ fun i => lam0Sq (r i) (ε i) (sq i) by poly

variable (ha : PolyU Γ a) (hL : Poly Γ L)
include ha hL

/-- The number `ς²` is computed once. -/
@[poly] theorem Poly.denseTask : Poly Γ fun i => denseTask.run (r i, a i, L i) := by
  have width : Poly Γ fun i => denseWidthSq (r i) (a i) (L i) := by poly
  refine width.share fun width => width.mk (.rat_mul ?_ width)
  poly [appUp]

@[poly] theorem Poly.halfGapTask : Poly Γ fun i => halfGapTask.run (r i, L i, a i) :=
  show Poly Γ fun i => halfGapSq (r i) (L i) (a i) by poly

end

/-! ## The algorithm of Theorem B (d) as an oracle -/

open Alg Euclid Matrix
open scoped ENNReal

/-- PAPER. Section 13, the first display: `nd_min(M*) = 1/nd_max(M) ≥ 1/λ` for `λ ≥ nd_max(M)`. -/
theorem Euclid.inv_le_ndMin_dual {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Submodule ℤ F} (hX : IsDiscreteLattice X) {l : ℝ} (hl : determinantSmoothing X ≤ l) :
    extendedMinNormalizedDet (dual X) = (ENNReal.ofReal (determinantSmoothing X))⁻¹ ∧
      (ENNReal.ofReal l)⁻¹ ≤ extendedMinNormalizedDet (dual X) :=
  ⟨by rw [hX.ndMax_eq_inv, inv_inv], ENNReal.inv_le_iff_inv_le.1 (hX.ndMax_eq_inv ▸ ENNReal.ofReal_le_ofReal hl)⟩

attribute [fields] instEncDgsQuery

/-- The rank over the ring. -/
@[expose] def DgsQuery.k (x : DgsQuery) : ℕ := x.r / x.n

namespace DgsQuery

variable (x : DgsQuery)

/-- The hypotheses of Theorem B (d). -/
@[sign] structure Valid : Prop where
  valid : x.q.Valid x.n x.k
  pos : 1 ≤ x.k
  eps_pos : 0 < x.ε
  eps_le : x.ε ≤ 1 / 2
  sq_pos : 0 < x.sq
  wide : minWidth x.ε x.r * determinantSmoothing x.q.lat ≤ √x.sq

/-- `D_{Λ,ς,c}` in coordinates. -/
@[expose] noncomputable def law : PMF (Fin x.r → ℤ) := formLaw ((x.sq : ℝ)⁻¹ • x.q.G.map (↑)) fun i => x.c i

/-- A bound for the number of bits of a coordinate of a sample. -/
@[expose] def bits : ℕ := 3 * gramBits x.r (leafCount x) + 6

/-- The query is valid, of ring degree at most `n` and rank at most `k`. -/
@[expose] def Within (n k : ℕ) : Prop := x.Valid ∧ x.n ≤ n ∧ x.k ≤ k

end DgsQuery

/-- The coordinates have polynomially many bits. -/
@[expose] def dgsAns : AllowedAnswers dgsSig := fun x y => ∀ i, |y i| ≤ 2 ^ x.bits

/-- The distribution is within `ε` of `D_{Λ,ς,c}`. -/
@[expose] def dgsLaws :
    Laws dgsSig := fun x => {μ | (∀ y, μ y ≠ 0 → dgsAns x y) ∧ (x.Valid → μ.totalVariation x.law ≤ x.ε)}

/-- `dgs` does what Theorem B (d) says. -/
abbrev Samples (dgs : ∀ x : DgsQuery, Alg runSig (dgsSig.Answer x)) : Prop :=
  Serves dgsAns dgsLaws DgsQuery.Valid (fun x => budget x.n (x.k + 1)) dgs

section
variable {r n k : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {q : Given r}
  {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {c : Fin r → ℚ} {ε sq : ℚ} {s : ℝ} (hq : q.Realizes b Λ ζ)
include hq

theorem Given.Realizes.ndMax_lat : determinantSmoothing q.lat = determinantSmoothing Λ := by
  obtain rfl := hq.lat_eq
  have hv := isGram_vecsOf hq.posDef
  obtain ⟨f, hW, hf⟩ := exists_isometry hv.linearIndependent (hv.gram_eq.trans hq.gram_eq.symm)
  rw [← hW, ((hv.isLat ⊤).isometric_linearImage hf).etaDet_eq, Given.lat]

theorem DgsQuery.valid_of (hΛ : IsModLat n k Λ ζ) (hk : 1 ≤ k) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hs : 0 < s)
    (e : s ^ 2 = sq) (wide : minWidth ε r * determinantSmoothing Λ ≤ s) :
    (DgsQuery.mk n r q c ε sq).Valid ∧ (DgsQuery.mk n r q c ε sq).k = k := by
  have hv := hq.valid hΛ
  have ek : (DgsQuery.mk n r q c ε sq).k = k := hv.div_eq
  refine ⟨⟨ek ▸ hv, ek ▸ hk, h0, h1, by exact_mod_cast e ▸ pow_pos hs 2, ?_⟩, ek⟩
  rwa [hq.ndMax_lat, ← e, Real.sqrt_sq hs.le]

/-- The distribution in coordinates is `D_{Λ,ς,c}`. -/
theorem DgsQuery.map_law (hs : 0 < s) (e : s ^ 2 = sq) :
    (DgsQuery.mk n r q c ε sq).law.map (latticePoint b) =
      (latticeGaussian Λ s (rationalPoint b c)).map Subtype.val := by
  obtain rfl := hq.lat_eq.symm.trans latOf_top
  have hb : IsBasis b _ := ⟨hq.linearIndependent, rfl⟩
  rw [← hb.map_coordLaw hs, PMF.map_comp, pt_apply, hb.coordLaw_eq_formLaw, gramWidth, hq.gram_eq, e]
  exact congrArg (PMF.map · _) (funext hb.coe_point).symm

theorem DgsQuery.pr_law (hs : 0 < s) (e : s ^ 2 = sq) (P : F → Prop) :
    (DgsQuery.mk n r q c ε sq).law.prob {y | P (latticePoint b y)} = (latticeGaussian Λ s (rationalPoint b c)).prob
    {y | P y} := by
  have := congrArg (·.prob {y | P y}) (map_law (n := n) (c := c) (ε := ε) hq hs e)
  rwa [PMF.pr_map, PMF.pr_map] at this

end

section
variable {Γ : Ctx} {x : Γ.ι → DgsQuery} {n r : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {c : ∀ i, Fin (r i) → ℚ} {ε sq : Γ.ι → ℚ}

theorem Poly.dgsQuery_mk (hn : Poly Γ n) (hq : Poly Γ q) (hc : Poly Γ c) (hε : Poly Γ ε) (hs : Poly Γ sq) :
    Poly Γ fun i => DgsQuery.mk (n i) (r i) (q i) (c i) (ε i) (sq i) := by poly

theorem DgsQuery.un_gramBits {β : Γ.ι → ℕ} (hr : PolyU Γ r) (hβ : PolyU Γ β) :
    PolyU Γ fun i => DgsQuery.gramBits (r i) (β i) := by poly [gramBits]

theorem Small.dgsAns (hx : Poly Γ x) (hG : Poly Γ fun i => (x i).q.G) :
    Small Γ (fun i => Fin (x i).r → ℤ) fun i => dgsAns (x i) := by
  have bits := (DgsQuery.un_gramBits hG.enum_of_matrix.un hx.un_leafCount).bd
  exact .finPi hG.enum_of_matrix.un.bd (.int_abs_le_two_pow (((PBd.const 3).mul bits).add (.const 6)))

theorem Feas.askDgs (hx : Poly Γ x) (hG : Poly Γ fun i => (x i).q.G) :
    Feas Γ (fun _ => dgsAns) fun i => Alg.ask (S := dgsSig) (x i) := .ask (S := fun _ => dgsSig) hx (.dgsAns hx hG)

end

/-! ## Algorithms that ask one query, which is answered by executions of the algorithm of Corollary 9.9 -/

section
variable {N : ℕ} {α : Type} {t : Alg filtSig α}

private theorem answers {ans : AllowedAnswers trySig} (h : ∀ x o, ans x o → tryAns x o) (x) :
    (tryFiltration N x).Sure ans fun o => ∀ Y ∈ o, filtAns x Y := by
  rintro _ o Y rfl
  exact out_tryFiltration (o.mono h)

theorem sure_tried {P} (h : t.Sure filtAns P) : (t.attempted (tryFiltration N)).Sure tryAns fun o => ∀ a ∈ o, P a :=
  fun _ o a e => h a (sure_attempted (fun x _ => answers (fun _ _ => id) x) _ o a e)

theorem asks_tried {ok} (h : t.Asks filtAns ok) : (t.attempted (tryFiltration N)).Asks tryAns ok :=
  .bind (asks_hosted (serves_attempted fun x _ => answers (fun _ _ => id) x) trivial
    fun x _ o _ => .bind (tryFiltration_asks (h x o)) fun _ _ => .pure) fun _ _ => .pure

variable (once : ∀ p c, t.wp ((Laws.on filtAns).fn fun _ => p) c 0 ≤ c + p)
include once

theorem wp_tried {T c : ℝ≥0∞} :
    (t.attempted (tryFiltration N)).wp ((Laws.on tryAns).fn fun _ => T) c 0 ≤ c + (N * (T + c) + c) :=
  (wp_hosted_le_cost (serves_attempted fun x _ => answers (fun _ _ => id) x) trivial
    (Laws.good_of (fun _ _ h => h) _) fun _ _ _ _ => tryFiltration_wp).trans (once _ c)

theorem prob_tried : (t.attempted (tryFiltration N)).prob tryLaws (· = none) ≤ (1 / 2) ^ N := by
  have laws x o : tryLaws.ans x o → tryAns x o := fun ⟨_, h, h'⟩ => h.1 _ h'
  have := prob_hosted_le (s := ()) (serves_attempted fun x _ => answers (N := N) laws x) trivial
    (fun _ _ _ _ => by simpa using tryFiltration_prob) (once 1 0)
  simpa [attempted] using this

end

theorem Feas.tried {Γ : Ctx} {N : Γ.ι → ℕ} {α : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc.Injective (α i)]
    {t : ∀ i, Alg filtSig (α i)} (hN : PolyU Γ N) (h : Feas Γ (fun _ => filtAns) t)
    (valid : ∀ i, (t i).Asks filtAns FiltQuery.Valid)
    (once : ∀ i p c, (t i).wp ((Laws.on filtAns).fn fun _ => p) c 0 ≤ c + p) :
    Feas Γ (fun _ => tryAns) fun i => (t i).attempted (QL.tryFiltration (N i)) :=
  attempted (h.brisk ⟨_, .const 2, fun i => (once i 1 1).trans_eq (by norm_num)⟩)
    (tryQuery hN.weaken .var (.filtrationOf (by poly) fun p => (valid _ _ p.2.2).posDef))
    (fun _ x _ => answers (fun _ _ => id) x) fun _ _ => trivial

/-! ## Corollary 11.15, its query being answered by executions of the algorithm of Corollary 9.9 -/

section
variable {r N n k : ℕ} {q : Given r} {τ : Fin r → ℚ} {R : ℚ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {ϱ w l : ℝ}
  (H : DecodeData n k q b Λ ζ 1 ϱ w l R)
include H

theorem tryBdd_wp {T c : ℝ≥0∞} :
    (tryBdd N n q τ R).wp ((Laws.on tryAns).fn fun _ => T) c 0 ≤ c + (N * (T + c) + c) := wp_tried (bdd_wp_le H)

theorem tryBdd_prob : (tryBdd N n q τ R).prob tryLaws (· = none) ≤ (1 / 2) ^ N := by
  simpa [tryBdd] using prob_tried (N := N) (bdd_wp_le (τ := τ) H)

theorem tryBdd_asks : (tryBdd N n q τ R).Asks tryAns fun x => x.Valid ∧ x.n = n ∧ x.k = k + 1 :=
  (asks_tried (bdd_asks H)).bind fun _ _ => .pure

theorem tryBdd_sure (hmin : .ofReal (2 * ϱ) < extendedMinNormalizedDet Λ) :
    (tryBdd N n q τ R).Sure tryAns fun o => ∀ l ∈ o, IsNearList b (rationalPoint b τ) ϱ l ∧ l.length ≤ 1 := by
  rintro _ ⟨_ | y, o, rfl⟩ _ ⟨⟩
  obtain ⟨l, rfl, h⟩ := sure_tried (bdd_list H hmin) _ o y rfl
  exact h

end

theorem Feas.tryBdd {Γ : Ctx} {r N n k : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {τ : ∀ i, Fin (r i) → ℚ} {R : Γ.ι → ℚ}
    (hN : PolyU Γ N) (hn : PolyU Γ n) (hq : Poly Γ q) (hτ : Poly Γ τ) (hR : Poly Γ R)
    (hv : ∀ i, (q i).Valid (n i) (k i)) (h0 : ∀ i, 0 < R i) :
    Feas Γ (fun _ => tryAns) fun i => tryBdd (N i) (n i) (q i) (τ i) (R i) :=
  have H i := (hv i).realizes.decodeData_sqrt ((hv i).realizes.isModLat (hv i)) le_rfl (h0 i)
  bind (tried hN (bdd hn hq hτ hR hv h0) (fun i => (bdd_asks (H i)).mono fun _ => And.left) fun i => bdd_wp_le (H i))
    (pure (by poly))

end QL
