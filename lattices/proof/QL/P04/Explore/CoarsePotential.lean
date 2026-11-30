/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.CoarseDichotomy
public import QL.P04.State.State
import QL.LinAlg.Positive.Potential
import QL.P04.Prelim.Lattice
import QL.Num.Logs.Basic
import QL.Analysis.Matrix.Functions
import QL.Analysis.Operator.DetTrace
import QL.Lattice.Reduce.Reduced
import QL.LinAlg.Matrix.Inverse
public import QL.LinAlg.Positive.RankOne
public import QL.LinAlg.Field.Dimension

/-! # Paper 4, Section 7.2: the potential function

Lemmas 7.6, 7.7 and 7.9, and what the proof of Proposition 7.13 takes from them. -/

public section

namespace QL.P04

open Matrix Real Euclid
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Section 7.2: Lemmas 7.6, 7.7, 7.9 -/

section
variable {n f h : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Proof of Lemma 7.6: an update doubles `det(I + Q)`. -/
private theorem two_mul_det_le {Q : Op n f ℝ} (hQ : Q.PosSemidef) {η s : ℝ} (hη : 0 < η) (hs : 0 < s) (hf : 1 ≤ f)
    {g x : Matrix (Fin n) (Fin f) ℝ} (hx : ‖x‖ ≤ s / 8) (good : quad Q (vec x) ≤ 48 * frob x ^ 2)
    (large : η / 2 ≤ |frobIp g x|) :
    2 * (1 + Q).det ≤ (1 + Q + (η ^ 2 / (4 * f * s ^ 2))⁻¹ • vecMulVec (vec g) (vec g)).det := by
  have posDef : (1 + Q).PosDef := PosDef.one.add_posSemidef hQ
  set c := η ^ 2 / (4 * f * s ^ 2)
  have c_pos : 0 < c := by positivity
  have frob_le : frob x ^ 2 ≤ f * s ^ 2 / 64 :=
    calc frob x ^ 2 ≤ f * ‖x‖ ^ 2 := by simpa using frob_sq_le x
      _ ≤ f * (s / 8) ^ 2 := by gcongr
      _ = _ := by ring
  have nonzero : vec x ≠ 0 := fun zero => by simp [frobIp, zero, (half_pos hη).not_ge] at large
  have pos := posDef.quad_pos nonzero
  have quad_le : quad (1 + Q) (vec x) ≤ 49 * (f * s ^ 2 / 64) := by
    rw [map_add quad, Pi.add_apply, quad_one, ← frobIp, ← frob_sq_eq]
    linarith
  have cauchySchwarz : c ≤ quad (1 + Q)⁻¹ (vec g) :=
    calc c ≤ 16 * η ^ 2 / (49 * f * s ^ 2) := by logs [c]
      _ = (η / 2) ^ 2 / (49 * (f * s ^ 2 / 64)) := by ring
      _ ≤ |frobIp g x| ^ 2 / quad (1 + Q) (vec x) := by gcongr
      _ ≤ quad (1 + Q)⁻¹ (vec g) := by
          rw [sq_abs, div_le_iff₀ pos]
          exact dotProduct_sq_le posDef _ _
  calc 2 * (1 + Q).det = (1 + Q).det * (1 + c⁻¹ * c) := by rw [inv_mul_cancel₀ c_pos.ne']; ring
    _ ≤ (1 + Q).det * (1 + c⁻¹ * quad (1 + Q)⁻¹ (vec g)) := by gcongr
    _ = _ := (det_add_smul_vecMulVec posDef.isUnit_det ..).symm

/-- PAPER. P04 Lemma 7.6. -/
theorem lem_accu (hd : Dims n f h) {η s : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hs : 1 ≤ s) {r : ℕ}
    (g x : Fin r → Matrix (Fin n) (Fin f) ℝ) (hg : ∀ i, frob (g i) ≤ 3) (hx : ∀ i, ‖x i‖ ≤ s / 8)
    (hQ : ∀ i, quad ((η ^ 2 / (4 * f * s ^ 2))⁻¹ • ∑ l ∈ Finset.Iio i, vecMulVec (vec (g l)) (vec (g l))) (vec (x i)) ≤
      48 * frob (x i) ^ 2) (hgx : ∀ i, η / 2 ≤ |frobIp (g i) (x i)|) :
    r ≤ 2 * n * f * logb 2 (20 / (η ^ 2 / (4 * f * s ^ 2))) := by
  have hf := hd.one_le
  have hn := hf.trans hd.le
  have size_pos : 0 < n * f := Nat.mul_pos hn hf
  have size_real : (0 : ℝ) < n * f := mod_cast size_pos
  set c := η ^ 2 / (4 * f * s ^ 2) with hc
  have c_pos : 0 < c := by positivity
  have c_le : c ≤ 1 := by logs [c]
  have : Nonempty (Fin n × Fin f) := Fintype.card_pos_iff.1 (by simpa using size_pos)
  have short (l) : vec (g l) ⬝ᵥ vec (g l) ≤ 9 := by
    rw [← frobIp, ← frob_sq_eq]
    nlinarith [hg l, norm_nonneg (matVec (g l))]
  have doubling : 2 ^ r ≤ (regularizedGram 1 c⁻¹ (fun l => vec (g l)) .univ).det := by
    simpa using two_pow_mul_le_det (a := 1) (c := c⁻¹) (g := fun l => vec (g l)) (fun i => by
      simpa only [regularizedGram, one_smul, ← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self, smul_add,
        add_right_comm, ← add_assoc] using two_mul_det_le ((posSemidef_sum_vecMulVec _ _).smul (inv_pos.2 c_pos).le)
        hη (by positivity) hf (hx i) (hQ i) (hgx i)) r le_rfl
  have means : (2 : ℝ) ^ r ≤ (1 + 9 * r / (n * f * c)) ^ (n * f) :=
    doubling.trans ((det_regularizedGram_le zero_le_one (inv_pos.2 c_pos).le short).trans_eq (by simp; congr 1; field))
  set ξ : ℝ := r / (n * f) with hξ
  have ξ_nonneg : 0 ≤ ξ := by positivity
  have root : 2 ^ ξ ≤ 1 + 9 * ξ / c := by
    refine le_of_pow_le_pow_left₀ size_pos.ne' (by positivity) ?_
    rw [← rpow_mul_natCast zero_le_two, hξ, Nat.cast_mul, div_mul_cancel₀ _ size_real.ne', rpow_natCast,
      ← mul_div_assoc, div_div]
    exact means
  have one_add_le : 1 + ξ ≤ 2 * 2 ^ (ξ / 2) :=
    calc 1 + ξ ≤ 2 * (1 + 0.3 * ξ + (0.3 * ξ) ^ 2 / 2) := by nlinarith [sq_nonneg (0.3 * ξ - 1)]
      _ ≤ 2 * exp (0.3 * ξ) := by gcongr; exact quadratic_le_exp_of_nonneg (by positivity)
      _ ≤ 2 * exp (log 2 * (ξ / 2)) := by gcongr 2 * exp ?_; nlinarith [log_two_gt_d9]
      _ = _ := by rw [rpow_def_of_pos two_pos]
  have half_le : 2 ^ (ξ / 2) * 2 ^ (ξ / 2) ≤ 20 / c * 2 ^ (ξ / 2) :=
    calc (2 : ℝ) ^ (ξ / 2) * 2 ^ (ξ / 2) = 2 ^ ξ := by rw [← rpow_add two_pos, add_halves]
      _ ≤ 1 + 9 * ξ / c := root
      _ ≤ 10 / c * (1 + ξ) := by field_simp; linarith
      _ ≤ 10 / c * (2 * 2 ^ (ξ / 2)) := by gcongr
      _ = 20 / c * 2 ^ (ξ / 2) := by ring
  have log_ge := (le_logb_iff_rpow_le one_lt_two (by positivity)).2 (le_of_mul_le_mul_right half_le (by positivity))
  rw [hξ, div_div, div_le_iff₀ (by positivity)] at log_ge
  linarith

/-! ### The potential function -/

variable {c : ℝ} {N : Matrix ι ι ℝ}

omit [Fintype ι] in
private theorem posDef_one_add (hc : 1 ≤ c) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : (1 + c • A).PosDef :=
  PosDef.one.add_posSemidef (hA.smul (zero_le_one.trans hc))

private theorem log_det_one_add_mono (hc : 1 ≤ c) {A A' : Matrix ι ι ℝ} (hA : A.PosSemidef) (le : A ≤ A') :
    log (1 + c • A).det ≤ log (1 + c • A').det :=
  (posDef_one_add hc hA).log_det_mono (add_le_add_right (smul_le_smul_of_nonneg_left le (zero_le_one.trans hc)) _)

/-- PAPER. P04 Lemma 7.7, part (a). -/
theorem po_range (hc : 1 ≤ c) (hN : 1 ≤ N) : 0 ≤ phi c N ∧ phi c N ≤ Fintype.card ι * log (1 + c) := by
  have inv_psd := (PosDef.one.of_le hN).inv.posSemidef
  refine ⟨by simpa [phi] using log_det_one_add_mono hc .zero inv_psd.nonneg, ?_⟩
  calc phi c N ≤ log (1 + c • (1 : Matrix ι ι ℝ)⁻¹).det := log_det_one_add_mono hc inv_psd (inv_anti .one hN)
    _ = log ((1 + c) • (1 : Matrix ι ι ℝ)).det := by rw [inv_one, add_smul, one_smul]
    _ = _ := by rw [det_smul, det_one, mul_one, log_pow]

/-- PAPER. P04 Lemma 7.7, part (b). The rows of `E` are an orthonormal basis of a subspace. -/
theorem po_mono (hc : 1 ≤ c) (hN : 1 ≤ N) :
    (∀ N', N ≤ N' → phi c N' ≤ phi c N) ∧ ∀ E : Matrix κ ι ℝ, E * Eᵀ = 1 → phi c (E * N * Eᵀ) ≤ phi c N := by
  have posDef := PosDef.one.of_le hN
  refine ⟨fun N' le => log_det_one_add_mono hc (posDef.of_le le).inv.posSemidef (inv_anti posDef le), fun E hE => ?_⟩
  have compressed : (E * N * Eᵀ).PosDef := posDef.conj fun v w same => by simpa [hE] using congrArg (· ᵥ* Eᵀ) same
  have inv_le : Eᵀ * (E * N * Eᵀ)⁻¹ * Eᵀᵀ ≤ N⁻¹ :=
    le_of_quad (compressed.inv.isSymm.conj _) posDef.inv.isSymm fun y => by
      have maximum := two_mul_dotProduct_sub_le posDef y (((E * N * Eᵀ)⁻¹ *ᵥ (y ᵥ* Eᵀ)) ᵥ* E)
      rw [← quad_mul_mul, quad_apply, mulVec_inv_cancel _ compressed.isUnit_det,
        ← mulVec_transpose E, dotProduct_mulVec, dotProduct_comm _ (y ᵥ* Eᵀ)] at maximum
      rw [quad_mul_mul, quad_apply]
      linarith
  calc phi c (E * N * Eᵀ) = log (1 + c • (Eᵀ * (E * N * Eᵀ)⁻¹ * Eᵀᵀ)).det := by
        rw [Matrix.mul_assoc Eᵀ, ← Matrix.mul_smul, det_one_add_mul_comm, Matrix.smul_mul, transpose_transpose,
          Matrix.mul_assoc _ E, hE, Matrix.mul_one, phi]
    _ ≤ phi c N := log_det_one_add_mono hc (compressed.inv.posSemidef.conj Eᵀ) inv_le

/-- `-ln det(I - Y) ≥ tr Y` for `Y = E^(-1/2) Δ E^(-1/2)`. -/
private theorem log_det_sub {E Δ : Matrix ι ι ℝ} (hE : E.PosDef) (h : (E - Δ).PosDef) :
    log (E - Δ).det ≤ log E.det - (E⁻¹ * Δ).trace := by
  obtain ⟨P, a, d⟩ := exists_simDiag (B := Δ) hE (by simpa using hE.1.sub h.1)
  have pos (i) : 0 < 1 - 1 * a i := sub_pos.2 ((d.posDef_sub_iff 1).1 (by rwa [one_smul]) i)
  calc log (E - Δ).det = log E.det + ∑ i, log (1 - 1 * a i) := by
        rw [← log_prod fun i _ => (pos i).ne', ← log_mul hE.det_pos.ne' (Finset.prod_pos fun i _ => pos i).ne',
          ← d.det_sub, one_smul]
    _ ≤ log E.det + ∑ i, -a i := by gcongr with i; linarith [log_le_sub_one_of_pos (pos i)]
    _ = _ := by rw [d.trace_inv_mul, Finset.sum_neg_distrib, sub_eq_add_neg]; rfl

/-- Proof of Lemma 7.7 (c): `Π ⪰ (I - P)/2` gives `tr(Π D) ≥ (tr D - l/64)/2`. -/
private theorem le_trace_inv_mul (hc : 1 ≤ c) (hN : N.PosDef) {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (small : D ≤ (1 / 64 : ℝ) • 1) :
    1 / 2 * (D.trace - 1 / 64 * eigCount N (Set.Ici c)) ≤ ((1 + c⁻¹ • N)⁻¹ * D).trace := by
  obtain ⟨O, a, spec⟩ := hN.isSymm.exists_spectral
  have pos := spec.posDef_iff.1 hN
  have proj := spec.cfc fun x => if c ≤ x then 1 else 0
  set P := cfc (fun x : ℝ => if c ≤ x then (1 : ℝ) else 0) N
  have half_le : (1 / 2 : ℝ) • (1 - P) ≤ (1 + c⁻¹ • N)⁻¹ := by
    have inverse := (spec.spectral_one.add (spec.smul c⁻¹)).inv fun i => by have := pos i; positivity
    refine (((spec.spectral_one.sub proj).smul _).le_iff inverse).2 fun i => ?_
    have := pos i
    split_ifs with above
    · rw [sub_self, mul_zero]
      positivity
    · rw [sub_zero, mul_one, one_div]
      gcongr
      linarith [(inv_mul_le_one₀ (by positivity)).2 (not_le.1 above).le]
  have trace_le : (P * D).trace ≤ 1 / 64 * eigCount N (Set.Ici c) := by
    simpa [proj.trace_eq, spec.eigCount_eq] using
      trace_mul_mono_right (proj.posSemidef_iff.2 fun i => by positivity) small
  calc _ ≤ 1 / 2 * (D.trace - (P * D).trace) := by gcongr
    _ = ((1 / 2 : ℝ) • (1 - P) * D).trace := by simp [Matrix.sub_mul]
    _ ≤ _ := trace_mul_mono half_le hD

/-- PAPER. P04 Lemma 7.7, part (c). The number of eigenvalues that are at least `c` is the dimension of the span of
their eigenvectors. -/
theorem po_move (hc : 1 ≤ c) (hN : 1 ≤ N) {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (norm_le : ‖D‖ ≤ 1 / 64) :
    let l := Module.finrank ℝ (Submodule.span ℝ {v : ι → ℝ | ∃ μ, c ≤ μ ∧ N *ᵥ v = μ • v})
    phi c (CFC.sqrt N * (1 + D) * CFC.sqrt N) ≤ phi c N - 0.49 * (D.trace - 1 / 64 * l) := by
  intro l
  have count : eigCount N (Set.Ici c) = l := (finrank_span_eigenvectors N (Set.Ici c)).symm
  have c_ne : c ≠ 0 := by positivity
  have posDef := PosDef.one.of_le hN
  have small : D ≤ (1 / 64 : ℝ) • 1 := (hD.norm_le_iff (by norm_num)).1 norm_le
  set R := CFC.sqrt N
  have sq_eq : R * R = N := CFC.sqrt_mul_sqrt_self N posDef.posSemidef.nonneg
  have symm : Rᵀ = R := transpose_sqrt N
  have unit : IsUnit R.det := posDef.isUnit_det_sqrt
  have larger : N ≤ R * (1 + D) * R := by
    simpa only [symm, Matrix.mul_one, sq_eq] using conj_mono (le_add_of_nonneg_right hD.nonneg : 1 ≤ 1 + D) R
  have le_gain : (64 / 65 : ℝ) • D ≤ 1 - (1 + D)⁻¹ := by
    obtain ⟨O, a, spec⟩ := hD.isSymm.exists_spectral
    have nonneg := spec.posSemidef_iff.1 hD
    refine ((spec.smul _).le_iff (spec.spectral_one.sub ((spec.spectral_one.add spec).inv fun i => by
      linarith [nonneg i]))).2 fun i => ?_
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ (by linarith [nonneg i])]
    nlinarith [nonneg i, (spec.le_smul_iff _).1 small i]
  set Δ := R⁻¹ * (1 - (1 + D)⁻¹) * R⁻¹ with hΔ
  have sub_eq : 1 + c • N⁻¹ - c • Δ = 1 + c • (R * (1 + D) * R)⁻¹ := by
    simp only [hΔ, ← sq_eq, Matrix.mul_inv_rev, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub,
      Matrix.mul_assoc]
    abel
  have conj_eq : R * (1 + c • N⁻¹) * R = c • (1 + c⁻¹ • N) := by
    simp [← sq_eq, Matrix.mul_inv_rev, Matrix.mul_add, Matrix.add_mul, mul_nonsing_inv_cancel_left _ _ unit,
      nonsing_inv_mul _ unit, smul_smul, c_ne, add_comm]
  have Pi_eq : c • (R⁻¹ * (1 + c • N⁻¹)⁻¹ * R⁻¹) = (1 + c⁻¹ • N)⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, ← Matrix.mul_assoc, conj_eq, Matrix.inv_smul_of_ne c_ne,
      smul_inv_smul₀ c_ne]
  have Spectral.trace_eq : ((1 + c • N⁻¹)⁻¹ * c • Δ).trace = ((1 + c⁻¹ • N)⁻¹ * (1 - (1 + D)⁻¹)).trace := by
    rw [← Pi_eq, hΔ, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_smul, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have drop : phi c (R * (1 + D) * R) ≤ phi c N - 32 / 65 * (D.trace - 1 / 64 * l) :=
    calc phi c (R * (1 + D) * R) = log (1 + c • N⁻¹ - c • Δ).det := by rw [sub_eq, phi]
      _ ≤ phi c N - ((1 + c • N⁻¹)⁻¹ * c • Δ).trace := log_det_sub (posDef_one_add hc posDef.inv.posSemidef)
          (sub_eq ▸ posDef_one_add hc (posDef.of_le larger).inv.posSemidef)
      _ ≤ phi c N - ((1 + c⁻¹ • N)⁻¹ * (64 / 65 : ℝ) • D).trace :=
        Spectral.trace_eq ▸ sub_le_sub_left (trace_mul_mono_right
          (PosDef.one.add_posSemidef (posDef.posSemidef.smul (by positivity))).inv.posSemidef le_gain) _
      _ = phi c N - 64 / 65 * ((1 + c⁻¹ • N)⁻¹ * D).trace := by rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
      _ ≤ phi c N - 64 / 65 * (1 / 2 * (D.trace - 1 / 64 * l)) := by grw [← le_trace_inv_mul hc posDef hD small, count]
      _ = _ := by ring
  rcases le_total (1 / 64 * l : ℝ) D.trace with many | few
  · grw [drop, show (0.49 : ℝ) ≤ 32 / 65 by norm_num]
  · linarith [(po_mono (κ := ι) hc hN).1 _ larger]

/-! ### Small singular values -/

omit [DecidableEq ι] in
private theorem nsmall_eq (h : ℕ) (P : Matrix ι ι ℝ) : nsmall h P = eigCount (Pᵀ * P) (Set.Iio ((2 ^ (12 * h)) ^ 2)) :=
  (finrank_span_eigenvectors _ {μ | √μ < 2 ^ (12 * h)}).trans
    (congrArg (eigCount (Pᵀ * P)) (Set.ext fun _ => sqrt_lt' (by positivity)))

/-- `‖A w‖ ≥ ‖w‖` for `A ⪰ I`. -/
private theorem dot_le {A : Matrix ι ι ℝ} (h : 1 ≤ A) (w : ι → ℝ) : w ⬝ᵥ w ≤ (A *ᵥ w) ⬝ᵥ (A *ᵥ w) := by
  rw [← norm₂_sq, ← norm₂_sq]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa using le_norm₂_mulVec (c := 1) (by simpa [quad_one] using quad_mono h w)) 2

private theorem dot_le_prod {l : List (Matrix ι ι ℝ × Submodule ℝ (ι → ℝ))} (hl : ∀ x ∈ l, 1 ≤ x.1 ∧ Expands x.1 x.2)
    (w : ι → ℝ) : w ⬝ᵥ w ≤ ((l.map (·.1)).prod *ᵥ w) ⬝ᵥ ((l.map (·.1)).prod *ᵥ w) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    exact (ih fun y hy => hl y (.tail _ hy)).trans (dot_le (hl x (.head _)).1 _)

/-- The space `E` in the proof of Lemma 7.9, for the last `j` factors. -/
private theorem exists_expanded {l : List (Matrix ι ι ℝ × Submodule ℝ (ι → ℝ))}
    (hl : ∀ x ∈ l, 1 ≤ x.1 ∧ Expands x.1 x.2) {a : ℝ} {j : ℕ} (hj : j ≤ l.length)
    (dim : ∀ x ∈ l.take j, Module.finrank ℝ x.2 ≤ a) :
    ∃ E : Submodule ℝ (ι → ℝ), Fintype.card ι ≤ Module.finrank ℝ E + j * a ∧
      ∀ w ∈ E, (3 / 2) ^ j * norm₂ w ≤ norm₂ ((l.map (·.1)).prod *ᵥ w) := by
  induction j generalizing l with
  | zero => exact ⟨⊤, by simp, fun w _ => by simpa [norm₂_eq_sqrt_dot] using sqrt_le_sqrt (dot_le_prod hl w)⟩
  | succ j ih =>
    obtain _ | ⟨x, t⟩ := l
    · simp at hj
    obtain ⟨E, hE, lower⟩ := ih (fun y hy => hl y (.tail _ hy)) (by simpa using hj) fun y hy => dim y (.tail _ hy)
    let pairing : (ι → ℝ) →ₗ[ℝ] Module.Dual ℝ x.2 :=
      x.2.subtype.dualMap ∘ₗ dotProductBilin ℝ ℝ ∘ₗ (t.map Prod.fst).prod.mulVecLin
    have codim : Module.finrank ℝ E ≤ Module.finrank ℝ ↥(E ⊓ LinearMap.ker pairing) + Module.finrank ℝ x.2 := by
      rw [← pairing.finrank_map_add_finrank_inf_ker E, add_comm, ← Subspace.dual_finrank_eq (V := x.2)]
      exact Nat.add_le_add_left (Submodule.finrank_le _) _
    refine ⟨E ⊓ LinearMap.ker pairing, by num [dim x (.head _)], fun w hw => ?_⟩
    grw [List.map_cons, List.prod_cons, ← mulVec_mulVec, pow_succ', mul_assoc, lower w hw.1]
    exact (hl x (.head _)).2 _ fun b hb => (dotProduct_comm ..).trans (LinearMap.congr_fun hw.2 ⟨b, hb⟩)

/-- PAPER. P04 Lemma 7.9. The list is `[(P_r, 𝒜_r), …, (P_1, 𝒜_1)]`. -/
theorem lem_stretch (l : List (Matrix ι ι ℝ × Submodule ℝ (ι → ℝ))) (hl : ∀ x ∈ l, 1 ≤ x.1 ∧ Expands x.1 x.2) :
    1 ≤ (l.map (·.1)).prodᵀ * (l.map (·.1)).prod ∧ nsmall h (l.map (·.1)).prod ≤ nsmall h (l.tail.map (·.1)).prod ∧
    ∀ a : ℝ, 21 * h ≤ l.length → (∀ x ∈ l.take (21 * h), Module.finrank ℝ x.2 ≤ a) →
      nsmall h (l.map (·.1)).prod ≤ 21 * h * a := by
  have symm (A : Matrix ι ι ℝ) : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self A
  refine ⟨le_of_quad isSymm_one (symm _) fun w => ?_, ?_, fun a long dim_le => ?_⟩
  · rw [quad_transpose_mul, quad_one]
    exact dot_le_prod hl w
  · rw [nsmall_eq, nsmall_eq]
    refine eigCount_anti (symm _) (symm _) (le_of_quad (symm _) (symm _) fun w => ?_) _
    cases l with
    | nil => rfl
    | cons x t =>
      rw [quad_transpose_mul, quad_transpose_mul, List.map_cons, List.prod_cons, ← mulVec_mulVec]
      exact dot_le (hl x (.head _)).1 _
  obtain ⟨E, hE, lower⟩ := exists_expanded hl long dim_le
  have growth : (2 : ℝ) ^ (12 * h) ≤ (3 / 2) ^ (21 * h) := by
    rw [pow_mul, pow_mul]
    gcongr
    norm_num
  have courantFischer := eigCount_add_le (symm (l.map (·.1)).prod) (c := (2 ^ (12 * h)) ^ 2) (E := E) fun w hw => by
    grw [quad_transpose_mul, ← norm₂_sq, ← norm₂_sq, ← mul_pow, growth, lower w hw]
  rw [nsmall_eq]
  num

end

/-! ## Proof of Proposition 7.13: determinants and the potential function -/

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {G N : Matrix ι ι ℝ} {c : ℝ}

/-- The matrix in an orthonormal basis of the operator that has the Gram matrix `N` on a basis with the Gram matrix
`G`. -/
@[expose] noncomputable def orthMatrix (G N : Matrix ι ι ℝ) : Matrix ι ι ℝ := (CFC.sqrt G)⁻¹ * N * (CFC.sqrt G)⁻¹ᵀ

private theorem sqrt_conj_orthMatrix (hG : G.PosDef) (N) : CFC.sqrt G * orthMatrix G N * (CFC.sqrt G)ᵀ = N := by
  rw [orthMatrix, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hG.isUnit_det_sqrt,
    transpose_one, Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hG.isUnit_det_sqrt]

private theorem orthMatrix_self (hG : G.PosDef) : orthMatrix G G = 1 := inv_sqrt_conj hG

private theorem det_eq_mul_det_orthMatrix (hG : G.PosDef) (N) : N.det = G.det * (orthMatrix G N).det := by
  conv_lhs => rw [← sqrt_conj_orthMatrix hG N]
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, hG.posSemidef.sqrt_mul_transpose]

/-- The vectors with the coordinates in the rows of `C` span a subspace, to which the operators are compressed. -/
private theorem exists_compression (hG : G.PosDef) {C : Matrix κ ι ℝ} (hC : (C * G * Cᵀ).PosDef) :
    ∃ E : Matrix κ ι ℝ, E * Eᵀ = 1 ∧ ∀ N, orthMatrix (C * G * Cᵀ) (C * N * Cᵀ) = E * orthMatrix G N * Eᵀ := by
  have compress (N) : orthMatrix (C * G * Cᵀ) (C * N * Cᵀ) = (CFC.sqrt (C * G * Cᵀ))⁻¹ * C * CFC.sqrt G *
      orthMatrix G N * ((CFC.sqrt (C * G * Cᵀ))⁻¹ * C * CFC.sqrt G)ᵀ := by
    conv_lhs => rw [orthMatrix, ← sqrt_conj_orthMatrix hG N]
    simp only [transpose_mul, Matrix.mul_assoc]
  exact ⟨_, by rw [← orthMatrix_self hC, compress, orthMatrix_self hG, Matrix.mul_one], compress⟩

/-- Lemma 7.7 (c) for `D' = N^(-1/2) yᵀ y N^(-1/2)`; at most `ln det N / ln c` eigenvalues of `N` are at least `c`. -/
private theorem phi_add_le (hc : 1 < c) (hN : 1 ≤ N) (y : Matrix κ ι ℝ) (small : y * N⁻¹ * yᵀ ≤ (1 / 64 : ℝ) • 1) :
    phi c (N + yᵀ * y) ≤ phi c N - 0.49 * ((y * N⁻¹ * yᵀ).trace - 1 / 64 * (log N.det / log c)) := by
  have posDef := PosDef.one.of_le hN
  have sq_eq : CFC.sqrt N * CFC.sqrt N = N := CFC.sqrt_mul_sqrt_self N posDef.posSemidef.nonneg
  have symm : (CFC.sqrt N)⁻¹ᵀ = (CFC.sqrt N)⁻¹ := by rw [transpose_nonsing_inv, transpose_sqrt]
  set Y := y * (CFC.sqrt N)⁻¹ with hY
  have outer : Y * Yᵀ = y * N⁻¹ * yᵀ := by
    conv_rhs => rw [← sq_eq, Matrix.mul_inv_rev]
    simp only [hY, transpose_mul, symm, Matrix.mul_assoc]
  have inner : N + yᵀ * y = CFC.sqrt N * (1 + Yᵀ * Y) * CFC.sqrt N := by
    simp [hY, symm, Matrix.mul_add, Matrix.add_mul, sq_eq, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ posDef.isUnit_det_sqrt, nonsing_inv_mul _ posDef.isUnit_det_sqrt]
  have norm_le : ‖Yᵀ * Y‖ ≤ 1 / 64 := by
    rw [l2_opNorm_transpose_mul, ← l2_opNorm_mul_transpose]
    exact ((posSemidef_mul_transpose Y).norm_le_iff (by norm_num)).2 (outer ▸ small)
  have count : (eigCount N (Set.Ici c) : ℝ) ≤ log N.det / log c := by
    rw [le_div_iff₀ (log_pos hc), ← log_pow]
    exact log_le_log (by positivity) (pow_eigCount_le_det hN hc.le)
  have move : phi c (CFC.sqrt N * (1 + Yᵀ * Y) * CFC.sqrt N) ≤
      phi c N - 0.49 * ((Yᵀ * Y).trace - 1 / 64 * eigCount N (Set.Ici c)) :=
    finrank_span_eigenvectors N (Set.Ici c) ▸ po_move hc.le hN (posSemidef_transpose_mul Y) norm_le
  rw [← outer, trace_mul_comm]
  linarith [inner ▸ move]

/-- A determinant after a map that decreases no norm (end of the proof of Proposition 7.13). -/
private theorem det_stretch {C : Matrix κ ι ℝ} (hC : (C * Cᵀ).PosDef) {A : Matrix ι ι ℝ} (hA : 1 ≤ Aᵀ * A) (h : ℕ) :
    (C * Cᵀ).det * ((2 ^ (12 * h)) ^ 2) ^ (Fintype.card κ - nsmall h A) ≤ (C * (Aᵀ * A) * Cᵀ).det := by
  obtain ⟨E, hE, compress⟩ := exists_compression .one (C := C) (by rwa [Matrix.mul_one])
  have symm := isSymm_transpose_mul_self A
  have compressed : orthMatrix (C * Cᵀ) (C * (Aᵀ * A) * Cᵀ) = E * (Aᵀ * A) * Eᵀ := by
    simpa [orthMatrix] using compress (Aᵀ * A)
  have interlace := eigCount_compress symm (O := Eᵀ) hE ((2 ^ (12 * h)) ^ 2)
  rw [transpose_transpose] at interlace
  have total := eigCount_add (symm.conj E) ((2 ^ (12 * h)) ^ 2)
  rw [det_eq_mul_det_orthMatrix hC (C * _ * _), compressed, nsmall_eq]
  refine mul_le_mul_of_nonneg_left ?_ hC.det_pos.le
  calc _ ≤ ((2 ^ (12 * h)) ^ 2 : ℝ) ^ eigCount (E * (Aᵀ * A) * Eᵀ) (Set.Ici ((2 ^ (12 * h)) ^ 2)) :=
        pow_le_pow_right₀ (by num) (by omega)
    _ ≤ _ := pow_eigCount_le_det (by simpa only [Matrix.mul_one, hE] using conj_mono hA E) (by num)

end

variable {P : Par} {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}

/-- `χ = 10⁹ h⁵` -/
@[expose] noncomputable def Par.χ (P : Par) : ℕ := 10 ^ 9 * P.h ^ 5

/-- `φ_c(N̄)` for `N̄ = 2N/e_l²`, `c = 2^(4hχ)`. -/
@[expose] noncomputable def State.pot (B : Matrix (Fin P.n) (Fin P.n) ℝ) (s : State ℝ P.n) : ℝ :=
  phi (2 ^ (4 * P.h * P.χ)) (orthMatrix (((P.e s.l : ℝ) ^ 2 / 2) • s.gram B) s.N)

namespace State

private theorem Pre.posDef_scaled (h : s.Pre B) : (((P.e s.l : ℝ) ^ 2 / 2) • s.gram B).PosDef :=
  h.posDef_gram.smul (by positivity)

/-- `N̄ ⪰ I`, by (Schur bound). -/
private theorem Pre.one_le_bar (h : s.Pre B) : 1 ≤ orthMatrix (((P.e s.l : ℝ) ^ 2 / 2) • s.gram B) s.N :=
  (orthMatrix_self h.posDef_scaled).ge.trans (conj_mono h.inv_N _)

theorem Pre.pot_range (h : s.Pre B) : 0 ≤ s.pot B ∧ s.pot B ≤ 3 * P.h * s.f * P.χ := by
  obtain ⟨nonneg, le⟩ := po_range (one_le_pow₀ (n := 4 * P.h * P.χ) one_le_two) h.one_le_bar
  have large : 10 ≤ P.χ := by logs [Par.χ, P.eight_le_h]
  refine ⟨nonneg, le.trans ?_⟩
  rw [Fintype.card_fin, show (3 * P.h * s.f * P.χ : ℝ) = s.f * (3 * P.h * P.χ) by ring]
  gcongr
  logs [P.eight_le_h]

theorem Valid.pot_noise (h : s.Valid B) {Δ : Matrix (Fin s.f) (Fin s.f) ℝ} (hΔ : Δ.PosSemidef) :
    (s.noise Δ).pot B ≤ s.pot B := by
  rw [pot, (h.noise hΔ).2.1]
  exact (po_mono (κ := Fin s.f) (one_le_pow₀ one_le_two) h.one_le_bar).1 _
    (conj_mono (le_add_of_nonneg_right (hΔ.conj _).nonneg) _)

theorem Compressed.pot_le {t C} (c : Compressed B s t C) (h : s.Pre B) : t.pot B ≤ s.pot B := by
  have scaled : ((P.e t.l : ℝ) ^ 2 / 2) • t.gram B = C * ((P.e s.l : ℝ) ^ 2 / 2) • s.gram B * Cᵀ := by
    rw [c.gram, c.l, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨E, hE, compress⟩ := exists_compression h.posDef_scaled (scaled ▸ c.pre.posDef_scaled)
  rw [pot, scaled, c.N, compress]
  exact (po_mono (one_le_pow₀ one_le_two) h.one_le_bar).2 E hE

/-- (7.6) gives `ln det N̄ < 2 f h ln 2`. -/
private theorem Pre.log_det_bar_lt (h : s.Pre B) (hd : ndG ((2 / (P.e s.l : ℝ) ^ 2) • s.N) / s.ndl B < 2 ^ P.h) :
    log (orthMatrix (((P.e s.l : ℝ) ^ 2 / 2) • s.gram B) s.N).det < 2 * s.f * P.h * log 2 := by
  have : Nonempty (Fin s.f) := ⟨⟨0, h.f_pos.1⟩⟩
  have hG := h.posDef_gram
  have hN := h.posDef_N.smul (show 0 < 2 / (P.e s.l : ℝ) ^ 2 by positivity)
  have det_eq : (orthMatrix (((P.e s.l : ℝ) ^ 2 / 2) • s.gram B) s.N).det =
      (ndG ((2 / (P.e s.l : ℝ) ^ 2) • s.N) / s.ndl B) ^ (2 * Fintype.card (Fin s.f)) := by
    rw [div_pow, ndG_pow hN, ndl, ndG_pow hG, det_smul, det_eq_mul_det_orthMatrix h.posDef_scaled s.N, det_smul,
      ← inv_div 2, inv_pow]
    field_simp [hG.det_pos.ne']
  have ratio_pos : 0 < ndG ((2 / (P.e s.l : ℝ) ^ 2) • s.N) / s.ndl B := div_pos (ndG_pos hN) (ndG_pos hG)
  rw [det_eq, log_pow, Fintype.card_fin]
  calc _ < (2 * s.f : ℕ) * log (2 ^ P.h) := by
        gcongr
        exact mod_cast Nat.mul_pos two_pos h.f_pos.1
    _ = _ := by rw [log_pow]; push_cast; ring

/-- The noise addition in step 5 decreases the potential by at least `0.48 f/χ`. -/
theorem Valid.pot_move (h : s.Valid B)
    (hd : ndG ((2 / (P.e s.l : ℝ) ^ 2) • s.N) / s.ndl B < 2 ^ P.h) {x : Matrix (Fin P.n) (Fin s.f) ℝ}
    (h₁ : (P.s : ℝ) / 9 ≤ ‖x‖) (h₂ : ‖x‖ ≤ P.s / 8) (h₃ : s.f * ‖x‖ ^ 2 / (10 ^ 7 * P.h ^ 5) ≤ frob x ^ 2) :
    (s.noise ((P.κ : ℝ) • (xᵀ * x))).pot B ≤ s.pot B - 0.48 * s.f / P.χ := by
  have eight := P.eight_le_h
  have κ_nonneg : (0 : ℝ) ≤ P.κ := by positivity
  have χ_pos : 0 < P.χ := by rw [Par.χ]; positivity
  obtain ⟨root_ge, root_le⟩ := h.root_inv
  have hG := h.posDef_scaled
  set G := ((P.e s.l : ℝ) ^ 2 / 2) • s.gram B
  set y := √P.κ • (x * s.Sᵀ * (CFC.sqrt G)⁻¹ᵀ) with hy
  have bar_eq : orthMatrix G (s.N + s.S * ((P.κ : ℝ) • (xᵀ * x)) * s.Sᵀ) = orthMatrix G s.N + yᵀ * y := by
    simp [hy, orthMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_smul, κ_nonneg]
  have outer : y * (orthMatrix G s.N)⁻¹ * yᵀ = (P.κ : ℝ) • (x * (s.Sᵀ * s.N⁻¹ * s.S) * xᵀ) := by
    conv_rhs => rw [← sqrt_conj_orthMatrix hG s.N]
    simp [hy, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc, smul_smul, κ_nonneg]
  have small : y * (orthMatrix G s.N)⁻¹ * yᵀ ≤ (1 / 64 : ℝ) • 1 :=
    calc y * (orthMatrix G s.N)⁻¹ * yᵀ ≤ (P.κ : ℝ) • (x * (1 : Matrix _ _ ℝ) * xᵀ) :=
      outer ▸ smul_le_smul_of_nonneg_left (conj_mono root_le x) κ_nonneg
      _ ≤ (P.κ : ℝ) • ‖x‖ ^ 2 • 1 := smul_le_smul_of_nonneg_left (by simpa using mul_transpose_le x) κ_nonneg
      _ ≤ (1 / 64 : ℝ) • 1 := smul_smul (P.κ : ℝ) _ (1 : Matrix (Fin P.n) (Fin P.n) ℝ) ▸ smul_le_smul_of_nonneg_right
          (by linarith [Par.κ_mul_le (P := P) (t := 1 / 8) (norm_nonneg x) (by linarith)]) PosSemidef.one.nonneg
  have trace_ge : s.f / P.χ ≤ (y * (orthMatrix G s.N)⁻¹ * yᵀ).trace :=
    calc (s.f : ℝ) / P.χ ≤ 0.99 / 81 * (s.f / (10 ^ 7 * P.h ^ 5)) := by logs [Par.χ]
      _ = P.κ * (0.99 * (s.f * (P.s / 9) ^ 2 / (10 ^ 7 * P.h ^ 5))) := by logs [Par.κ]
      _ ≤ P.κ * (0.99 * frob x ^ 2) := by grw [h₁, h₃]
      _ = P.κ * ((0.99 : ℝ) • (1 : Matrix _ _ ℝ) * (xᵀ * x)).trace := by simp [frob_sq_eq_trace]
      _ ≤ P.κ * (s.Sᵀ * s.N⁻¹ * s.S * (xᵀ * x)).trace := by
          gcongr
          exact trace_mul_mono root_ge (posSemidef_transpose_mul x)
      _ = _ := by rw [outer, trace_smul, trace_mul_cycle x, trace_mul_comm, smul_eq_mul]
  have count : log (orthMatrix G s.N).det / log (2 ^ (4 * P.h * P.χ)) ≤ s.f / (2 * P.χ) :=
    calc _ ≤ 2 * s.f * P.h * log 2 / log (2 ^ (4 * P.h * P.χ)) :=
          div_le_div_of_nonneg_right (h.log_det_bar_lt hd).le (log_nonneg (one_le_pow₀ one_le_two))
      _ = _ := by rw [log_pow]; push_cast; field
  calc _ = phi (2 ^ (4 * P.h * P.χ)) (orthMatrix G s.N + yᵀ * y) := by
        rw [pot, (h.noise ((posSemidef_transpose_mul x).smul κ_nonneg)).2.1, ← bar_eq]
        rfl
    _ ≤ s.pot B - 0.49 * ((y * (orthMatrix G s.N)⁻¹ * yᵀ).trace -
          1 / 64 * (log (orthMatrix G s.N).det / log (2 ^ (4 * P.h * P.χ)))) :=
        phi_add_le (one_lt_pow₀ one_lt_two (by positivity)) h.one_le_bar y small
    _ ≤ s.pot B - 0.49 * (s.f / P.χ - 1 / 64 * (s.f / (2 * P.χ))) := by gcongr
    _ ≤ _ := by
        rw [mul_div_assoc, mul_comm 2, ← div_div]
        linarith [show (0 : ℝ) ≤ s.f / P.χ by positivity]

/-- On a restart, `f - n_small(P) < f/12`. -/
theorem Pre.small_le (h : s.Pre B) (hl : s.l < P.k) {B₀ A : Matrix (Fin P.n) (Fin P.n) ℝ}
    (e : B = B₀ * Aᵀ) (hno : P.γ < minNormalizedDet (rowLat B₀)) (hA : 1 ≤ Aᵀ * A) (hd : s.ndl B / P.γi s.l < 2 ^ P.h) :
    (s.f : ℝ) - nsmall P.h A < s.f / 12 := by
  have : Nonempty (Fin s.f) := ⟨⟨0, h.f_pos.1⟩⟩
  have hG := posDef_mul_transpose (isUnit_of_mul_isUnit_left (det_mul B₀ Aᵀ ▸ e ▸ h.unit))
  have indep := h.linearIndependent hl
  set U : Matrix (Fin s.f) (Fin P.n) ℝ := (Matrix.of s.u).map (↑) * B₀ with hU
  have gram_U : U * Uᵀ = (Matrix.of s.u).map (↑) * (B₀ * B₀ᵀ) * ((Matrix.of s.u).map (↑))ᵀ := by
    simp only [hU, transpose_mul, Matrix.mul_assoc]
  have gram_Λ : s.gram B = U * (Aᵀ * A) * Uᵀ := by
    simp only [gram_eq hl.ne, e, hU, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have posDef : (U * Uᵀ).PosDef :=
    gram_U.trans (rowsGram_eq _ _).symm ▸ posDef_rowsGram_of_indep hG (B := .of s.u) indep
  have γ_lt : P.γ < ndG (U * Uᵀ) :=
    calc (P.γ : ℝ) < dminG (B₀ * B₀ᵀ) := dmin_rowLat hG ▸ hno
      _ ≤ dminG (U * Uᵀ) := gram_U ▸ dminG_le_sub hG (.of s.u) indep
      _ ≤ ndG (U * Uᵀ) := dminG_le_ndG posDef
  rw [Par.γi, ite_eq_right hl.not_ge, div_lt_iff₀' (by positivity)] at hd
  have f_pos : (0 : ℝ) < s.f := mod_cast h.f_pos.1
  have nd_gt : P.γ * 2 ^ (12 * P.h * (s.f - nsmall P.h A) / s.f : ℝ) < s.ndl B := by
    refine lt_of_pow_lt_pow_left₀ (2 * s.f) (ndG_pos h.posDef_gram).le ?_
    calc _ ≤ (P.γ : ℝ) ^ (2 * s.f) * ((2 ^ (12 * P.h)) ^ 2) ^ (s.f - nsmall P.h A) := by logs
      _ < ndG (U * Uᵀ) ^ (2 * s.f) * ((2 ^ (12 * P.h)) ^ 2) ^ (s.f - nsmall P.h A) := by
          gcongr
          exact mul_ne_zero two_ne_zero (Nat.ne_zero_of_lt h.f_pos.1)
      _ ≤ s.ndl B ^ (2 * s.f) := by
          simpa [← ndG_pow posDef, ← gram_Λ, ← ndG_pow h.posDef_gram, ndl] using det_stretch posDef hA P.h
  have exponent : (12 * P.h * (s.f - nsmall P.h A) / s.f : ℝ) < P.h := by
    rw [← rpow_lt_rpow_left_iff one_lt_two, rpow_natCast]
    exact lt_of_mul_lt_mul_left (nd_gt.trans hd) P.γ.cast_nonneg
  rw [div_lt_iff₀ f_pos, mul_right_comm, mul_comm] at exponent
  linarith [lt_of_mul_lt_mul_left exponent P.h.cast_nonneg]

end State

end QL.P04
