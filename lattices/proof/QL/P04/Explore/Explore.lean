/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Explore.Estimate
public import QL.P04.CoarseDichotomy
import QL.P04.Prelim.Lattice
import QL.P04.State.State
import QL.Num.Logs.Basic
import QL.Analysis.Operator.DetTrace
import QL.Lattice.Reduce.Reduced
import QL.Lattice.Reduce.Gram.Profile
public import QL.Text.Alg.Course.Meets
public import QL.LinAlg.Positive.RankOne
import QL.P04.Printed.Scale

/-! # Paper 4, Section 5.2: choices, estimates, and the inequalities in the proof of Proposition 5.6 -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Euclid
open scoped MatrixOrder ENNReal NNReal Matrix.Norms.L2Operator

section
variable {𝕜 α : Type} [Enc α] {n : ℕ} {line : List ℕ} {p : α → Bool} {l : List α}

/-- A member of `l` that passes the test `p`; `none` only if no member passes. -/
@[expose] def Chosen (p : α → Bool) (l : List α) : Option α → Prop
  | none => ∀ y ∈ l, ¬p y
  | some y => y ∈ l ∧ p y

theorem such_meets {ch : AllowedAnswers (pickSig 𝕜 n)} {ok} (h : ok (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) :
    (such line p l).Meets ch ok 1 0 (Chosen p l) := by
  refine .step_bind (.ask h fun (i : ℕ) _ => .step ?_)
  cases chosen : (l.filter p)[i % (l.filter p).length]? with
  | some y => exact List.mem_filter.1 (List.mem_of_getElem? chosen)
  | none =>
    intro y mem passes
    have pos := List.length_pos_of_mem (List.mem_filter.2 ⟨mem, passes⟩)
    exact (Nat.mod_lt i pos).not_ge (List.getElem?_eq_none_iff.1 chosen)

theorem such_sure {ch : AllowedAnswers (pickSig 𝕜 n)} : (such line p l).Sure ch (Chosen p l) :=
  (such_meets (ok := ⊤) trivial).sure

/-- PAPER. P04 Algorithm 7.11, "such an `x'`", "such a `j`": every member that passes the test can be chosen. -/
theorem out_such {y} (mem : y ∈ l) (passes : p y) : (such (𝕜 := 𝕜) (n := n) line p l).Out ⊤ (some y) := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem (List.mem_filter.2 ⟨mem, passes⟩)
  exact Alg.out_step_bind.2 ⟨i, trivial, Alg.out_step.2 (by rw [Nat.mod_eq_of_lt lt, List.getElem?_eq_getElem lt])⟩

end

/-! ## Section 5.2: estimates, parameters, and Steps 2 to 4 of the proof of Proposition 5.6 -/

theorem length_upperPairs_le (f : ℕ) : (upperPairs f).length ≤ f ^ 2 :=
  (List.length_filter_le ..).trans_eq (by simp [List.length_product, sq])

/-! ### Estimates -/

section
variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] {P : Par} {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {F : Fam P.n ι} {r j : ℕ}
  {H : Matrix ι ι 𝕜} {out : Removed P.n} (hj : j ≤ P.k) (hF : F.From P.k j) (hU : F.Completes P.k out)
  (hH : (re H).PosDef) (ha : P.Adm F (re H)) (hi : P.Inv B F (re H) P.k) (e : Fin r ≃ ι)
include hj hF hU hH ha hi

theorem Par.estimable : P.Estimable ⟨r, F.comap e, out, H.submatrix e e⟩ := by
  refine ⟨⟨j, hj, hF.comap e.injective fun b => ⟨e.symm b, by simp⟩⟩, hU.comap e,
    hH.submatrix e.injective, fun i h => (ha i h).comap hH e, fun a h => ?_⟩
  have : Subsingleton (F.At P.k) := ⟨fun x y => Subtype.ext (hF.top _ _ x.2 y.2)⟩
  have := (le_iff.1 hi).diag_nonneg (i := ⟨e a, h⟩)
  have e' : F.lev (e a) = P.k := h
  rw [show re (H.submatrix e e) = (re H).submatrix e e from rfl, inv_submatrix_equiv]
  simpa [sch_apply_self, Fam.gram, e'] using this

theorem estimate_meets : (estimate e F out H).Meets ⊤ P.Estimable 1 0 ⊤ :=
  (Alg.Meets.call (Par.estimable hj hF hU hH ha hi e)).imp fun _ _ => trivial

theorem estimate_sure :
    (estimate e F out H).Sure (P.accurate O) fun a => |a - P.accept O F (re H)| ≤ 2 * P.eps := fun _ h =>
  Par.accept_reindex hF.toValid hH e ▸ h (Par.estimable hj hF hU hH ha hi e)

end

/-! ### The parameters -/

namespace Par

variable {P : Par} {θ : ℚ}

theorem Threshold.bounds (h : P.Threshold θ) : (0 : ℝ) < θ ∧ (θ : ℝ) ≤ 1 / 2 ∧ (P.eps : ℝ) ≤ θ ^ 2 / P.M ^ 14 := by
  obtain ⟨⟨a, ha, rfl⟩, h⟩ := h
  exact ⟨by positivity, by logs, mod_cast h⟩

/-- PAPER. P04: the bound `M⁹/θ` for the number of rounds in Algorithm 5.5 is an integer. -/
theorem Threshold.floor (h : P.Threshold θ) : (⌊P.M ^ 9 / θ⌋₊ : ℚ) = P.M ^ 9 / θ := by
  obtain ⟨⟨a, -, rfl⟩, -⟩ := h
  rw [show (P.M : ℚ) ^ 9 / (1 / 2 ^ a) = (P.M ^ 9 * 2 ^ a : ℕ) by simp, Nat.floor_natCast]

/-- The bound in Step 3 for the number of noise additions while `Λ_l` does not change. -/
@[expose] noncomputable def stay (P : Par) (θ : ℚ) : ℝ :=
  1 + (2 * P.n * log (51 * √(P.k * P.n) / P.α) + P.n ^ 2) / (0.4 * P.ω θ)

/-- The end of Step 3: `n` times this bound is less than `M³/ω = M⁹/θ`. -/
theorem Threshold.stay_lt (h : P.Threshold θ) : P.n * P.stay θ < P.M ^ 9 / θ := by
  obtain ⟨h0, h1, -⟩ := h.bounds
  have hl := @two_le_log P
  have hM : 2 ^ 30 * (P.k * P.n * logb 2 (4 / P.α)) ≤ P.M := le_M.1.trans_eq' (by simp only [C₁]; push_cast; ring)
  have hnM := n_le_M (P := P)
  have hM' := le_M' (P := P)
  have hkn := @one_le_kn P
  have hL : log (51 * √(P.k * P.n) / P.α) ≤ P.M := by
    have root_le : √((P.k : ℝ) * P.n) ≤ P.k * P.n := sqrt_le_self_iff.2 (.inr hkn)
    calc _ = log (51 / 4 * √(P.k * P.n)) + log (4 / P.α) := by
          rw [← log_mul (by positivity) (div_pos four_pos P.α_pos).ne']
          ring_nf
      _ ≤ 51 / 4 * (P.k * P.n) + logb 2 (4 / P.α) := by
          grw [log_le_self (by positivity), root_le,
            log_le_logb (x := 4 / P.α) ((one_le_div P.α_pos).2 (by linarith [P.α_lt]))]
      _ ≤ _ := by nlinarith
  have hL0 := log_nonneg (one_le_ratio (P := P))
  rw [stay]
  generalize log (51 * √(P.k * P.n) / P.α) = L at *
  calc _ < P.M ^ 3 / (P.ω θ : ℝ) := by logs [ω]
    _ = _ := by simp [ω, field]

theorem Threshold.ω_pos (h : P.Threshold θ) : (0 : ℝ) < P.ω θ ∧ (P.ω θ : ℝ) ≤ 1 / 10 := by
  logs [h.bounds.1, h.bounds.2.1, le_M' (P := P), ω]

theorem Threshold.τ_pos (h : P.Threshold θ) : (0 : ℝ) < P.τ θ ∧ (0 : ℝ) < P.δ θ := by
  obtain ⟨h0, -, -⟩ := h.bounds
  simp only [τ, δ]
  push_cast
  constructor <;> positivity

/-- The last inequality of Step 4. -/
theorem Threshold.change_lt (h : P.Threshold θ) {c : ℝ} (hc : c < P.M ^ 9 / θ) :
    2.35 * P.ω θ * P.τ θ * c + P.n * P.eps < θ / 4 := by
  obtain ⟨h0, h1, h2⟩ := h.bounds
  have hnM := n_le_M (P := P)
  have noise : 2.35 * P.ω θ * P.τ θ * (P.M ^ 9 / θ) = (2.35 * P.τ θ * P.M ^ 3 : ℝ) := by logs [ω]
  have total : (2.35 * P.τ θ * P.M ^ 3 + P.n * P.eps : ℝ) < θ / 4 := by logs [τ]
  have := h.ω_pos.1
  have := h.τ_pos.1
  linarith [mul_lt_mul_of_pos_left hc (show (0 : ℝ) < 2.35 * P.ω θ * P.τ θ by positivity)]

theorem Threshold.eps_lt (h : P.Threshold θ) : (P.eps : ℝ) < θ / 2 := by
  logs [h.bounds.1, h.bounds.2.1, h.bounds.2.2, le_M' (P := P)]

end Par

/-! ### Steps 2 to 4 of the proof of Proposition 5.6 -/

private theorem dminG_submatrix_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) (σ : κ ≃ ι) : dminG (G.submatrix σ σ) ≤ dminG G := by
  refine (dminG_le_sub (hG.submatrix σ.injective) ((1 : Matrix κ κ ℤ).submatrix σ.symm id) ?_).trans_eq ?_
  · exact (linearIndependent_rows_of_isUnit (A := (1 : Matrix κ κ ℤ)) isUnit_one).comp _ σ.symm.injective
  · congr 1
    ext a b
    simp [mul_apply, one_apply]

/-- The matrix determinant lemma. -/
private theorem det_add_rank_one {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (hN : IsUnit N.det)
    (S : Matrix ι ι ℝ) (c : ℝ) (z : ι → ℝ) :
    (N + S * (c • vecMulVec z z) * Sᵀ).det = N.det * (1 + c * quad (Sᵀ * N⁻¹ * S) z) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, det_add_smul_vecMulVec hN,
    quad_conj]

namespace State

variable {P : Par} {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}

/-- Step 2: the basis vectors `b_i`, `i > j`, with `β_i ≥ F` are left out. -/
theorem Pre.forget (hP : P.Ok) (h : s.Pre B) {κ : Type} [Fintype κ]
    [DecidableEq κ] {e : κ → Fin s.f ⊕ Fin s.r} (he : e.Injective) {j : ℕ} (hj : j < s.f)
    (hr : ∀ a, a ∉ Set.range e ↔ ∃ i : Fin s.f, j ≤ i ∧ a = .inl i) (hβ : ∀ i : Fin s.f, j ≤ i → P.F ≤ √(gsSq s.N i)) :
    |s.bee₀ O - P.accept O (s.fam.comap e) (s.H.submatrix e e)| ≤ P.eps := by
  let g (i : Fin (s.f - j)) : Fin s.f := ⟨j + i, by omega⟩
  have hg : g.Injective := fun a b h => Fin.ext (by simpa [g] using h)
  let σ : Fin (s.f - j) ≃ Out e := .ofBijective (fun i => ⟨.inl (g i), (hr _).2 ⟨_, by simp [g], rfl⟩⟩)
    ⟨fun a b h => hg (by simpa using h), fun ⟨a, ha⟩ => by
      obtain ⟨i, hi, rfl⟩ := (hr a).1 ha
      exact ⟨⟨i - j, by omega⟩, by simp [g, hi]⟩⟩
  have : Nonempty (Out e) := ⟨σ ⟨0, by omega⟩⟩
  have hG := posDef_sch (e := (Subtype.val : Out e → _)) Subtype.val_injective h.posDef
  refine Par.forget_scale hP h.fam h.posDef he (fun a => ?_) ?_
  · obtain ⟨i, -, e⟩ := (hr a).1 a.2
    rw [e]
    rfl
  refine le_trans ((dminG_gs (by omega) (hG.submatrix σ.injective)).1 _ fun i => (hβ (g i) (by simp [g])).trans_eq ?_)
    (dminG_submatrix_le hG σ)
  have hi : (Sum.inl ∘ g : _ → Fin s.f ⊕ Fin s.r).Injective := Sum.inl_injective.comp hg
  have e' : (sch (Subtype.val : Out e → _) s.H).submatrix σ σ = sch (Sum.inl ∘ g) s.H :=
    (sch_comp_equiv ..).symm
  rw [e', gsSq_eq_distSq h.posDef_N, gsSq_eq_distSq (posDef_sch hi h.posDef), N, distSq_sch Sum.inl_injective h.posDef,
    distSq_sch hi h.posDef]
  congr 2
  ext (a | a)
  · simp only [Set.mem_union, Set.mem_image, Set.mem_Iio, Sum.inl.injEq, exists_eq_right, Set.mem_compl_iff,
      Set.mem_range, exists_eq, not_true, or_false, Function.comp]
    simp only [Fin.lt_def, Fin.ext_iff, g]
    by_cases ha : j ≤ a
    · refine ⟨fun h => .inl ⟨⟨a - j, by omega⟩, by simp; omega, by simp [ha]⟩, ?_⟩
      rintro (⟨b, hb, e⟩ | h)
      exacts [by omega, (h ⟨⟨a - j, by omega⟩, by simp [ha]⟩).elim]
    · exact ⟨fun _ => .inr fun ⟨b, hb⟩ => by omega, fun _ => by omega⟩
  · simp

theorem Pre.forget_restrict (hP : P.Ok) (h : s.Pre B) {j : ℕ}
    (hj : j < s.f) (hβ : ∀ i : Fin s.f, j ≤ i → P.F ≤ √(gsSq s.N i)) :
    |(s.restrict hj.le).bee₀ O - s.bee₀ O| ≤ P.eps := by
  rw [abs_sub_comm]
  refine (h.forget (O := O) hP (e := Sum.map (Fin.castLE hj.le) id)
    ((Fin.castLE_injective _).sumMap Function.injective_id) hj ?_ hβ).trans_eq' ?_
  · rintro (a | a)
    · simp only [Set.mem_range, Sum.exists, Sum.map_inl, Sum.inl.injEq, Sum.map_inr, reduceCtorEq, exists_false,
        or_false, Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun h => ⟨a, not_lt.1 fun h' => h ⟨⟨a, h'⟩, rfl⟩, rfl⟩, fun ⟨i, hi, e⟩ ⟨b, hb⟩ => by omega⟩
    · simp
  · simp only [bee₀]
    rw [fam_restrict]
    rfl

theorem Pre.forget_all (hP : P.Ok) (h : s.Pre B) (hβ : ∀ i : Fin s.f, P.F ≤ √(gsSq s.N i)) : s.adv O ≤ P.eps := by
  refine h.forget (O := O) hP (e := Sum.inr) Sum.inr_injective (j := 0) h.f_pos.1 ?_ fun i _ => hβ i
  rintro (a | a) <;> simp

/-- Step 3, the lower bound for `φ = ∑ ln β_i²`, the logarithm of the determinant of the Gram matrix `𝖭`. -/
theorem Pre.le_phi (h : s.Pre B) (hno : P.γ < minNormalizedDet (rowLat B)) :
    2 * s.f * log (P.e s.l * P.γi s.l / √2) ≤ log s.N.det := by
  have : Nonempty (Fin s.f) := ⟨⟨0, h.f_pos.1⟩⟩
  have sparse : P.γi s.l ≤ s.ndl B :=
    h.γi_le_ndl fun ⟨lt, le⟩ => (hno.trans_le ((h.dmin_le_ndl lt).1.trans (h.dmin_le_ndl lt).2)).not_ge le
  have schur := ndG_mono (h.posDef_gram.smul (by positivity)).posSemidef h.inv_N
  rw [show (P.e s.l : ℝ) ^ 2 / 2 = (P.e s.l / √2) ^ 2 by simp [div_pow], ndG_smul h.posDef_gram (by positivity)]
    at schur
  rw [← ndG_pow h.posDef_N, log_pow, Fintype.card_fin, mul_div_right_comm]
  push_cast
  gcongr
  exact le_trans (by gcongr; exact sparse) schur

/-- Step 3: at a noise addition in step 4, `φ` exceeds its lower bound by at most `2n ln(51 √(kn)/α) + n²`. -/
theorem Pre.phi_le (hP : P.Ok) (h : s.Pre B) (hβ : ∀ i, gsSq s.N i ≤ 2 ^ (s.f - 1 - i) * P.F ^ 2) :
    log s.N.det - 2 * s.f * log (P.e s.l * P.γi s.l / √2) ≤ 2 * P.n * log (51 * √(P.k * P.n) / P.α) + P.n ^ 2 := by
  have hf : (s.f : ℝ) ≤ P.n := mod_cast h.f_pos.2
  have hp := gsSq_pos h.posDef_N
  have upper : log s.N.det ≤ 2 * s.f * log P.F + 1 / 2 * s.f ^ 2 * log 2 := by
    rw [det_eq_prod_gsSq fun i => (hp i).ne']
    refine (log_le_log (Finset.prod_pos fun i _ => hp i) (prod_le_of_le_two_pow (fun i => (hp i).le) hβ)).trans ?_
    rw [log_pow, log_mul (by positivity) (by positivity), log_rpow two_pos, log_pow, Nat.cast_ofNat]
    linarith [mul_nonneg s.f.cast_nonneg (log_nonneg one_le_two)]
  have ratio : log P.F - log (P.e s.l * P.γi s.l / √2) ≤ log (51 * √(P.k * P.n) / P.α) := by
    have α_pos := P.α_pos
    have root_le : √2 ≤ 51 / 36 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [← log_div Par.F_pos.ne' (by positivity)]
    refine log_le_log (by positivity) ?_
    calc _ = √2 * (P.F / (P.e s.l * P.γi s.l)) := by field
      _ ≤ 51 / 36 * (36 * √(P.k * P.n) / P.α) :=
        mul_le_mul root_le (hP.F_div_le_ratio h.le_k) (by positivity) (by norm_num)
      _ = _ := by ring
  have nonneg := log_nonneg (Par.one_le_ratio (P := P))
  have log_two_le : log 2 ≤ 2 := log_le_self zero_le_two
  calc _ ≤ 2 * s.f * (log P.F - log (P.e s.l * P.γi s.l / √2)) + 1 / 2 * s.f ^ 2 * log 2 := by linarith
    _ ≤ 2 * s.f * log (51 * √(P.k * P.n) / P.α) + 1 / 2 * s.f ^ 2 * 2 := by gcongr
    _ ≤ 2 * P.n * log (51 * √(P.k * P.n) / P.α) + 1 / 2 * P.n ^ 2 * 2 := by gcongr
    _ = _ := by ring

/-- No noise addition decreases `φ`. -/
theorem Valid.phi_noise (h : s.Valid B) {Δ : Matrix (Fin s.f) (Fin s.f) ℝ} (hΔ : Δ.PosSemidef) :
    log s.N.det ≤ log (s.noise Δ).N.det := by
  obtain ⟨-, e, -⟩ := h.noise hΔ
  exact h.posDef_N.log_det_mono ((le_add_of_nonneg_right (hΔ.conj _).nonneg).trans_eq e.symm)

/-- A noise addition in step 4 increases `φ` by at least `0.4 ω`. -/
theorem Valid.phi_flat (h : s.Valid B) {ω c : ℝ} (hω : 0 < ω) (hω' : ω ≤ 1 / 10) {z : Fin s.f → ℝ} (hc : 0 < c)
    (hz : ω / 2 < c * (z ⬝ᵥ z)) : log s.N.det + 0.4 * ω ≤ log (s.noise (c • vecMulVec z z)).N.det := by
  have hN := h.posDef_N
  have hΔ : (c • vecMulVec z z).PosSemidef := posSemidef_smul_vecMulVec hc.le z
  have e : (s.noise (c • vecMulVec z z)).N.det = s.N.det * (1 + c * quad (s.Sᵀ * s.N⁻¹ * s.S) z) := by
    rw [(h.noise hΔ).2.1]
    exact det_add_rank_one hN.isUnit_det ..
  have root : 0.99 * (z ⬝ᵥ z) ≤ quad (s.Sᵀ * s.N⁻¹ * s.S) z := by
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul, quad_one] using quad_mono h.root_inv.1 z
  have gain : 0.49 * ω ≤ c * quad (s.Sᵀ * s.N⁻¹ * s.S) z :=
    calc 0.49 * ω ≤ c * (0.99 * (z ⬝ᵥ z)) := by linarith
      _ ≤ _ := by gcongr
  have inverse : (1 + 0.49 * ω)⁻¹ ≤ 1 - 0.4 * ω := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  rw [e, log_mul hN.det_pos.ne' (by linarith), add_le_add_iff_left]
  calc 0.4 * ω ≤ log (1 + 0.49 * ω) := by linarith [one_sub_inv_le_log_of_pos (show 0 < 1 + 0.49 * ω by positivity)]
    _ ≤ log (1 + c * quad (s.Sᵀ * s.N⁻¹ * s.S) z) := by gcongr

/-- Step 4: the Gram-Schmidt norms of a reduced basis on a NO instance. -/
theorem Pre.low_lt (h : s.Pre B) (hno : P.γ < minNormalizedDet (rowLat B)) (hl : s.l < P.k) (hr : IsReduced s.N) (i) :
    P.low s.l < √(gsSq s.N i) := by
  have hG : (s.gram B).PosDef := h.posDef_gram
  have hf : (s.f : ℝ) ≤ P.n := mod_cast h.f_pos.2
  have schur := dminG_mono (hG.smul (by positivity)) h.inv_N
  rw [show (P.e s.l : ℝ) ^ 2 / 2 = (P.e s.l / √2) ^ 2 by simp [div_pow], dminG_smul hG (by positivity)] at schur
  have pos : 0 < minNormalizedDet (rowLat B) := hno.trans_le' (by positivity)
  have scaled : P.e s.l / √2 * minNormalizedDet (rowLat B) ≤ dminG s.N :=
    le_trans (by gcongr; exact (h.dmin_le_ndl hl).1) schur
  calc P.low s.l = 2 ^ (-(P.n : ℝ) / 4 - 1) * P.e s.l * P.γ := rfl
    _ ≤ 2 ^ (-(P.n : ℝ) / 4) * (P.e s.l / √2 * P.γ) := by logs
    _ < 2 ^ (-(P.n : ℝ) / 4) * (P.e s.l / √2 * minNormalizedDet (rowLat B)) := by gcongr
    _ ≤ 2 ^ (-((s.f : ℝ) - 1) / 4) * dminG s.N := mul_le_mul (by logs) scaled (by positivity) (by positivity)
    _ ≤ _ := (dminG_gs h.f_pos.1 h.posDef_N).2 hr i

end State

/-! ## Step 1 of the proof of Proposition 5.6: the estimate of Θ -/

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] {P : Par} {θ : ℚ} {O : Oracle P.Query}
  {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State 𝕜 P.n}

theorem isSymm_thetaHat {f : ℕ} (ψ : Fin f × Fin f → ℚ) : (thetaHat ψ).IsSymm := .ext fun i j => by
  by_cases h : i = j
  · rw [h]
  · simp only [thetaHat, of_apply, h, Ne.symm h, ite_false, min_comm, max_comm]; ring

theorem re_smul_vecMulVec {ι : Type} (c : ℚ) (z : ι → 𝕜) :
    re ((c : 𝕜) • vecMulVec z z) = (c : ℝ) • vecMulVec (algebraMap 𝕜 ℝ ∘ z) (algebraMap 𝕜 ℝ ∘ z) := by
  ext i j; simp [re, vecMulVec_apply]

theorem algebraMap_unitSum {ι : Type} [DecidableEq ι] (p : ι × ι) : algebraMap 𝕜 ℝ ∘ unitSum p = unitSum p := by
  ext i
  unfold unitSum
  split <;> simp [Pi.single_apply, apply_ite (algebraMap 𝕜 ℝ)]

/-- Lemma 4.9 for `Δ = c z zᵀ`. -/
theorem State.IsTheta.rank_one {s : State ℝ P.n} {Θ} (h : s.IsTheta O Θ) {c : ℝ} (hc : 0 ≤ c) (z : Fin s.f → ℝ) :
    |s.bee O (c • vecMulVec z z) - s.bee₀ O - c * quad Θ z| ≤ P.R ^ 2 * (c * (z ⬝ᵥ z)) ^ 2 := by
  simpa only [Matrix.mul_smul, trace_mul_vecMulVec, trace_smul, trace_vecMulVec, smul_eq_mul] using
    h.2 _ (posSemidef_smul_vecMulVec hc z)

/-- PAPER. P04 Section 5, "the operator `Θ` of Lemma 4.9": it is unique. -/
theorem State.IsTheta.unique {s : State ℝ P.n} {Θ Θ'} (h : s.IsTheta O Θ) (h' : s.IsTheta O Θ') : Θ = Θ' := by
  have le {Θ Θ'} (h : s.IsTheta O Θ) (h' : s.IsTheta O Θ') : Θ ≤ Θ' := le_of_quad h.1 h'.1 fun z => by
    let error : ℝ := 2 * (P.R ^ 2 * (z ⬝ᵥ z) ^ 2) + 1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < ε / error := by positivity
    have near := abs_le.1 (h.rank_one hc.le z)
    have near' := abs_le.1 (h'.rank_one hc.le z)
    have small : ε / error * error = ε := div_mul_cancel₀ _ (by positivity)
    refine le_of_mul_le_mul_left ?_ hc
    generalize ε / error = c at hc near near' small
    rw [← small]
    nlinarith [near.1, near'.2, sq_nonneg c]
  exact (le h h').antisymm (le h' h)

theorem unitSum_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι × ι) : (unitSum p : ι → ℝ) ⬝ᵥ unitSum p ≤ 2 := by
  unfold unitSum
  split_ifs with h
  · simp
  · simp [h, Ne.symm h]
    norm_num

private theorem quad_unitSum {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℝ} (hE : E.IsSymm) (i j : ι) :
    quad E (unitSum (i, j)) = if i = j then E i i else E i i + 2 * E i j + E j j := by
  unfold unitSum
  split
  · simp [quad_apply]
  · rw [quad_add hE]
    simp [quad_apply, bilin_apply]

/-- The entries of a symmetric form from its values at `u_l` and `u_l + u_l'`. -/
theorem abs_entry_le_of_units {m : ℕ} {E : Matrix (Fin m) (Fin m) ℝ} (hE : E.IsSymm) {b : ℝ}
    (h : ∀ p : Fin m × Fin m, p.1 ≤ p.2 → |quad E (unitSum p)| ≤ b) (i j) : |E i j| ≤ 3 / 2 * b := by
  have diag (i) : |E i i| ≤ b := by simpa [quad_unitSum hE] using h (i, i) le_rfl
  have upper (i j) (hij : i < j) : |E i j| ≤ 3 / 2 * b := by
    have := h (i, j) hij.le
    rw [quad_unitSum hE, ite_eq_right hij.ne, abs_le] at this
    have := abs_le.1 (diag i)
    have := abs_le.1 (diag j)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain h | rfl | h := lt_trichotomy i j
  exacts [upper i j h, by linarith [diag i, abs_nonneg (E i i)], hE.apply i j ▸ upper j i h]

theorem norm_le_of_entries {m : ℕ} {E : Matrix (Fin m) (Fin m) ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |E i j| ≤ b) :
    ‖E‖ ≤ m * b := by simpa using (l2_opNorm_le_frob E).trans (frob_le_card_mul hb h)

/-- `Θ̂` has the value `ψ_u` at `u`. -/
private theorem quad_thetaHat {f : ℕ} (ψ : Fin f × Fin f → ℚ) {i j : Fin f} (h : i ≤ j) :
    quad (re (thetaHat ψ)) (unitSum (i, j)) = ψ (i, j) := by
  rw [re, quad_unitSum ((isSymm_thetaHat ψ).map _)]
  obtain rfl | ne := eq_or_ne i j
  · simp [thetaHat]
  · simp [thetaHat, ne, h]
    ring

private theorem posSemidef_query (hθ : P.Threshold θ) {f : ℕ} (p : Fin f × Fin f) :
    (re (((P.δ θ : ℚ) : 𝕜) • vecMulVec (unitSum (R := 𝕜) p) (unitSum p))).PosSemidef :=
  re_smul_vecMulVec (P.δ θ) (unitSum (R := 𝕜) p) ▸ posSemidef_smul_vecMulVec hθ.τ_pos.2.le _

omit [Algebra 𝕜 ℝ] in
theorem measure_symm {ans} : (measure θ s).Sure ans IsSymm := by
  rintro _ ⟨b₀, -, b, -, _, -, rfl⟩
  exact isSymm_thetaHat _

section
variable (h : s.real.Valid B) (ha : P.Adm s.fam (re s.H)) {Δ : Matrix (Fin s.f) (Fin s.f) 𝕜} (hΔ : (re Δ).PosSemidef)
include h ha hΔ

private theorem raised_spec :
    (re (s.raised Δ)).PosDef ∧ P.Adm s.fam (re (s.raised Δ)) ∧ P.Inv B s.fam (re (s.raised Δ)) P.k := by
  obtain ⟨pre, -, -, adm⟩ := h.noise hΔ
  rw [← s.real_raised Δ]
  exact ⟨pre.posDef, fun i hi => adm i (ha i hi), pre.inv _ h.le_k le_rfl⟩

theorem State.estB_meets : (s.estB Δ).Meets ⊤ P.Estimable 1 0 ⊤ :=
  have ⟨posDef, adm, inv⟩ := raised_spec h ha hΔ
  estimate_meets h.le_k h.fam h.full posDef adm inv _

theorem State.estB_sure : (s.estB Δ).Sure (P.accurate O) fun a => |a - s.real.bee O (re Δ)| ≤ 2 * P.eps := by
  have ⟨posDef, adm, inv⟩ := raised_spec h ha hΔ
  rw [State.bee, s.real_raised Δ]
  exact estimate_sure h.le_k h.fam h.full posDef adm inv _

end

theorem measure_meets (hθ : P.Threshold θ) (h : s.real.Valid B) (ha : P.Adm s.fam (re s.H)) :
    (measure θ s).Meets ⊤ P.Estimable (P.n ^ 2 + 1) (P.n ^ 2 + 1) IsSymm := by
  have hf : s.f * s.f ≤ P.n ^ 2 := sq P.n ▸ Nat.mul_self_le_mul_self h.f_pos.2
  refine ((State.estB_meets h ha (by rw [re_zero]; exact .zero)).bind fun _ _ =>
    (Alg.Meets.tab (P := ⊤) (c := 1) (e := 0)
    fun p => ?_).bind (c' := 0) (e' := 0) fun _ _ => .step (isSymm_thetaHat _)).le (by simp; omega) (by simpa using hf)
  split
  exacts [State.estB_meets h ha (posSemidef_query hθ p), .pure trivial]

private theorem count_error_le (hθ : P.Threshold θ) : P.n * (12 * (θ / P.M ^ 6) : ℝ) ≤ P.τ θ / 4 := by
  logs [hθ.bounds.1, Par.n_le_M (P := P), Par.le_M' (P := P), Par.τ]

/-- Step 1: a difference quotient `ψ̂(z) = (b - b₀)/δ` of `2ε`-accurate estimates, for `‖z‖² ≤ 2`. -/
private theorem quotient_near (hθ : P.Threshold θ) {s : State ℝ P.n} {Θ} (hΘ : s.IsTheta O Θ)
    {z : Fin s.f → ℝ} (hz : z ⬝ᵥ z ≤ 2) {b b₀ : ℝ} (hb : |b - s.bee O ((P.δ θ : ℝ) • vecMulVec z z)| ≤ 2 * P.eps)
    (hb₀ : |b₀ - s.bee₀ O| ≤ 2 * P.eps) : |(b - b₀) / P.δ θ - quad Θ z| ≤ 8 * (θ / P.M ^ 6) := by
  obtain ⟨θ_pos, -, hε⟩ := hθ.bounds
  have hδ := hθ.τ_pos.2
  have hR : (P.R : ℝ) ≤ P.M := mod_cast P.R_le_M
  have nonneg := dotProduct_self_nonneg z
  have expansion := hΘ.rank_one hδ.le z
  have error : |b - b₀ - P.δ θ * quad Θ z| ≤ P.R ^ 2 * (P.δ θ * (z ⬝ᵥ z)) ^ 2 + 4 * P.eps := by
    rw [abs_le] at hb hb₀ expansion ⊢
    constructor <;> linarith
  calc _ = |b - b₀ - P.δ θ * quad Θ z| / P.δ θ := by rw [div_sub' hδ.ne', abs_div, abs_of_pos hδ]
    _ ≤ (P.R ^ 2 * (P.δ θ * (z ⬝ᵥ z)) ^ 2 + 4 * P.eps) / P.δ θ := by gcongr
    _ = P.R ^ 2 * P.δ θ * (z ⬝ᵥ z) ^ 2 + 4 * P.eps / P.δ θ := by field
    _ ≤ P.M ^ 2 * P.δ θ * 2 ^ 2 + 4 * (θ ^ 2 / P.M ^ 14) / P.δ θ := by gcongr
    _ = _ := by logs [Par.δ]

/-- Step 1: `‖Θ̂ - Θ‖ ≤ τ/4`. -/
theorem measure_sure (hθ : P.Threshold θ) (h : s.real.Valid B) (ha : P.Adm s.fam (re s.H))
    {Θ : Matrix (Fin s.f) (Fin s.f) ℝ} (hΘ : s.real.IsTheta O Θ) :
    (measure θ s).Sure (P.accurate O) fun Θ' => ‖re Θ' - Θ‖ ≤ P.τ θ / 4 := by
  rintro _ ⟨b₀, h₀, b, hb, _, -, rfl⟩
  have θ_pos := hθ.bounds.1
  have base : |b₀ - s.real.bee₀ O| ≤ 2 * P.eps := by
    simpa only [re_zero, State.bee_zero (s := s.real)] using State.estB_sure h ha (by rw [re_zero]; exact .zero) _ h₀
  have quotients (p : Fin s.f × Fin s.f) (hp : p.1 ≤ p.2) :
      |quad (re (thetaHat fun p => (b p - b₀) / P.δ θ) - Θ) (unitSum p)| ≤ 8 * (θ / P.M ^ 6) := by
    have raised := State.estB_sure h ha (posSemidef_query hθ p) _ (by simpa only [hp, ite_true] using Alg.out_tab hb p)
    rw [re_smul_vecMulVec, algebraMap_unitSum] at raised
    rw [map_sub quad, Pi.sub_apply, quad_thetaHat _ hp]
    exact_mod_cast quotient_near hθ hΘ (unitSum_sq_le p) raised base
  have entries (i j) : |(re (thetaHat fun p => (b p - b₀) / P.δ θ) - Θ) i j| ≤ 12 * (θ / P.M ^ 6) :=
    (abs_entry_le_of_units (((isSymm_thetaHat _).map _).sub hΘ.1) quotients i j).trans_eq (by ring)
  have rank : (s.f : ℝ) ≤ P.n := mod_cast h.f_pos.2
  calc _ ≤ s.f * (12 * (θ / P.M ^ 6) : ℝ) := norm_le_of_entries (by positivity) entries
    _ ≤ P.n * (12 * (θ / P.M ^ 6) : ℝ) := by gcongr
    _ ≤ _ := count_error_le hθ

end QL.P04
