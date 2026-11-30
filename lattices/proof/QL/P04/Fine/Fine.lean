/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.State.Flat
import QL.P04.Fine.Nodes
public import QL.P04.Explore.Proof
public import QL.P04.Fine.Exact
import QL.Text.Alg.Course.Walk
import QL.Run.Texts.Repeat
import QL.Run.Texts.Ask
import QL.P04.Prelim.Lattice
import QL.Num.Logs.Basic
import QL.Analysis.Operator.DetTrace

/-! # Paper 4, Section 6.2: the first reduction (Theorem 6.3) -/

public section

namespace QL.P04

open Matrix Real Euclid
open scoped MatrixOrder NNReal Matrix.Norms.L2Operator

variable {P : Par}

/-! ## The numbers of (6.1) -/

namespace Par

private theorem Ok.one_le_J (hP : P.Ok) : 1 ≤ P.J := (show 1 ≤ 32 by omega).trans (le_lgM.trans hP.lgM_le)

/-- PAPER. P04 Section 6.2: `J ≤ n`. -/
theorem Ok.J_le (hP : P.Ok) : P.J ≤ P.n := (Nat.le_mul_of_pos_left _ (by positivity)).trans hP.lg_le

/-- `4 e² J e^(-2J) c ≤ ε` for `c ≤ 4`. -/
private theorem Ok.nodes_error_le (hP : P.Ok) {c : ℝ} (pos : 0 < c) (hc : c ≤ 4) :
    4 * exp 2 * P.J * exp (-2 * P.J) * c ≤ P.eps := by
  have decay : exp (-2 * P.J) ≤ P.eps ^ 2 := by
    rw [eps_real]
    logs [J]
  have nodes : (P.J : ℝ) ≤ P.n := mod_cast hP.J_le
  calc _ ≤ 4 * exp 2 * P.n * P.eps ^ 2 * 4 := by gcongr
    _ ≤ _ := by logs [hP.eps_real_le, n_le_M (P := P)]

private theorem pow_four_le : 128 * (P.n : ℝ) ^ 4 ≤ P.M ^ 5 := by logs [n_le_M (P := P), le_M' (P := P)]

private theorem Fine.eps_mul_le (hF : P.Fine) (l : ℕ) : P.eps * (P.M : ℝ) ^ 11 ≤ 2 * P.θf l := by
  rw [hF.eps_eq]
  logs [θf]

private theorem Fine.four_eps_le (hF : P.Fine) (l : ℕ) : 4 * (P.eps : ℝ) ≤ P.θf l := by
  logs [hF.eps_mul_le l, le_M' (P := P)]

/-- The standing hypothesis `ε ≤ 1/M` holds for `ε = M^(-22k)`. -/
theorem Fine.ok (hF : P.Fine) (hq : (2 : ℝ) ^ (P.n / 2 : ℝ) ≤ P.α * P.q) (hR : P.LargeRank) : P.Ok := by
  refine ⟨hq, hF.eps_eq ▸ one_div_le_one_div_of_le (by positivity) ?_, hR⟩
  exact le_self_pow₀ (by num) (by positivity)

end Par

/-! ## The set `𝒫` -/

section
variable {n f J : ℕ}

/-- The matrices `u_l` and `u_l + u_l'`. -/
private abbrev unitMat (R : Type) [Semiring R] (p : Fin (n * f) × Fin (n * f)) : Matrix (Fin n) (Fin f) R :=
  Matrix.ofPairs fun a => unitSum p (finProdFinEquiv a)

private theorem frob_unitMat_sq_le (p : Fin (n * f) × Fin (n * f)) : frob (unitMat ℝ p) ^ 2 ≤ 2 :=
  (frob_sq_eq _).trans_le ((comp_equiv_dotProduct_comp_equiv _ _ finProdFinEquiv).trans_le (unitSum_sq_le p))

private theorem mem_points {x} : x ∈ points ℝ n f J ↔ x = 0 ∨ ∃ p : Fin (n * f) × Fin (n * f), p.1 ≤ p.2 ∧
    ∃ i < J, x = √(node J (i + 1)) • unitMat ℝ p ∨ x = -√(node J (i + 1)) • unitMat ℝ p := by
  simp [points, upperPairs, sqrt_node, neg_div, -neg_add_rev]

private theorem length_points (K : Type) [Field K] : (points K n f J).length ≤ 2 * J * (n * f) ^ 2 + 1 := by
  simp only [points, List.length_cons, List.length_flatMap, List.length_map, List.length_nil, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul]
  grw [length_upperPairs_le]
  linarith

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ]

private theorem map_re_points : (points 𝕜 n f J).map re = points ℝ n f J := by
  have unit (p : Fin (n * f) × Fin (n * f)) : re (unitMat 𝕜 p) = unitMat ℝ p :=
    ext fun i j => congrFun (algebraMap_unitSum p) _
  simp only [points, List.map_cons, re_zero, List.map_flatMap, List.map_map, Function.comp_def, re_smul_left, unit,
    map_ratCast]

/-- PAPER. P04 Section 6.2: all elements of `𝒫` have operator norms at most 1. -/
theorem norm_points_le {x} (hx : x ∈ points 𝕜 n f J) : ‖re x‖ ≤ 1 := by
  have scaled {c : ℝ} {i} (hi : i < J) (hc : c ^ 2 = node J (i + 1)) (p : Fin (n * f) × Fin (n * f)) :
      frob (c • unitMat ℝ p) ^ 2 ≤ 1 := by
    grw [frob_smul, mul_pow, sq_abs, hc, (node_mem (by omega) hi).2, frob_unitMat_sq_le]
    norm_num
  have frob_le : frob (re x) ^ 2 ≤ 1 := by
    obtain zero | ⟨p, -, i, hi, e | e⟩ := mem_points.1 (map_re_points (𝕜 := 𝕜) ▸ List.mem_map_of_mem hx)
    · simp [zero]
    · exact e ▸ scaled hi (sq_sqrt (by unfold node; positivity)) p
    · exact e ▸ scaled hi ((neg_sq _).trans (sq_sqrt (by unfold node; positivity))) p
  exact (l2_opNorm_le_frob _).trans ((sq_le_one_iff₀ (norm_nonneg _)).1 frob_le)

theorem κ_points {x} (hx : x ∈ points 𝕜 P.n f J) : P.κ * ‖re x‖ ^ 2 ≤ 1 := by
  simpa using Par.κ_mul_le (t := 1) (norm_nonneg _) (by linarith [norm_points_le hx, Par.three_le_s (P := P)])

end

/-! ## Proof of Theorem 6.3 (a): the second derivatives at zero -/

section
variable {n f : ℕ} {a a' : Matrix (Fin n) (Fin f) ℝ → ℝ} {v : Matrix (Fin n) (Fin f) ℝ} {b : ℝ}

/-- Lemma 6.1 bounds `ψ'(0)` by the values at the nodes. -/
private theorem Extends.abs_le (hP : P.Ok) {c ψ g D} (h : Extends c ψ g D) (pos : 0 < c) (hc : c ≤ 4) (hb : 0 ≤ b)
    (values : ∀ i < P.J, |g (node P.J (i + 1)) - g 0| ≤ b) : |D| ≤ 14 * P.J ^ 2 * b + P.eps := by
  have differences (i) (hi : i ∈ Finset.Icc 1 P.J) : ‖ψ (node P.J i) - ψ 0‖ ≤ b := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hi).1
    obtain ⟨nonneg, le⟩ := node_mem hP.one_le_J (Finset.mem_Icc.1 hi).2
    rw [h.eq _ nonneg (by linarith), show ψ 0 = g 0 from h.eq 0 le_rfl one_half_pos]
    exact_mod_cast values i (Finset.mem_Icc.1 hi).2
  calc |D| = ‖deriv ψ 0‖ := by simp [h.deriv_eq]
    _ ≤ _ := h.toOnDisk.norm_deriv_le hP.one_le_J pos hb differences
    _ ≤ _ := add_le_add_right (hP.nodes_error_le pos hc) _

/-- PAPER. P04 (6.3), for a function `a` as in Lemma 4.8 that is constant up to `ε` on the line through `v`. -/
theorem hess_flat (hP : P.Ok) (ha : Analytic a) (hv : frob v = 1) (flat : ∀ c : ℝ, |a (c • v) - a 0| ≤ P.eps) :
    |1 / 2 * dirD 2 a 0 v| ≤ 14 * P.J ^ 2 * P.eps + P.eps ∧ (14 * P.J ^ 2 * P.eps + P.eps : ℝ) ≤ P.M ^ 3 * P.eps := by
  refine ⟨?_, by logs [hP.J_le, Par.n_le_M (P := P), Par.le_M' (P := P)]⟩
  obtain ⟨ψ, hψ⟩ := exists_extends_evenPart ha (u := v) (by simp [hv])
  refine hψ.abs_le hP two_pos (by norm_num) (by positivity) fun i _ => ?_
  simp only [evenPart, sqrt_zero, neg_zero, zero_smul]
  num [flat √(node P.J (i + 1)), flat (-√(node P.J (i + 1)))]

/-- The form `ℰ` is small if `a` and `a'` are close at all points of `𝒫`. -/
private theorem hess_close (hP : P.Ok) (hf : f ≤ n) (hn : n ≤ P.n) (ha : Analytic a) (ha' : Analytic a')
    (hv : frob v = 1) {θ : ℝ} (hθ : P.eps ≤ θ) (close : ∀ x ∈ points ℝ n f P.J, |a x - a' x| ≤ 3 * θ) :
    |1 / 2 * dirD 2 a 0 v - 1 / 2 * dirD 2 a' 0 v| ≤ P.M ^ 5 * θ := by
  have θ_pos : 0 < θ := hθ.trans_lt' (by positivity)
  have at_units (p : Fin (n * f) × Fin (n * f)) (hp : p.1 ≤ p.2) :
      |1 / 2 * dirD 2 a 0 (unitMat ℝ p) - 1 / 2 * dirD 2 a' 0 (unitMat ℝ p)| ≤ 85 * P.J ^ 2 * θ := by
    obtain ⟨ψ, hψ⟩ := exists_extends_evenPart ha (frob_unitMat_sq_le p)
    obtain ⟨ψ', hψ'⟩ := exists_extends_evenPart ha' (frob_unitMat_sq_le p)
    calc _ ≤ 14 * P.J ^ 2 * (6 * θ) + P.eps := by
          refine (hψ.sub hψ').abs_le hP (by norm_num) (by norm_num) (by positivity) fun i hi => ?_
          simp only [Pi.sub_apply, evenPart, sqrt_zero, neg_zero, zero_smul]
          num [close _ (mem_points.2 (.inl rfl)), close _ (mem_points.2 (.inr ⟨p, hp, i, hi, .inl rfl⟩)),
            close _ (mem_points.2 (.inr ⟨p, hp, i, hi, .inr rfl⟩))]
      _ ≤ _ := by logs [hP.one_le_J]
  obtain ⟨E, symm, hess⟩ := ha.exists_hess 0
  obtain ⟨E', symm', hess'⟩ := ha'.exists_hess 0
  let ℰ := ((1 / 2 : ℝ) • E - (1 / 2 : ℝ) • E').submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have form (u) : quad ℰ (vec u ∘ finProdFinEquiv.symm) = 1 / 2 * dirD 2 a 0 u - 1 / 2 * dirD 2 a' 0 u := by
    rw [quad_submatrix_equiv, map_sub quad, Pi.sub_apply, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hess, hess',
      smul_eq_mul, smul_eq_mul]
  have units (p : Fin (n * f) × Fin (n * f)) : unitSum p = vec (unitMat ℝ p) ∘ finProdFinEquiv.symm := by
    ext
    simp [vec, -finProdFinEquiv_symm_apply]
  have entries (l l') : |ℰ l l'| ≤ 128 * P.J ^ 2 * θ :=
    calc _ ≤ 3 / 2 * (85 * P.J ^ 2 * θ) := abs_entry_le_of_units (E := ℰ)
          (((symm.smul _).sub (symm'.smul _)).submatrix _)
          (fun p hp => by simpa only [units, form] using at_units p hp) l l'
      _ ≤ _ := by linarith [show 0 ≤ P.J ^ 2 * θ by positivity]
  have unit : (vec v ∘ finProdFinEquiv.symm) ⬝ᵥ (vec v ∘ finProdFinEquiv.symm) = 1 := by
    rw [comp_equiv_dotProduct_comp_equiv, ← frobIp, ← frob_sq_eq, hv, one_pow]
  have size : ((n * f : ℕ) : ℝ) ≤ P.n ^ 2 := mod_cast (Nat.mul_le_mul hn (hf.trans hn)).trans_eq (sq _).symm
  have nodes : (P.J : ℝ) ≤ P.n := mod_cast hP.J_le
  calc _ ≤ ‖ℰ‖ := by simpa only [form, unit, mul_one] using abs_quad_le ℰ (vec v ∘ finProdFinEquiv.symm)
    _ ≤ (n * f : ℕ) * (128 * P.J ^ 2 * θ) := norm_le_of_entries (by positivity) entries
    _ ≤ P.n ^ 2 * (128 * P.n ^ 2 * θ) := by gcongr
    _ = 128 * P.n ^ 4 * θ := by ring
    _ ≤ P.M ^ 5 * θ := mul_le_mul_of_nonneg_right Par.pow_four_le θ_pos.le

end

section
variable {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}

/-- PAPER. P04 (6.2). -/
theorem State.hess_large (h : s.Valid B) {Θ} (hΘ : s.IsTheta O Θ)
    (definite : s.Definite O (3 / 4 * P.τ (P.θf s.l))) {v} (hv : frob v = 1) :
    |1 / 2 * dirD 2 (s.aU O) 0 v| = P.κ * |(Θ * (vᵀ * v)).trace| ∧
      3 / 4 * P.κ * P.τ (P.θf s.l) ≤ P.κ * |(Θ * (vᵀ * v)).trace| ∧
      3 / 4 * (P.θf s.l / P.M ^ 5 : ℝ) ≤ 3 / 4 * P.κ * P.τ (P.θf s.l) := by
  have scalar (c : ℝ) : (c • 1 * (vᵀ * v)).trace = c := by simp [← frob_sq_eq_trace, hv]
  have trace_ge : 3 / 4 * (P.τ (P.θf s.l) : ℝ) ≤ |(Θ * (vᵀ * v)).trace| := by
    rcases definite Θ hΘ with lower | upper
    · exact le_abs.2 (.inl ((scalar _).ge.trans (trace_mul_mono lower (posSemidef_transpose_mul v))))
    · exact le_abs.2 (.inr (le_neg.1 ((trace_mul_mono upper (posSemidef_transpose_mul v)).trans (scalar _).le)))
  have κ_ge : 1 / (P.M : ℝ) ≤ P.κ := by simpa using Rat.cast_le (K := ℝ).2 P.inv_M_le_κ
  have τ_pos : (0 : ℝ) < P.τ (P.θf s.l) := by
    unfold Par.τ Par.θf
    positivity
  refine ⟨by rw [State.eq_second h hΘ, abs_mul, abs_of_pos (a := (P.κ : ℝ)) (by positivity)], ?_, ?_⟩
  · calc _ = P.κ * (3 / 4 * (P.τ (P.θf s.l) : ℝ)) := by ring
      _ ≤ _ := by gcongr
  · calc _ = 3 / 4 * (1 / P.M) * (P.τ (P.θf s.l) : ℝ) := by logs [Par.τ]
      _ ≤ _ := by gcongr

/-- Proof of Theorem 6.3 (a): on a YES instance, `a^G` and `a^U` are not close at all points of `𝒫`. -/
private theorem State.not_close (hP : P.Ok) (hF : P.Fine) (h : s.Valid B)
    (yes : minNormalizedDet (rowLat B) ≤ 1) (hγ : P.γi s.l ≤ s.ndl B) (hΘ : s.Definite O (3 / 4 * P.τ (P.θf s.l))) :
    ¬∀ x ∈ points ℝ P.n s.f P.J, |s.aG O B x - s.aU O x| ≤ 3 * P.θf (s.l - 1) := fun close => by
  obtain ⟨analyticG, analyticU⟩ := State.lem_smooth (O := O) h
  obtain ⟨v, hv, constant⟩ := State.lem_flat (O := O) hP h yes hγ
  have ratio : P.M ^ 5 * P.θf (s.l - 1) = (P.θf s.l / P.M ^ 6 : ℝ) := by logs [h.one_le, h.le_k, Par.θf]
  have numbers : P.M ^ 3 * P.eps + P.θf s.l / P.M ^ 6 < 3 / 4 * (P.θf s.l / P.M ^ 5 : ℝ) := by
    logs [hF.eps_mul_le (s.l - 1), Par.le_M' (P := P)]
  obtain ⟨Θ, isTheta⟩ := State.lem_raise (O := O) h
  obtain ⟨second, definite, large⟩ := State.hess_large h isTheta hΘ hv
  obtain ⟨flat, small⟩ := hess_flat hP analyticG hv constant
  have near : |1 / 2 * dirD 2 (s.aG O B) 0 v - 1 / 2 * dirD 2 (s.aU O) 0 v| ≤ P.M ^ 5 * P.θf (s.l - 1) :=
    hess_close hP h.f_pos.2 le_rfl analyticG analyticU hv (by num [hF.four_eps_le (s.l - 1)]) close
  rw [abs_sub_comm] at near
  linarith [abs_sub_abs_le_abs_sub (1 / 2 * dirD 2 (s.aU O) 0 v) (1 / 2 * dirD 2 (s.aG O B) 0 v)]

end

/-! ## Bases, states and estimates -/

section
variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] {ch : Choices 𝕜 P.n} {est : AllowedAnswers (estSig 𝕜 P.n)}
  {O : Oracle P.Query} {L B : Matrix (Fin P.n) (Fin P.n) 𝕜} {d : 𝕜} {s t : State 𝕜 P.n}

theorem scaled_spec (hL : IsUnit (re L).det) (hd : 0 < algebraMap 𝕜 ℝ d) : IsUnit (re (d⁻¹ • L)).det ∧
    minNormalizedDet (rowLat (re (d⁻¹ • L))) = minNormalizedDet (rowLat (re L)) / algebraMap 𝕜 ℝ d := by
  rw [re_inv_smul, div_eq_inv_mul]
  exact dmin_rowLat_smul hL (inv_pos.2 hd)

theorem reduced_spec [Enc 𝕜] {line} (hc : ch.Fine) (hB : IsUnit (re B).det) :
    (reduced line B).Meets ch ⊤ 1 0 fun B' => IsUnit (re B').det ∧ rowLat (re B') = rowLat (re B) ∧
      (P.γ < minNormalizedDet (rowLat (re B)) → P.Long (re B')) := by
  refine .ask trivial fun T chosen => .step ?_
  obtain ⟨unimodular, isReduced⟩ := hc.red (B * Bᵀ) (re_mul_transpose B B ▸ posDef_mul_transpose hB) T chosen
  have unit : IsUnit (re (T.map (↑) * B)).det := by
    rw [re_intCast_mul, det_mul]
    exact (isUnit_det_map (Int.castRingHom ℝ) unimodular).mul hB
  have same : rowLat (re (T.map (↑) * B)) = rowLat (re B) := by rw [re_intCast_mul, rowLat_unimodular unimodular]
  have gram := posDef_mul_transpose unit
  refine ⟨unit, same, fun no i => le_trans ?_ ((dminG_gs (one_le_two.trans P.two_le_n) gram).2 ?_ i)⟩
  · rw [← dmin_rowLat gram, same]
    gcongr <;> linarith
  · simpa only [re_intCast_mul, re_mul_transpose, transpose_mul, Matrix.mul_assoc] using isReduced

theorem Probed.ready (h : Probed B s) : s.real.Ready (re B) := ⟨h.valid, fun i _ => h.adm i⟩

/-- The list of step 3 has a member for every point, with the estimates at this point. -/
theorem out_compare {K : Type} [Field K] {B : Matrix (Fin P.n) (Fin P.n) K} {s : State K P.n} {ans l} {y : List _}
    (o : (Alg.mapA l fun x => (estBoth B s x).bind fun a => .pure (x, a)).Out ans y) :
    y.map (·.1) = l ∧ ∀ p ∈ y, (estBoth B s p.1).Out ans p.2 := by
  replace o := Alg.out_mapA o
  induction o with
  | nil => simp
  | cons head _ ih =>
    obtain ⟨a, estimated, rfl⟩ := head
    exact ⟨congrArg _ ih.1, List.forall_mem_cons.2 ⟨estimated, ih.2⟩⟩

theorem pr_inaccurate (x : Scale 𝕜 P.n) (μ) (hμ : μ ∈ (P.estTask O).laws x) :
    μ.prob {a | ¬P.accurate O x a} ≤ P.eps ^ 2 := by
  by_cases h : P.Estimable x
  · simpa [Par.accurate, h, Par.estTask] using (hμ h).2
  · simp [Par.accurate, h, sq_nonneg]

/-- An estimate is inaccurate with probability at most `ε²`. -/
theorem prob_inaccurate : ∀ q : (stepSig 𝕜 P.n).Query, (Alg.ask q).prob ((P.estTask O).laws.add (.on ch))
    (¬(P.accurate O).add ch q ·) ≤ .ofReal (P.eps ^ 2)
  | .inl x => Alg.prob_ask_le (pr_inaccurate x)
  | .inr _ => by
    refine (Alg.prob_eq_zero fun _ o wrong => ?_).trans_le zero_le
    obtain ⟨_, hμ, ha⟩ := Alg.out_ask.1 o
    exact wrong (hμ _ ha)

theorem ofReal_tenth : ENNReal.ofReal 0.1 = 0.1 := by
  rw [show (0.1 : ℝ) = (0.1 : ℝ≥0) by norm_num, ENNReal.ofReal_coe_nnreal]
  rfl

/-- At most `1/ε` events, each of probability at most `ε²`. -/
theorem Par.Ok.total_le (hP : P.Ok) {c : ℕ} (h : c ≤ 2 ^ P.lg) : c * ENNReal.ofReal (P.eps ^ 2) ≤ 0.1 := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul c.cast_nonneg, ← ofReal_tenth]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Par.eps_real]
  logs [hP.M_le, Par.le_M' (P := P)]

/-- The state that Algorithm 5.5 returns. -/
theorem probed_of_explore [Enc 𝕜] {θ} (hc : ch.Fine) (hθ : P.Threshold θ) (hB : Based P (re B))
    (h : s.real.Ready (re B)) (o : (explore θ s).Out (est.add ch) (some t)) : Probed B t ∧ t.l = s.l :=
  have ⟨keeps, adm⟩ := explore_keeps hc hθ h o
  ⟨⟨hB, keeps.ready.toValid, adm⟩, keeps.l⟩

namespace Probed

variable {x : Matrix (Fin P.n) (Fin s.f) 𝕜}

omit [Algebra 𝕜 ℝ] in
private theorem estU_eq [CharZero 𝕜] : s.estU x = s.estB (((P.κ : ℚ) : 𝕜) • (xᵀ * x)) := by
  rw [State.estU, State.ext₀_eq]
  rfl

theorem re_move : re (((P.κ : ℚ) : 𝕜) • (xᵀ * x)) = (P.κ : ℝ) • ((re x)ᵀ * re x) := by
  rw [re_smul_left, re_mul, re_transpose, map_ratCast]

theorem psd_move : (re (((P.κ : ℚ) : 𝕜) • (xᵀ * x))).PosSemidef :=
  re_move (x := x) ▸ (posSemidef_transpose_mul (re x)).smul (by positivity)

variable (h : Probed B s) (hx : P.κ * ‖re x‖ ^ 2 ≤ 1)
include h hx

private theorem ext_spec : (re (s.ext B x)).PosDef ∧ P.Adm s.famExt (re (s.ext B x)) ∧
    P.Inv (re B) s.famExt (re (s.ext B x)) P.k :=
  State.real_ext B s x ▸ h.valid.adm_ext h.based.long h.adm hx

theorem estG_meets : (s.estG B x).Meets ⊤ P.Estimable 1 0 ⊤ :=
  have ⟨posDef, adm, inv⟩ := h.ext_spec hx
  estimate_meets ((Nat.sub_le ..).trans h.valid.le_k) h.valid.valid_famExt h.valid.full_famExt posDef adm inv _

theorem estG_sure : (s.estG B x).Sure (P.accurate O) fun a => |a - s.real.aG O (re B) (re x)| ≤ 2 * P.eps := by
  obtain ⟨posDef, adm, inv⟩ := h.ext_spec hx
  rw [State.aG, State.real_ext]
  exact estimate_sure ((Nat.sub_le ..).trans h.valid.le_k) h.valid.valid_famExt h.valid.full_famExt posDef adm inv _

variable [CharZero 𝕜]

theorem estBoth_meets : (estBoth B s x).Meets ⊤ P.Estimable 2 0 ⊤ :=
  have estU : (s.estU x).Meets ⊤ P.Estimable 1 0 ⊤ := estU_eq (s := s) ▸ State.estB_meets h.valid h.adm psd_move
  (h.estG_meets hx).bind (c' := 1) (e' := 0) fun _ _ => estU.map fun _ _ => trivial

theorem estBoth_sure : (estBoth B s x).Sure (P.accurate O) fun a =>
    |a.1 - s.real.aG O (re B) (re x)| ≤ 2 * P.eps ∧ |a.2 - s.real.aU O (re x)| ≤ 2 * P.eps := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [h.valid.aU_eq, ← re_move]
  exact ⟨h.estG_sure hx a ha, State.estB_sure h.valid h.adm psd_move b (estU_eq (s := s) ▸ hb)⟩

/-- Accurate estimates differ as `a^G(x)` and `a^U(x)` do, up to `4 ε`. -/
theorem estBoth_gap {a} (ha : (estBoth B s x).Out (P.accurate O) a) :
    |(|(a.1 : ℝ) - a.2|) - (|s.real.aG O (re B) (re x) - s.real.aU O (re x)|)| ≤ 4 * P.eps := by
  obtain ⟨nearG, nearU⟩ := h.estBoth_sure hx a ha
  grw [abs_abs_sub_abs_le_abs_sub, sub_sub_sub_comm, abs_sub, nearG, nearU]
  linarith

omit [CharZero 𝕜] in
theorem descend [Enc 𝕜] (hc : ch.Fine) (hl : s.l ≠ 1) : (s.descend B x).choose.Sure ch fun t =>
    t.real.Ready (re B) ∧ t.l + 1 = s.l ∧ ∀ O, t.real.adv O = |s.real.aG O (re B) (re x) - s.real.aU O (re x)| :=
  h.valid.descend_ready hc h.adm hl hx

end Probed

/-- The list of step 3: all points of `𝒫`, with estimates that differ as `a^G(x)` and `a^U(x)` do. -/
private theorem Probed.compare [CharZero 𝕜] (h : Probed B t) :
    (Alg.mapA (points 𝕜 P.n t.f P.J) fun x => (estBoth B t x).bind fun a => .pure (x, a)).Sure (P.accurate O) fun l =>
      l.map (·.1) = points 𝕜 P.n t.f P.J ∧ ∀ y ∈ l, P.κ * ‖re y.1‖ ^ 2 ≤ 1 ∧
        |(|(y.2.1 : ℝ) - y.2.2|) - (|t.real.aG O (re B) (re y.1) - t.real.aU O (re y.1)|)| ≤ 4 * P.eps := fun _ o =>
  have ⟨complete, estimated⟩ := out_compare o
  ⟨complete, fun y hy =>
    have small := κ_points (complete ▸ List.mem_map_of_mem hy)
    ⟨small, h.estBoth_gap small (estimated y hy)⟩⟩

/-! ## Invariants and the number of estimates -/

variable (P) in
/-- The bound `2 n² M⁹/θ₁ + 5 n⁵` for the number of estimates for one index. -/
@[expose] noncomputable def Par.perLevel : ℕ := 2 * P.n ^ 2 * ⌊P.M ^ 9 / P.θf 1⌋₊ + 5 * P.n ^ 5

private theorem Par.floor_eq {l : ℕ} : ⌊P.M ^ 9 / P.θf l⌋₊ = 2 * P.M ^ (11 * (P.k - l) + 9) := by
  rw [← Nat.floor_natCast (R := ℚ) (2 * _), θf]
  congr 1
  push_cast
  field

/-- The bound holds also if the choices and the rounds of the loops are counted: four choices in a round of Algorithm
5.5, two in step 3 of Algorithm 6.2 and two in step 1. -/
private theorem Par.count_body (hP : P.Ok) {l : ℕ} (hl : 1 ≤ l) :
    (⌊P.M ^ 9 / P.θf l⌋₊ + 1) * (P.n ^ 2 + 6) + ((2 * P.J * (P.n * P.n) ^ 2 + 1) * 2 + 2) ≤ P.perLevel - 2 := by
  have rounds : ⌊P.M ^ 9 / P.θf l⌋₊ ≤ ⌊P.M ^ 9 / P.θf 1⌋₊ := by
    rw [floor_eq, floor_eq]
    gcongr
  have two_le : 2 ≤ ⌊P.M ^ 9 / P.θf 1⌋₊ := floor_eq ▸ Nat.le_mul_of_pos_right 2 (by positivity)
  have large : 64 ≤ P.n := le_trans (by norm_num) hP.pow_le_n
  have explore : (⌊P.M ^ 9 / P.θf l⌋₊ + 1) * (P.n ^ 2 + 6) ≤ 2 * P.n ^ 2 * ⌊P.M ^ 9 / P.θf 1⌋₊ := by
    grw [rounds]
    nlinarith [Nat.pow_le_pow_left large 2]
  have compare : (2 * P.J * (P.n * P.n) ^ 2 + 1) * 2 + 4 ≤ 5 * P.n ^ 5 := by
    grw [hP.J_le]
    nlinarith [Nat.pow_le_pow_left large 5]
  rw [perLevel]
  omega

/-- `k (2 n² M⁹/θ₁ + 5 n⁵) ≤ 1/ε`, once for the calls and once for the rounds of the loops. -/
private theorem Par.Fine.count_le (hF : P.Fine) : P.k * P.perLevel + P.k * P.perLevel ≤ 2 ^ P.lg := by
  obtain ⟨d, hd⟩ : ∃ d, P.k = d + 1 := Nat.exists_eq_add_of_le' P.one_le_k
  calc _ ≤ P.M ^ (11 * d + 13) := by
        rw [perLevel, floor_eq, show P.k - 1 = d by omega]
        logs [nk_le_M (P := P), n_le_M (P := P), pow_le_M (P := P)]
    _ ≤ P.M ^ (22 * P.k) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = _ := by rw [hF, M, ← pow_mul, mul_comm]

variable [CharZero 𝕜] [Enc 𝕜] (hP : P.Ok) (hF : P.Fine) (hc : ch.Fine)
include hP hF hc

private theorem fineBody_meets (hB : Based P (re B)) (h : s.real.Ready (re B)) :
    (fineBody B s).Meets (est.add ch) P.Askable (P.perLevel - 2) (P.perLevel - 2)
      (Sum.elim (fun t => t.real.Ready (re B) ∧ t.l - 1 < s.l - 1) ⊤) := by
  have explored :=
    (explore_meets (est := est) hc (hF.threshold h.one_le) h).le (Nat.mul_le_mul_left _ (Nat.le_succ _)) le_rfl
  have count := Par.count_body hP h.one_le
  refine .step_bind ((explored.bind ?_).le count count)
  rintro (_ | t) ht
  · exact .pure trivial
  obtain ⟨keeps, adm⟩ := ht t rfl
  have probed : Probed B t := ⟨hB, keeps.ready.toValid, adm⟩
  have length : (points 𝕜 P.n t.f P.J).length ≤ 2 * P.J * (P.n * P.n) ^ 2 + 1 := by
    grw [length_points, show t.f ≤ P.n from probed.valid.f_pos.2]
  have compare := (Alg.Meets.mapA (l := points 𝕜 P.n t.f P.J) (P := ⊤)
    (f := fun x => (estBoth B t x).bind fun a => .pure (x, a))
    fun x hx => (probed.estBoth_meets (κ_points hx)).map fun _ _ => trivial).and fun _ o => (out_compare o).1
  walk [such_meets, fun x hx level => State.choose_meets (probed.descend (x := x) hx hc level)]
  · next found _ => -- the point of the descent lies in `𝒫`
    exact κ_points (hl.2 ▸ List.mem_map_of_mem found.1)
  · obtain ⟨ready, level, -⟩ := hu
    have same : t.l = s.l := keeps.l
    have pos : 1 ≤ u.l := ready.one_le
    exact ⟨ready, by omega⟩

variable (hL : IsUnit (re L).det) (hd : 0 < algebraMap 𝕜 ℝ d)
include hL hd

/-- For all estimates: Algorithm 6.2 ends, and all estimates are computed with bases as in Definition 5.1. Step 2 is
carried out at most `k` times. -/
theorem fine_meets : (fine L d).Meets (est.add ch) P.Askable (P.k * P.perLevel) (P.k * P.perLevel) ⊤ := by
  have two_le : 2 ≤ P.perLevel := by
    have := Par.count_body hP le_rfl
    omega
  have total : P.k * (P.perLevel - 2) + 2 * P.k = P.k * P.perLevel := by
    rw [mul_comm 2, ← mul_add, Nat.sub_add_cancel two_le]
  have pos := P.one_le_k
  refine ((reduced_spec hc (scaled_spec hL hd).1).inr.bind (c' := 1 + P.k * (P.perLevel - 2))
    (e' := 0 + P.k * (P.perLevel - 2 + 1)) fun B hB => ?_).le (by omega) (by rw [mul_add]; omega)
  refine .whether (fun _ => .pure trivial) fun long =>
    (State.choose_meets (State.ready_top hc hB.1)).inr.bind fun s top => ?_
  have levels : s.l - 1 + 1 = P.k := by omega
  refine (Alg.Meets.loop_measure (·.real.Ready (re B)) (·.l - 1) top.1 fun _ h =>
    fineBody_meets hP hF hc ⟨hB.1, not_not.1 long⟩ h).le ?_ ?_ <;> rw [levels]

/-! ## Parts (a) and (b), if all estimates are accurate -/

private theorem fine_yes (yes : minNormalizedDet (rowLat (re L)) ≤ algebraMap 𝕜 ℝ d) :
    (fine L d).Sure ((P.accurate O).add ch) (· = true) := by
  obtain ⟨unit, scaled⟩ := scaled_spec hL hd
  refine (reduced_spec hc unit).sure.inr.bind fun B ⟨hB, same, _⟩ => .whether (fun _ => .pure rfl) fun long =>
    (State.ready_top hc hB).inr.bind fun _ top => .loop (·.real.Ready (re B)) top.1 ?_
  have based : Based P (re B) := ⟨hB, not_not.1 long⟩
  intro s hs
  have hθ := hF.threshold hs.one_le
  have compare {t} (explored) :=
    (probed_of_explore (est := P.accurate O) (t := t) hc hθ based hs explored).1.compare (O := O)
  walk [fineBody, such_sure]
  · next t explored sparse _ close => -- step 4 is not reached
    obtain ⟨probed, level⟩ := probed_of_explore hc hθ based hs explored
    refine absurd (fun x hx => ?_) (State.not_close (O := O) hP hF probed.valid (by rwa [same, scaled, div_le_one hd])
      (probed.valid.γi_le_ndl sparse) (level ▸ (pe_stop hc hθ hs _ explored t rfl).2.1))
    obtain ⟨_, mem, rfl⟩ := List.mem_map.1 (map_re_points (𝕜 := 𝕜) ▸ hx)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hl.1 ▸ mem)
    have estimates : |(y.2.1 : ℝ) - y.2.2| < 2 * P.θf (t.l - 1) := by exact_mod_cast by simpa using close y hy
    calc _ ≤ |(y.2.1 : ℝ) - y.2.2| + 4 * P.eps := by linarith [(abs_le.1 (hl.2 y hy).2).1]
      _ ≤ 2 * P.θf (t.l - 1) + 4 * P.eps := by linarith
      _ ≤ _ := by linarith [hF.four_eps_le (t.l - 1)]
  · next explored _ _ _ found level => -- step 3: the descent
    exact ((probed_of_explore hc hθ based hs explored).1.descend (hl.2 _ found.1).1 hc level u hu).1

private theorem fine_no (no : P.γ * algebraMap 𝕜 ℝ d < minNormalizedDet (rowLat (re L))) (hO : P.Good O) :
    (fine L d).Sure ((P.accurate O).add ch) (· = false) := by
  obtain ⟨unit, scaled⟩ := scaled_spec hL hd
  refine (reduced_spec hc unit).sure.inr.bind fun B ⟨hB, same, long⟩ => ?_
  have no : P.γ < minNormalizedDet (rowLat (re B)) := by rwa [same, scaled, lt_div_iff₀ hd]
  have based : Based P (re B) := ⟨hB, long (same ▸ no)⟩
  have first : P.θf P.k = 1 / 2 := by simp [Par.θf]
  have top := (State.ready_top (line := [6, 2, 1, 3]) hc hB).and
    (State.half_le_adv_top hP hO (first ▸ hF.threshold P.one_le_k))
  refine .whether (fun short => (short based.long).elim) fun _ => top.inr.bind fun s₀ ⟨h₀, adv⟩ =>
    .loop (fun s => s.real.Ready (re B) ∧ P.θf s.l ≤ s.real.adv O) ⟨h₀.1, by rwa [h₀.2, first]⟩ ?_
  rintro s ⟨hs, adv⟩
  have hθ : P.Threshold (P.θf s.l) := hF.threshold hs.one_le
  have compare {t} (explored) :=
    (probed_of_explore (est := P.accurate O) (t := t) hc hθ based hs explored).1.compare (O := O)
  have differ {t : State 𝕜 P.n} {y : Matrix (Fin P.n) (Fin t.f) 𝕜 × ℚ × ℚ}
      (found : 2 * P.θf (t.l - 1) ≤ |y.2.1 - y.2.2|)
      (gap : |(|(y.2.1 : ℝ) - y.2.2|) - (|t.real.aG O (re B) (re y.1) - t.real.aU O (re y.1)|)| ≤ 4 * P.eps) :
      P.θf (t.l - 1) ≤ |t.real.aG O (re B) (re y.1) - t.real.aU O (re y.1)| :=
    calc (P.θf (t.l - 1) : ℝ) ≤ 2 * P.θf (t.l - 1) - 4 * P.eps := by linarith [hF.four_eps_le (t.l - 1)]
      _ ≤ |(y.2.1 : ℝ) - y.2.2| - 4 * P.eps := sub_le_sub_right (mod_cast found) _
      _ ≤ _ := by linarith [(abs_le.1 gap).2]
  walk [fineBody, such_sure]
  · next stuck => -- step 2 returns a state
    simpa using explore_no (O := O) hP hc hθ no hs (.refl s) (by linarith [hθ.bounds.1]) _ stuck
  · next explored dense => -- step 2: `nd(Λ_l) > γ`
    obtain ⟨sub, mean⟩ := (probed_of_explore hc hθ based hs explored).1.valid.dmin_le_ndl dense.1
    linarith [dense.2]
  · next t explored _ _ y found level => -- step 3 at `l = 1`: Lemma 4.7
    obtain ⟨small, gap⟩ := hl.2 y found.1
    have close := State.lem_zero (O := O) hP (probed_of_explore hc hθ based hs explored).1.valid no level small
    linarith [differ (of_decide_eq_true found.2) gap, hF.four_eps_le (t.l - 1), show (0 : ℝ) < P.eps by positivity]
  · next explored _ _ y found level => -- step 3: the descent
    obtain ⟨small, gap⟩ := hl.2 y found.1
    obtain ⟨ready, next, adv_eq⟩ := (probed_of_explore hc hθ based hs explored).1.descend small hc level u hu
    exact ⟨ready, by simpa only [adv_eq, Nat.eq_sub_of_add_eq next] using differ (of_decide_eq_true found.2) gap⟩

/-- The proof of Theorem 6.3 (`FineTheorem`), for every procedure whose estimates lie in `[0, 1]` and satisfy (5.1). The
algorithm terminates for all estimates, with choices in `ch`; `prob` bounds the probability of the wrong output.
Not vacuous: `exists_par_no`, `exists_choices`. -/
theorem thm_fine :
    (∀ est, (fine L d).events (.on (AllowedAnswers.add est ch)) ≤ 2 ^ P.lg) ∧ ∀ O : Oracle P.Query,
    (minNormalizedDet (rowLat (re L)) ≤ algebraMap 𝕜 ℝ d →
      (fine L d).prob ((P.estTask O).laws.add (.on ch)) (· ≠ true) ≤ 0.1) ∧
    (P.γ * algebraMap 𝕜 ℝ d < minNormalizedDet (rowLat (re L)) → P.Good O →
      (fine L d).prob ((P.estTask O).laws.add (.on ch)) (· ≠ false) ≤ 0.1) := by
  have wrong {O b} (h : (fine L d).Sure ((P.accurate O).add ch) (· = b)) :
      (fine L d).prob ((P.estTask O).laws.add (.on ch)) (· ≠ b) ≤ 0.1 :=
    ((fine_meets hP hF hc hL hd).prob_le (fun _ _ => id) prob_inaccurate h).trans
      (hP.total_le (le_self_add.trans hF.count_le))
  refine ⟨fun _ => (fine_meets hP hF hc hL hd).events.trans (mod_cast hF.count_le), fun _ => ⟨?_, ?_⟩⟩
  · exact fun yes => wrong (fine_yes hP hF hc hL hd yes)
  · exact fun no hO => wrong (fine_no hP hF hc hL hd no hO)

end

end QL.P04
