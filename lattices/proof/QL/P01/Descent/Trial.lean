/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Data.Poly.Relative
public import QL.P01.DescentSetup.Quadric
public import QL.P01.Descent.Count
import QL.LinAlg.Tensor.Two
import QL.P01.RankTwoOracle.Basic
import QL.Gauss.Form.SamplingInstance
import QL.P01.DescentSetup.Forms
import QL.Num.Logs.Basic
public import QL.Text.Alg.Loops.Counter
public import QL.LinAlg.Positive.Complex
import QL.LinAlg.Positive.Sup
public import Crypto.Util.Sqrt

/-! # The parts of a trial and the two cases of an improvement step (Construction 22.10; Lemmas 22.12 to 22.15)

The trusted forms of the lemmas are the fields of `Scene.Trials`. -/

public section

namespace QL.Descent

open Matrix Module RankTwo
open scoped MatrixOrder

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι']

private theorem Par.pos (P : Par) : 0 < P.Θ := one_pos.trans_le P.one_le

/-- For every `t` the input `ask t` is that for some `t'` with `2/3 𝔤_{r, t} ≤ 𝔤_{r, t'} ≤ 3/2 𝔤_{r, t}`. -/
@[expose] def Par.Approximates (P : Par) (ask : EN k → Query (EN k)) : Prop :=
  ∀ t, ∃ t', ask t = P.exactQuery t' ∧ TotLe (((2 / 3 : ℚ) : EN k) • gram (P.Θ ^ 11) t) (gram (P.Θ ^ 11) t') ∧
    TotLe (gram (P.Θ ^ 11) t') (((3 / 2 : ℚ) : EN k) • gram (P.Θ ^ 11) t)

theorem Par.approximates_query (P : Par) : P.Approximates (k := k) P.query :=
  fun t => ⟨_, rfl, gram_roundParam (pow_pos P.pos 11) t⟩

omit [DecidableEq ι] in
theorem Pair.mem_cut {d : Pair k ι} {J : Submodule (EN k) (ι → EN k)} {ξ y : ι → EN k} {z : EN k} :
    y ∈ d.cut J ξ z ↔ y ∈ J ∧ (ξ - z • d.χ) ⬝ᵥ y = 0 := Iff.rfl

/-- PAPER. The text after Construction 22.10: `z_ℓ` exists, and `(z_ℓ, 1)` spans `ℓ_E`, because the line that contains
`(1, 0)` has degree `-(log r)/2 ≤ 0`. -/
theorem span_slope {q : Query (EN k)} (hr : 1 ≤ q.r) {S : Submodule (EN k) (Fin 2 → EN k)} (h : q.IsLine S) :
    S = .span (EN k) {![slope S, 1]} := by
  obtain ⟨y, h0, rfl⟩ := exists_eq_span_singleton h.finrank_eq
  have h1 : y 1 ≠ 0 := fun zero => by
    obtain ⟨d, d_ne, hd⟩ := exists_nsmul_mem (q.lat.mem_span y)
    have rank : moduleRank (q.lat.saturatedCut (.span (EN k) {y})).1 = 1 := q.lat.rk_line (q.lat.mem_span y) h0
    have deg := deg_eq_of_snd rank ⟨hd, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)⟩
      (smul_ne_zero (Nat.cast_ne_zero.2 d_ne) h0) (by simp [zero])
    have deg_pos := (q.kappa_nonneg.trans_lt h.lt_deg).trans_eq deg
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q.r from mod_cast hr)]
  have hP := isProj_projOf (Submodule.span (EN k) {y})
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hP.map_mem (Pi.single 1 1))
  have upper : a * y 0 = projOf (.span (EN k) {y}) 0 1 := by simpa [mulVec, dotProduct] using congrFun ha 0
  have lower : a * y 1 = projOf (.span (EN k) {y}) 1 1 := by simpa [mulVec, dotProduct] using congrFun ha 1
  have a_ne : a ≠ 0 := by
    rintro rfl
    have fix := congrFun (hP.map_id y (Submodule.mem_span_singleton_self y)) 1
    exact h1 (by simpa [mulVec, dotProduct, hP.symm.apply 0 1, ← upper, ← lower, eq_comm] using fix)
  rw [slope, ← upper, ← lower, ← Submodule.span_singleton_smul_eq (inv_ne_zero h1).isUnit]
  congr 2
  ext i
  fin_cases i <;> simp [h1]
  field_simp

namespace Pair.Valid

variable {d : Pair k ι} {M : HermitianLattice (EN k) ι} (h : d.Valid M)
include h

theorem reduce_mem {ξ : ι → EN k} (hξ : ξ ∈ dualModule M.carrierModule) : d.reduce ξ ∈ dualModule M.carrierModule :=
  sub_mem hξ ((dualModule M.carrierModule).smul_mem ⟨_, isIntegral_nearestInt _⟩ h.χ_mem)

theorem coord_t_reduce (ξ : ι → EN k) (j : Fin (2 ^ k)) :
    -(1 / 2) < coord (d.t (d.reduce ξ)) j ∧ coord (d.t (d.reduce ξ)) j ≤ 1 / 2 := by
  rw [reduce, sub_eq_add_neg, ← neg_smul, h.t_add_smul, ← sub_eq_add_neg]
  exact coord_sub_nearestInt _ j

omit h in
/-- PAPER. Construction 22.10, 2 (a): `d.reduce ξ` is the element of `ξ + 𝓞 χ` for which the coordinates of `t` lie in
`(-1/2, 1/2]`. -/
theorem eq_reduce_iff (h : d.Valid M) {ξ ξ' : ι → EN k} :
    ξ' = d.reduce ξ ↔ (∃ y : EN k, IsIntegral ℤ y ∧ ξ' = ξ + y • d.χ) ∧
    ∀ j, -(1 / 2) < coord (d.t ξ') j ∧ coord (d.t ξ') j ≤ 1 / 2 := by
  have reduce_eq : d.reduce ξ = ξ + -nearestInt (d.t ξ) • d.χ := by rw [reduce, sub_eq_add_neg, neg_smul]
  refine ⟨fun e => e ▸ ⟨⟨_, (isIntegral_nearestInt _).neg, reduce_eq⟩, h.coord_t_reduce ξ⟩, ?_⟩
  rintro ⟨⟨y, hy, rfl⟩, small⟩
  have same : y + nearestInt (d.t ξ) = 0 := coord_injective <| funext fun j => by
    obtain ⟨z, hz⟩ := isIntegral_iff_coord.1 (hy.add (isIntegral_nearestInt (d.t ξ))) j
    have differ : coord (d.t (ξ + y • d.χ)) j = coord (d.t (d.reduce ξ)) j + z := by
      rw [reduce_eq, h.t_add_smul, h.t_add_smul, ← hz]
      simp [coord]
      ring
    have lt_one : |z| < 1 := by
      rw [← Int.cast_lt (R := ℚ), Int.cast_abs, Int.cast_one, abs_lt]
      constructor <;> linarith [small j, h.coord_t_reduce ξ j]
    rw [hz, Int.abs_lt_one_iff.1 lt_one]
    simp [coord]
  rw [reduce_eq, eq_neg_of_add_eq_zero_left same]

variable [M.Full] [Enumeration ι] [QCoord (EN k)]

/-- Proof of Lemma 22.12 (b): the call is made on a sampling instance whose discrete Gaussian is `𝖣`. -/
theorem inst_valid : (d.inst M).Valid ∧
    ∀ A : Set (ι → EN k), (d.inst M).law.prob {y | M.ofCoords y ∈ A} = h.law.prob {ξ | (ξ : ι → EN k) ∈ A} :=
  ⟨(M.isZBasis_sharpBasis.valid_instOn h.sampler.1 h.sampler.2.1 h.Φ_pos h.sampler.2.2 0 true).1, fun A => by
    simpa only [map_zero] using! M.pr_law_inst _ h.Φ_pos 0 true A⟩

/-- Proof of Lemma 22.12 (d), first sentence, for an event that does not change if an element of `𝓞 χ` is added to
`ξ`. -/
theorem pr_reduce_le {A : Set (ι → EN k)} (hA : ∀ ξ (y : EN k), IsIntegral ℤ y → (ξ + y • d.χ ∈ A ↔ ξ ∈ A))
    {ν : PMF (Fin (d.inst M).D → ℤ)} (hν : (d.inst M).Close ν) :
    ν.prob {y | d.reduce (M.ofCoords y) ∈ A} ≤ h.law.prob {ξ | (ξ : ι → EN k) ∈ A} + 1 / 8 := by
  simp only [reduce, sub_eq_add_neg, ← neg_smul, hA _ _ (isIntegral_nearestInt _).neg, ← h.inst_valid.2]
  exact (hν.pr_le _).trans_eq (by norm_num [SamplingInstance.eps, inst, HermitianLattice.inst, instOn])

/-- Proof of Lemma 22.12 (d). -/
theorem pr_determined_le {A : Set (ι → EN k)} (hA : h.Determined A) {ν : PMF (Fin (d.inst M).D → ℤ)}
    (hν : (d.inst M).Close ν) :
    ν.prob {y | d.reduce (M.ofCoords y) ∈ A} ≤ h.law.prob {ξ | (ξ : ι → EN k) ∈ A} + 1 / 8 := by
  have invariant (ξ) (y : EN k) (hy : IsIntegral ℤ y) :
      ξ + y • d.χ ∈ A ∩ dualModule M.carrierModule ↔ ξ ∈ A ∩ dualModule M.carrierModule := by
    have mem := (dualModule M.carrierModule).add_mem_iff_left (x := ξ)
      ((dualModule M.carrierModule).smul_mem ⟨y, hy⟩ h.χ_mem)
    exact (and_congr_right' mem).trans (and_congr_left fun hξ => (hA _ hξ _ (mem.2 hξ) (h.alike_add_smul ξ hy)).symm)
  have sample_mem (y : Fin (d.inst M).D → ℤ) : d.reduce (M.ofCoords y) ∈ dualModule M.carrierModule :=
    h.reduce_mem (M.ofCoords_mem y)
  simpa [sample_mem] using h.pr_reduce_le invariant hν

omit [Enumeration ι] [QCoord (EN k)] in
/-- Proof of Lemma 22.15 (3): the event `ξ(e) = 0`, for `χ(e) = 0`, is determined by the restriction to `Γ`. -/
theorem determined_dot_eq_zero {e : ι → EN k} (he : d.χ ⬝ᵥ e = 0) : h.Determined {ξ | ξ ⬝ᵥ e = 0} := by
  obtain ⟨n, n_ne, mem⟩ := exists_nsmul_mem (M.mem_span e)
  intro ξ _ ξ' _ alike
  have : ξ ⬝ᵥ e = ξ' ⬝ᵥ e := by simpa [n_ne] using alike.kernel _ mem (by simp [he])
  rw [Set.mem_ofPred_eq, this, Set.mem_ofPred_eq]

omit [Enumeration ι] [QCoord (EN k)] in
/-- Proof of Lemma 22.15 (3): `ξ(e) = 0` with probability at most `3/4`. -/
theorem pr_dot_eq_zero {e : ι → EN k} (he : e ≠ 0) : h.law.prob {ξ | (ξ : ι → EN k) ⬝ᵥ e = 0} ≤ 3 / 4 :=
  calc _ ≤ h.law.prob {ξ | tr ((ξ : ι → EN k) ⬝ᵥ e) = 0} :=
        PMF.pr_mono _ fun _ hξ => (congrArg tr hξ).trans (map_zero _)
    _ ≤ 3 / 4 := dualModLaw_vanish (S := .ofE d.Φ h.Φ_pos) (one_le_four_mul_inner_ofE h.sampler.1 h.sampler.2.1)
        h.sampler.2.2 he

end Pair.Valid

/-- A line loses at most `log(3/2)/2` of its degree from `𝔤_{r,t'} ≥ 2/3 𝔤_{r,t}` to `𝔤_{r,t}`. -/
private theorem deg_cut_le {r : ℚ} (hr : 0 < r) {t t' : EN k} (h : TotLe (((2 / 3 : ℚ) : EN k) • gram r t) (gram r t'))
    {S : Submodule (EN k) (Fin 2 → EN k)} (hS : moduleRank ((plane hr t).intersection S) = 1) :
    (plane hr t').metric.degree ((plane hr t').intersection S) ≤
      (plane hr t).metric.degree ((plane hr t).intersection S) + Real.log (3 / 2) / 2 := by
  have fg := (plane hr t).fg_of_le ((plane hr t).intersection_le S)
  have sq_le (v : Place (EN k)) (x) : 2 / 3 * (plane hr t).metric.squaredNormAt v x ≤
      (plane hr t').metric.squaredNormAt v x := by
    rw [(plane_over hr t).squaredNormAt_eq, (plane_over hr t').squaredNormAt_eq, map_form, map_form]
    simpa [quad_apply, smul_mulVec] using quad_mono (smul_totLe_iff.1 h v) (atPlace v x)
  have same : (plane hr t').intersection S = (plane hr t).intersection S :=
    Submodule.ext fun _ => by simp only [HermitianLattice.mem_intersection, mem_plane]
  rw [same]
  calc _ ≤ ((plane hr t).metric.smul (fun _ => 2 / 3) fun _ => by norm_num).degree ((plane hr t).intersection S) := by
        refine Metric.deg_anti _ fg fun v x _ => ?_
        rw [Metric.squaredNormAt, Metric.squaredNormOver_smul_metric, ← Metric.squaredNormAt]
        exact sq_le v x
    _ = _ := by
        rw [Metric.deg_smul _ fg, hS, mean_const, ← inv_div 3 2, Real.log_inv]
        ring

namespace Calculus

variable (C : Calculus (EN k) ι ι' υ 𝒜 κ)

section
omit [Fintype υ] [Fintype 𝒜]

variable {C} in
omit [LinearOrder 𝒜] [OrderBot 𝒜] in
/-- C.4 (a) decides the test 2 (b), as the forms are symmetric. -/
theorem sampleTest_iff [Enumeration ι'] (symm : ∀ u, (C.lift₀ u).IsSymm) {Θ μ : ℚ} {d : Pair k ι} {ξ : ι → EN k} :
    Test.AbsPasses (C.lift₀ (d.circ ξ)) (((Θ * μ : ℚ) : EN k) • C.L'.T) ↔ C.SampleTest Θ μ d ξ :=
  Test.absPasses_iff (symm _) (C.L'.totPos.isSymm.smul _)

omit [DecidableEq ι] [DecidableEq ι'] in
variable {C} in
theorem Pure.smul {y} (h : C.Pure y) (a : EN k) : C.Pure (a • y) := fun α hα => by
  rw [map_smul, LinearMap.map_smul₂, mulVec_smul, mulVec_smul, h α hα, smul_zero, smul_zero]

omit [DecidableEq ι'] in
variable {C} in
/-- On a line it is enough to test one vector. -/
theorem LineTest.pure [Enumeration ι] {x J Y} (h : C.LineTest x J Y) (y) (hy : y ∈ J) : C.Pure y := by
  have line := h.finrank_eq
  obtain ⟨mem, ne⟩ := C.L.data.head_rows_written J fun zero =>
    zero_ne_one ((finrank_bot ..).symm.trans (zero ▸ line))
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 ((eq_span_singleton_of_mem_of_finrank_eq_one line mem ne).le hy)
  exact h.basis.smul z

end

variable {C} {P : Par} {μ : ℚ} {c : MForm (EN k) ι} {q G : Matrix ι ι (EN k)} {χ ξ : ι → EN k}

/-- Proof of Lemma 22.13 (c): `W` has rank `g` and `2 m deg W = 2 deg_T Y ≥ Ω`; `Y = (∧^g W)^{⊗ m}` is `cut_eq_flagLine`
(QL/P01/Descent/Rule). -/
theorem Valid.lineTest [Enumeration ι] (h : C.Valid) {x : ℚ} (hx : 0 < x) {J : Submodule (EN k) (ι → EN k)}
    (hJ : C.LineTest x J (C.L.intersection J)) :
    moduleRank (C.sub J).1 = C.g ∧ 2 * ((2 * C.j : ℕ) * C.U.metric.degree (C.sub J).1) =
      2 * C.L.metric.degree (C.L.intersection J) ∧ Real.log x ≤ 2 * C.L.metric.degree (C.L.intersection J) := by
  obtain ⟨y, h0, rfl⟩ := exists_eq_span_singleton hJ.finrank_eq
  have flag : C.IsFlag y := h.flag_of_pure y h0 (hJ.pure y (Submodule.mem_span_singleton_self y))
  obtain ⟨rank, degree⟩ := h.sub_spec y h0 flag
  exact ⟨rank, congrArg _ degree.symm, (Test.degGe_iff C.L.over (C.L.fg_of_le (C.L.intersection_le _)) hx).1 hJ.le_deg⟩

/-- The situation after part 1 of an improvement step. -/
structure After (C : Calculus (EN k) ι ι' υ 𝒜 κ) (P : Par) (μ : ℚ) (c : MForm (EN k) ι) (q : Matrix ι ι (EN k))
    (χ : ι → EN k) (G : Matrix ι ι (EN k)) : Prop where
  valid : C.Valid
  large : C.Large P.a₀ P.Θ
  root : Near μ √(P.Θ * expOmega P.Θ c)
  quadric : C.IsQuadric P.Θ μ q χ G

/-- The vector `z° = z - χ(z) u` of the proof of Lemma 22.12 (c). -/
private theorem exists_proj {P : Matrix ι ι ℝ} {χ : ι → ℝ} (hP : P.PosDef) (hχ : χ ≠ 0) (σ : ℝ) (z : ι → ℂ) :
    ∃ z', hermitianProduct (stretch P χ σ) z' ≤ hermitianProduct P z ∧
      ∀ ξ, ‖complexValue (circ P χ ξ) z‖ ^ 2 = ‖complexValue ξ z'‖ ^ 2 := by
  let π (x : ι → ℝ) := x - (χ ⬝ᵥ x) • axis P χ
  have key x : π x ⬝ᵥ stretch P χ σ *ᵥ π x ≤ x ⬝ᵥ P *ᵥ x :=
    (quad_proj hP hχ σ x).trans_le (sub_le_self _ (mul_nonneg (axisVal_pos hP hχ).le (sq_nonneg _)))
  refine ⟨fun i => ⟨π (fun i => (z i).re) i, π (fun i => (z i).im) i⟩, ?_, fun ξ => ?_⟩
  · rw [hermitianProduct_eq, hermitianProduct_eq]
    exact add_le_add (key _) (key _)
  · rw [normSq_complexValue, normSq_complexValue, circ_dot, circ_dot]

namespace After

variable (h : C.After P μ c q χ G)
include h

@[sign] theorem expOmega_pos : 0 < expOmega P.Θ c := by
  exact_mod_cast pos_of_mul_pos_right (Real.sqrt_pos.1 h.root.base_pos) h.large.pos.le

@[sign] private theorem μ_pos : 0 < μ := Rat.cast_pos.1 h.root.pos

private theorem big : 2 ^ 32 ≤ P.Θ := by exact_mod_cast h.large.two_pow_le

/-- Proof of Lemma 22.12 (a): there are real unit flag vectors; so `χ ≠ 0`. -/
private theorem ne_zero : χ ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := h.valid.exists_real (Classical.arbitrary _)
  have := h.quadric.le_abs _ x hx
  rw [map_zero, zero_dotProduct, abs_zero] at this
  exact this.not_gt (by positivity)

omit [Fintype ι] [DecidableEq ι] h in
private theorem map_Φ' (v : Place (EN k)) : (pairOf P.Θ q χ G).Φ'.map v = (2 ^ 7 * 2 ^ k : ℝ) • G.map v := by
  simp only [pairOf, Matrix.map_smul_ringHom, map_mul, map_pow, map_ofNat]

private theorem totPos : TotPos (pairOf P.Θ q χ G).Φ' := fun v => by
  rw [map_Φ']
  exact (h.quadric.trace.pos v).smul (by positivity)

private theorem herm_le {v : Place (EN k)} {p : ι → ℂ} (hp : p ∈ C.L.P v) :
    hermitianProduct ((pairOf P.Θ q χ G).Φ'.map v) p ≤ 2 ^ 7 * 2 ^ k * P.Θ * μ ^ 2 := by
  rw [map_Φ', hermitianProduct_smul, mul_assoc _ (P.Θ : ℝ)]
  gcongr
  exact_mod_cast h.quadric.trace.herm_le hp

/-- Proof of Lemma 22.12 (a), second assertion. -/
theorem sup_le (v : Place (EN k)) :
    supForm (C.L.P v) ((pairOf P.Θ q χ G).Φ'.map v) ≤ 2 ^ 7 * 2 ^ k * P.Θ * μ ^ 2 ∧
      v (pairOf P.Θ q χ G).uu ≤ 1 / (2 ^ k * (P.Θ ^ 11) ^ 2) := by
  refine ⟨supForm_le (by positivity) fun _ => h.herm_le, ?_⟩
  obtain ⟨x, hx⟩ := h.valid.exists_real v
  have least := axisVal_mul_le (h.totPos v) (mt (atPlace_eq_zero v).1 h.ne_zero) x
  have form_le : x ⬝ᵥ (pairOf P.Θ q χ G).Φ'.map v *ᵥ x ≤ 2 ^ 7 * 2 ^ k * P.Θ * μ ^ 2 :=
    (hermitianProduct_ofReal _ x).ge.trans (h.herm_le hx)
  have le_sq : (3 / 4 * (P.Θ ^ 12 * μ) : ℝ) ^ 2 ≤ (atPlace v χ ⬝ᵥ x) ^ 2 :=
    sq_abs (atPlace v χ ⬝ᵥ x) ▸ pow_le_pow_left₀ (by positivity) (h.quadric.le_abs v x hx) 2
  rw [Pair.uu, map_axisVal]
  calc _ ≤ x ⬝ᵥ (pairOf P.Θ q χ G).Φ'.map v *ᵥ x / (atPlace v χ ⬝ᵥ x) ^ 2 :=
        (le_div_iff₀ (lt_of_lt_of_le (by positivity) le_sq)).2 least
    _ ≤ 2 ^ 7 * 2 ^ k * P.Θ * μ ^ 2 / (3 / 4 * (P.Θ ^ 12 * μ)) ^ 2 := by gcongr
    _ = 16 / 9 * (2 ^ 7 * 2 ^ k * P.Θ * μ ^ 2) / (P.Θ ^ 12 * μ) ^ 2 := by logs
    _ = 16 / 9 * (2 ^ 7 * 2 ^ k) / (P.Θ * (P.Θ ^ 11) ^ 2) := by logs
    _ ≤ 1 / (2 ^ k * (P.Θ ^ 11) ^ 2) := by logs [h.large.field]

/-- Proof of Lemma 22.12 (a), first assertion. -/
theorem pair : (pairOf P.Θ q χ G).Valid C.L.toHermitianLattice where
  q_symm := h.quadric.symm
  q_val := h.quadric.val
  χ_mem := h.quadric.mem
  χ_ne := h.ne_zero
  one_le_kk := one_le_pow₀ P.one_le
  K_pos := h.quadric.pos
  r_pow := by exact_mod_cast P.pow.pow 11
  two_le_r := by logs [h.big, pairOf]
  Φ'_pos := h.totPos
  trace_le := by
    have := h.quadric.trace.sum_trace_le (c := 2 ^ 7) (by norm_num)
    rwa [finrank_EN, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at this
  uu_le v := (h.sup_le v).2.trans (by logs [P.one_le])

/-- Proof of Lemma 22.12 (c). -/
theorem pr_not_sampleTest : h.pair.law.prob {ξ | ¬C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ} ≤ 1 / 2 ^ 4 := by
  obtain ⟨Z, hZ, hp⟩ := h.valid.net.exists_points
  have hm := h.valid.net.one_le
  have tail : 2 ^ (2 * C.t) * Real.log (80 * 2 ^ k * C.nZ) * 2 ^ k * (2 ^ 7 * 2 ^ k) ≤ P.Θ := mod_cast h.large.tail
  have log_nonneg : 0 ≤ Real.log (80 * 2 ^ k * C.nZ) := by num
  choose z' herm_z' complexValue_z' using fun v : Place (EN k) =>
    exists_proj (h.totPos v) (mt (atPlace_eq_zero v).1 h.ne_zero) (v (2 ^ 8 * 2 ^ k))
  have points := pr_dualModLaw_points h.pair.sampler.1 h.pair.sampler.2.1 h.pair.Φ_pos h.pair.sampler.2.2 0 hm
    (fun v => (hZ v).2) z' (f := 80) (by norm_num)
  simp only [map_zero, sub_zero] at points
  refine (PMF.pr_mono _ fun ξ => mt fun small => ?_).trans (points.trans_eq (by norm_num))
  refine hp (P.Θ * μ / 2 ^ C.t) _ _ (by positivity) (by simp) fun v z hz => le_of_sq_le_sq ?_ (by positivity)
  have herm_le : hermitianProduct ((pairOf P.Θ q χ G).Φ.map v) (z' v z) ≤ 2 ^ 7 * 2 ^ k * P.Θ * μ ^ 2 :=
    (congrArg (hermitianProduct · _) (map_stretch v _ _ _)).trans_le ((herm_z' v z).trans (h.herm_le ((hZ v).1 hz)))
  rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul']
  calc _ = ‖complexValue (atPlace v ξ) (z' v z)‖ ^ 2 * 2 ^ (2 * C.t) := by
        rw [← complexValue_z']
        exact congrArg (‖complexValue · z‖ ^ 2 * _) (comp_circ v _ _ _)
    _ ≤ Real.log (80 * 2 ^ k * C.nZ) * 2 ^ k * (2 ^ 7 * 2 ^ k * P.Θ * μ ^ 2) * 2 ^ (2 * C.t) := by
        gcongr ?_ * _
        exact (small v z hz).trans (by gcongr)
    _ ≤ P.Θ * (P.Θ * μ ^ 2) := le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right tail (by positivity))
    _ = _ := by ring

/-- Proof of Lemma 22.13 (a), first assertion; the second one is `gram_roundParam`. -/
theorem supFun_circ_le (ht : C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ) (v : Place (EN k)) :
    supFun (C.L.P v) (atPlace v ((pairOf P.Θ q χ G).circ ξ)) ≤ (P.Θ * μ : ℚ) :=
  h.valid.supFun_le ht v

/-- Proof of Lemma 22.13 (b): `χ²/𝗄² ≤ 2/9 χ²/r ≤ 2/9 𝔤_ξ ∘ f`, as `2 r Θ² ≥ 9`. -/
private theorem chiSq_le (ξ : ι → EN k) :
    TotLe (chiSq P.Θ χ) (((2 / 9 : ℚ) : EN k) • (pairOf P.Θ q χ G).pull ξ ((pairOf P.Θ q χ G).g ξ)) := by
  have nine_le : 9 ≤ 2 * P.Θ ^ 11 * P.Θ ^ 2 := by logs [h.big]
  have coef_le : 1 / (P.Θ ^ 12) ^ 2 ≤ 2 / 9 * (1 / P.Θ ^ 11) := by num
  have psd {v : Place (EN k)} {y : ι → EN k} : ((sqf y).map v).PosSemidef := map_sqf v y ▸ posSemidef_sqf _
  refine smul_totLe_iff.2 fun v => ?_
  rw [Pair.pull_g, map_ratCast_smul, Matrix.map_add _ (map_add v), map_ratCast_smul,
    map_ratCast_smul, smul_add,
    smul_smul, smul_smul]
  exact le_add_of_nonneg_of_le (psd.smul (by have := h.pair.r_pos; positivity)).nonneg
    (smul_le_smul_of_nonneg_right (mod_cast coef_le) psd.nonneg)

/-- Proof of Lemma 22.13 (b), last display, for `a ≤ 3/2 a_0 Θ⁴` and `1 ≤ a_0 ≤ Θ`. -/
private theorem bound_le {a a₀ : ℚ} (one_le : 1 ≤ a₀) (le_Θ : a₀ ≤ P.Θ) (ha : a ≤ 3 / 2 * a₀ * P.Θ ^ 4) :
    3 * (P.Θ * μ ^ 2) + 3 * a * (3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2) ≤ c.s / P.Θ ^ 2 / 4 := by
  have Θ_le : P.Θ ≤ a₀ * P.Θ ^ 17 := by logs [P.one_le]
  calc _ ≤ 3 * (a₀ * P.Θ ^ 17 * μ ^ 2) + 3 * (3 / 2 * a₀ * P.Θ ^ 4) * (3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2) := by gcongr
    _ = 33 / 2 * (a₀ * P.Θ ^ 17 * μ ^ 2) := by ring
    _ ≤ 264 * (a₀ * P.Θ ^ 18 * expOmega P.Θ c) := by logs [(sq_mem_of_near h.root).2, h.μ_pos, h.big]
    _ ≤ P.Θ ^ 20 * expOmega P.Θ c / 4 := by logs [h.big, h.expOmega_pos]
    _ = _ := by rw [expOmega]; field_simp

/-- Proof of Lemma 22.13 (b): `r (Θ λ^{1/2})² + (5/4 I)²/r = 41/16 r Θ² λ ≤ Υ''`. -/
private theorem upsilon_le :
    P.Θ ^ 11 * (P.Θ * μ) ^ 2 + (5 / 4 * (P.Θ ^ 12 * μ)) ^ 2 / P.Θ ^ 11 ≤ 3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2 :=
  calc _ = 41 / 16 * (P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2) := by field_simp; norm_num
    _ ≤ _ := by logs [h.μ_pos, h.big]

private theorem supFun_χ_le (v : Place (EN k)) :
    supFun (C.L.P v) (atPlace v χ) ≤ (5 / 4 * (P.Θ ^ 12 * μ) : ℚ) := by
  push_cast
  exact h.quadric.sup_le v

/-- Proof of Lemma 22.13 (b): the hypotheses of Proposition 22.8 (a) that do not depend on the trial. -/
theorem given : 1 ≤ 3 / 2 * P.a₀ * P.Θ ^ 4 ∧
    (∀ v, supFun (C.L.P v) (atPlace v χ) ≤ (5 / 4 * (P.Θ ^ 12 * μ) : ℚ)) ∧
    P.Θ ^ 11 * (P.Θ * μ) ^ 2 + (5 / 4 * (P.Θ ^ 12 * μ)) ^ 2 / P.Θ ^ 11 ≤ 3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2 ∧
    C.L.TraceCond (fun v => (pairOf P.Θ q χ G).K.map v) G (P.Θ * μ ^ 2) :=
  ⟨by logs [h.large.one_le_a₀, P.one_le], h.supFun_χ_le, h.upsilon_le, h.quadric.trace⟩

/-- The proof of Lemma 22.13 (b), for every integral form between `2/9 𝔤_ξ` and `a 𝔤_ξ`. -/
theorem form_of_le (hξ : ξ ∈ dualModule C.L.carrierModule) (ht : C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ)
    {H : Matrix (Fin 2) (Fin 2) (EN k)} {t} (hH : (plane h.pair.r_pos t).IsIntegralForm H) {a a₀ : ℚ} (one_le : 1 ≤ a)
    (one_le₀ : 1 ≤ a₀) (le_Θ : a₀ ≤ P.Θ) (ha : a ≤ 3 / 2 * a₀ * P.Θ ^ 4)
    (lo : TotLe (((2 / 9 : ℚ) : EN k) • (pairOf P.Θ q χ G).g ξ) H)
    (hi : TotLe H ((a : EN k) • (pairOf P.Θ q χ G).g ξ)) {c' : MForm (EN k) ι}
    (hc : c' = (pairOf P.Θ q χ G).pullback ((pairOf P.Θ q χ G).circ ξ) ((pairOf P.Θ q χ G).pull ξ H) G (P.Θ * μ ^ 2) a
      (3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2)) :
    C.Between P.Θ (pairOf P.Θ q χ G) ξ H a ∧ C.L.IsMajorized c' ∧ 4 * c'.s ≤ c.s / P.Θ ^ 2 := by
  have hd := h.pair
  have low₀ := h.chiSq_le ξ
  set d := pairOf P.Θ q χ G
  have low : TotLe (chiSq P.Θ χ) (d.pull ξ H) :=
    low₀.trans (by simpa only [Pair.pull, Matrix.mul_smul, Matrix.smul_mul] using lo.pull (d.f ξ))
  have high : TotLe (d.pull ξ H) ((a : EN k) • d.pull ξ (d.g ξ)) := by
    simpa only [Pair.pull, Matrix.mul_smul, Matrix.smul_mul] using hi.pull (d.f ξ)
  have valued : C.L.HasIntegralValues (d.pull ξ H) := fun x hx y hy =>
    form_pull (d.f ξ) H x y ▸ hH.val _ (hd.f_mem hξ hx t) _ (hd.f_mem hξ hy t)
  have symm : (d.pull ξ H).IsSymm := hH.symm.conj _ᵀ
  subst hc
  refine ⟨⟨valued, symm, low, high⟩, ?_, (le_div_iff₀' four_pos).1 (h.bound_le one_le₀ le_Θ ha)⟩
  exact hd.pullback_form (by positivity) (by positivity) (h.supFun_circ_le ht) h.supFun_χ_le h.upsilon_le
    h.quadric.trace one_le valued symm low high

/-- Proof of Lemma 22.13 (b). -/
theorem form {ask} (hask : P.Approximates ask) (hξ : ξ ∈ dualModule C.L.carrierModule)
    (ht : C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ) {H : Matrix (Fin 2) (Fin 2) (EN k)}
    (hH : (ask ((pairOf P.Θ q χ G).t ξ)).IsForm P.a₀ H) :
    C.Between P.Θ (pairOf P.Θ q χ G) ξ H (3 / 2 * P.a₀ * P.Θ ^ 4) ∧
      C.L.IsMajorized (P.pullback μ (pairOf P.Θ q χ G) G ξ ((pairOf P.Θ q χ G).circ ξ) H) ∧
      4 * (P.pullback μ (pairOf P.Θ q χ G) G ξ ((pairOf P.Θ q χ G).circ ξ) H).s ≤ c.s / P.Θ ^ 2 := by
  have one_le : 1 ≤ P.a₀ := mod_cast h.large.one_le_a₀
  obtain ⟨t', e, lo, hi⟩ := hask ((pairOf P.Θ q χ G).t ξ)
  rw [e] at hH
  have lower : TotLe (((2 / 9 : ℚ) : EN k) • (pairOf P.Θ q χ G).g ξ) H := by
    have chain := (lo.smul (a := 1 / 3) (by norm_num)).trans hH.lower
    rwa [smul_smul, ← Rat.cast_mul, show (1 / 3 * (2 / 3) : ℚ) = 2 / 9 by norm_num] at chain
  have upper : TotLe H (((3 / 2 * P.a₀ * P.Θ ^ 4 : ℚ) : EN k) • (pairOf P.Θ q χ G).g ξ) := by
    have chain := hH.upper.trans (hi.smul (by change 0 ≤ _ * P.Θ ^ 4; positivity))
    rwa [smul_smul, ← Rat.cast_mul, mul_comm, ← mul_assoc] at chain
  exact h.form_of_le hξ ht hH.integral h.given.1 one_le (mod_cast h.large.a₀_le) le_rfl lower upper rfl

/-! ## The two cases (Lemma 22.14, Lemma 22.15): what holds of samples and answers -/

omit h in
/-- `e^{-2ϰ'} = 3/2 e^{-2ϰ}`. -/
private theorem exp_kappa' : Real.exp (-2 * kappa' P.Θ) = 3 / 2 / P.Θ ^ 4 := by logs [kappa']

/-- The display before Lemma 22.12: `𝗄'² = 2/9 r Θ⁴ = I² e^{2ϰ'}/Υ''`, for `I = r Θ λ^{1/2}` and `Υ'' = 3 r Θ² λ`. -/
theorem kk'_sq_eq : kk' P.Θ ^ 2 = 2 / 9 * P.Θ ^ 11 * P.Θ ^ 4 ∧
    kk' P.Θ ^ 2 = (P.Θ ^ 12 * μ) ^ 2 * Real.exp (2 * kappa' P.Θ) / (3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2) := by
  have sq_eq : kk' P.Θ ^ 2 = 2 / 9 * P.Θ ^ 11 * P.Θ ^ 4 := Real.sq_sqrt (by positivity)
  have exp_eq : Real.exp (2 * kappa' P.Θ) = 2 / 3 * P.Θ ^ 4 := by logs [exp_kappa' (P := P), h.large.pos]
  refine ⟨sq_eq, sq_eq.trans ?_⟩
  rw [exp_eq]
  field_simp [h.large.pos.ne', h.root.pos.ne']
  norm_num

/-- The text before Lemma 22.12: `ϰ' ≥ 0`, as `e^{2ϰ} = Θ⁴ ≥ 3/2`. -/
theorem kappa'_nonneg : 0 ≤ kappa' P.Θ := by
  have large : (3 / 2 : ℝ) ≤ P.Θ ^ 4 := by logs [h.large.two_pow_le]
  linarith only [Real.log_le_log (by norm_num) large, show kappa' P.Θ = _ - _ from rfl]

/-- The text before Lemma 22.12: `𝗄' ≤ 𝗄`, as `r = Θ¹¹`. -/
theorem kk'_mem : 0 < kk' P.Θ ∧ kk' P.Θ ≤ (pairOf P.Θ q χ G).kk := by
  have sq_le : (2 / 9 * P.Θ ^ 11 * P.Θ ^ 4 : ℝ) ≤ (P.Θ ^ 11 * P.Θ) ^ 2 := by logs [h.large.two_pow_le]
  exact ⟨Real.sqrt_pos.2 (by positivity [h.large.pos]),
    (Real.sqrt_le_left (by have := h.pair.one_le_kk; positivity)).2 (sq_le.trans_eq (by simp [pairOf, pow_succ]))⟩

/-- The metric `H' = q + 2 χ²/𝗄'²`. -/
@[expose] noncomputable def H' : Metric (EN k) ι := (h.pair.exists_metric h.kk'_mem.1 h.kk'_mem.2).choose

theorem H'_gram (v : Place (EN k)) : h.H'.gram v = q.map v + (2 / kk' P.Θ ^ 2) • sqf (atPlace v χ) :=
  (h.pair.exists_metric h.kk'_mem.1 h.kk'_mem.2).choose_spec v

/-- Proof of Lemma 22.14: `N^{1/2} r ς_0 ≤ 1 + O(N r^{1/2} Θ⁻²)`. -/
private theorem width_le : √(2 ^ k) * (P.Θ : ℝ) ^ 11 * (pairOf P.Θ q χ G).width (kk' P.Θ) ≤
    1 + 34 * (2 ^ k * √(P.Θ ^ 11) / P.Θ ^ 2) := by
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have hk := h.kk'_mem.1
  have first : √(2 ^ k) * (P.Θ : ℝ) ^ 11 * √(⨆ v : Place (EN k), v (pairOf P.Θ q χ G).uu) ≤ 1 := by
    rw [mul_right_comm, ← Real.sqrt_mul hN.le, ← le_div_iff₀ (by positivity), Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_left (ciSup_le fun v => (h.sup_le v).2) hN.le).trans_eq ?_
    field_simp
  have second : √(2 ^ k) * (P.Θ : ℝ) ^ 11 * (2 ^ 4 * √(2 ^ k) / kk' P.Θ) ≤ 34 * (2 ^ k * √(P.Θ ^ 11) / P.Θ ^ 2) := by
    logs [h.kk'_sq_eq.1, h.large.pos]
  have root : √(2 ^ 8 * 2 ^ k / kk' P.Θ ^ 2) = 2 ^ 4 * √(2 ^ k) / kk' P.Θ := by logs
  refine le_trans ?_ (add_le_add first second)
  rw [← mul_add, Pair.width, ← root]
  gcongr
  exact Crypto.sqrt_add_le ..

/-- Proof of Lemma 22.14: `e^{-2ϰ'} max {1, N^{1/2} r ς_0} = O(Θ⁻⁴ + N Θ^{-1/2})`. -/
private theorem exp_mul_max_le :
    Real.exp (-2 * kappa' P.Θ) * max 1 (√(2 ^ k) * (pairOf P.Θ q χ G).r * (pairOf P.Θ q χ G).width (kk' P.Θ)) ≤
      51 * (1 / P.Θ ^ 4 + 2 ^ k / √P.Θ) := by
  have h0 := h.large.pos
  have max_le : max 1 (√(2 ^ k) * (pairOf P.Θ q χ G).r * (pairOf P.Θ q χ G).width (kk' P.Θ)) ≤
      1 + 34 * (2 ^ k * √(P.Θ ^ 11) / P.Θ ^ 2 : ℝ) :=
    max_le (le_add_of_nonneg_right (by positivity)) (by simpa [pairOf] using h.width_le)
  calc _ ≤ 3 / 2 / P.Θ ^ 4 * (1 + 34 * (2 ^ k * √(P.Θ ^ 11) / P.Θ ^ 2) : ℝ) := by rw [exp_kappa' (P := P)]; gcongr
    _ = 3 / 2 * (1 / P.Θ ^ 4) + 51 * (2 ^ k / √P.Θ) := by
        rw [mul_add]
        congr 1 <;> logs
    _ ≤ _ := by linarith [show (0 : ℝ) < 1 / P.Θ ^ 4 by positivity]

/-- Proof of Lemma 22.14: a line of degree at least `ϰ'` exists with probability at most `1/8`. -/
theorem pr_hasLine (hn : ∀ Y : C.L.Saturated, moduleRank Y.1 = 1 → h.H'.degree Y.1 ≤ 0) :
    h.pair.law.prob {ξ | h.pair.HasLine (kappa' P.Θ) ξ} ≤ 1 / 8 := by
  refine (h.pair.count ⟨h.kk'_mem.1, h.kk'_mem.2, h.H'_gram, hn⟩ h.kappa'_nonneg).trans ?_
  have big := h.large.two_pow_le
  have first : 1 / (P.Θ : ℝ) ^ 4 ≤ 1 / 2 ^ 32 := by logs
  have second : 2 ^ k / √P.Θ ≤ 1 / 2 ^ 16 := by logs [h.large.field]
  have base_le : 68 * Real.exp (-2 * kappa' P.Θ) *
      max 1 (√(2 ^ k) * (pairOf P.Θ q χ G).r * (pairOf P.Θ q χ G).width (kk' P.Θ)) ≤ 1 / 8 := by
    linarith [h.exp_mul_max_le]
  exact (pow_le_of_le_one (by positivity) (by linarith) (by positivity)).trans base_le

/-- A line that passes the test 2 (c) has degree greater than `ϰ'` with respect to `𝔤_ξ`. -/
theorem kappa'_lt {ask} (hask : P.Approximates ask) {S : Submodule (EN k) (Fin 2 → EN k)}
    (hS : (ask ((pairOf P.Θ q χ G).t ξ)).IsLine S) :
    moduleRank ((h.pair.plane ξ).saturatedCut S).1 = 1 ∧
      kappa' P.Θ < (h.pair.plane ξ).metric.degree ((h.pair.plane ξ).saturatedCut S).1 := by
  obtain ⟨t', e, lo, -⟩ := hask ((pairOf P.Θ q χ G).t ξ)
  rw [e] at hS
  have hr : moduleRank ((h.pair.plane ξ).saturatedCut S).1 = 1 :=
    (HermitianLattice.rk_intersection _ fun x _ => HermitianLattice.mem_span _ x).trans hS.finrank_eq
  have kappa_lt : Real.log (P.Θ ^ 4) / 2 <
      (h.pair.plane ξ).metric.degree ((h.pair.plane ξ).saturatedCut S).1 + Real.log (3 / 2) / 2 :=
    mod_cast hS.lt_deg.trans_le (deg_cut_le h.pair.r_pos lo hr)
  exact ⟨hr, sub_lt_iff_lt_add.2 kappa_lt⟩

private theorem H'_sqAt (v : Place (EN k)) (x : ι → EN k) :
    h.H'.squaredNormAt v x = v (x ⬝ᵥ q *ᵥ x) + 2 / kk' P.Θ ^ 2 * v (χ ⬝ᵥ x) ^ 2 := by
  rw [Metric.squaredNormAt_real, h.H'_gram, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, bil_sqf, map_form,
    sq (v _), map_dotProduct, smul_eq_mul]

/-- The text before Lemma 22.12: `H' ≥ K`, as `𝗄' ≤ 𝗄`. -/
theorem K_le_H' (v : Place (EN k)) : (pairOf P.Θ q χ G).K.map v ≤ h.H'.gram v := by
  obtain ⟨pos, le⟩ := h.kk'_mem
  exact h.H'_gram v ▸ Pair.K_le _ (by gcongr; exact one_le_two) v

private theorem sqAt_le_H' (v : Place (EN k)) (x : ι → EN k) :
    (Metric.ofE _ h.quadric.pos).squaredNormAt v x ≤ h.H'.squaredNormAt v x := by
  rw [(Metric.over_ofE _ _).squaredNormAt_eq, map_form, Metric.squaredNormAt_real]
  exact quad_mono (h.K_le_H' v) _

/-- Proof of Lemma 22.15 (1): `2 χ² ≥ I² T` and `H' = 2 χ²/𝗄'² ≥ (I/𝗄')² T` at a flag vector. -/
private theorem le_H'_sqAt {y : ι → EN k} (h0 : y ≠ 0) (flag : C.IsFlag y) (v : Place (EN k)) :
    (P.Θ ^ 12 * μ) ^ 2 / kk' P.Θ ^ 2 * C.L.metric.squaredNormAt v y ≤ h.H'.squaredNormAt v y := by
  obtain ⟨b, -, hb⟩ := h.valid.exists_smul_mem h0 flag v
  have unit : b * (b * C.L.metric.squaredNormAt v y) = 1 := by
    simpa only [quad_apply, ← C.L.over v, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Metric.squaredNormAt_real] using (hermitianProduct_ofReal _ (b • atPlace v y)).symm.trans (C.L.unit v _ hb)
  have le_sq : (3 / 4 * (P.Θ ^ 12 * μ) : ℝ) ^ 2 ≤ (b * v (χ ⬝ᵥ y)) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (h.quadric.le_abs v (b • atPlace v y) hb) 2
    rwa [sq_abs, dotProduct_smul, ← map_dotProduct, smul_eq_mul] at this
  have T_nonneg := C.L.metric.squaredNormAt_nonneg v y
  have le_two_mul : (P.Θ ^ 12 * μ) ^ 2 * C.L.metric.squaredNormAt v y ≤ 2 * v (χ ⬝ᵥ y) ^ 2 :=
    calc _ = 16 / 9 * ((3 / 4 * (P.Θ ^ 12 * μ) : ℝ) ^ 2 * C.L.metric.squaredNormAt v y) := by ring
      _ ≤ 2 * ((b * v (χ ⬝ᵥ y)) ^ 2 * C.L.metric.squaredNormAt v y) := by gcongr; norm_num
      _ = _ := by linear_combination 2 * v (χ ⬝ᵥ y) ^ 2 * unit
  rw [h.H'_sqAt, h.quadric.flag y flag, map_zero, zero_add, div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr ?_ / _

/-- Proof of Lemma 22.15 (1): `Υ'' e^{-2ϰ'} = 9/2 r Θ⁻² λ ≥ e^Ω`. -/
private theorem expOmega_le :
    (expOmega P.Θ c : ℝ) ≤ 3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2 * Real.exp (-2 * kappa' P.Θ) := by
  calc (expOmega P.Θ c : ℝ) ≤ 9 / 2 * P.Θ ^ 11 / P.Θ ^ 2 * μ ^ 2 := by logs [(sq_mem_of_near h.root).1, P.one_le]
    _ = _ := by logs [exp_kappa' (P := P), h.large.pos]

variable {y : ι → EN k} (h0 : y ≠ 0) (hy : 0 < h.H'.degree (C.L.line y).1)
include h0 hy

/-- Proof of Lemma 22.15 (1), with `Υ'' = 3 r Θ² λ`. -/
theorem pure : C.Pure y ∧
    Real.log (3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2 * Real.exp (-2 * kappa' P.Θ)) < 2 * C.L.metric.degree (C.L.line y).1 ∧
    Real.log (expOmega P.Θ c) ≤ Real.log (3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2 * Real.exp (-2 * kappa' P.Θ)) := by
  have hk := h.kk'_mem.1
  have fg := C.L.fg_of_le (C.L.line y).2.le
  have pure : C.Pure y := h.quadric.lines y h0 (hy.trans_le (Metric.deg_anti _ fg fun v x _ => h.sqAt_le_H' v x))
  have factor : 3 * (P.Θ : ℝ) ^ 11 * P.Θ ^ 2 * μ ^ 2 * Real.exp (-2 * kappa' P.Θ) =
      (P.Θ ^ 12 * μ) ^ 2 / kk' P.Θ ^ 2 := by logs [h.kk'_sq_eq.2, h.root.pos, h.large.pos]
  have deg_le : h.H'.degree (C.L.line y).1 ≤
      C.L.metric.degree (C.L.line y).1 - Real.log (3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2 * Real.exp (-2 * kappa' P.Θ)) / 2 :=
    calc _ ≤ (C.L.metric.smul (fun _ => (P.Θ ^ 12 * μ) ^ 2 / kk' P.Θ ^ 2) fun _ => by positivity).degree
          (C.L.line y).1 := by
          refine Metric.deg_anti _ fg fun v x hx => ?_
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx.2
          simp only [Metric.squaredNormAt, map_smulₛₗ, Metric.squaredNormOver_smul, Metric.squaredNormOver_smul_metric]
          gcongr _ * ?_
          exact h.le_H'_sqAt h0 (h.valid.flag_of_pure y h0 pure) v
      _ = _ := by
          rw [Metric.deg_smul _ fg, C.L.rk_line (HermitianLattice.mem_span _ y) h0, mean_const, ← factor, Nat.cast_one,
            one_mul]
  exact ⟨pure, by linarith [hy.trans_le deg_le], Real.log_le_log (mod_cast h.expOmega_pos) h.expOmega_le⟩

/-- Proof of Lemma 22.15 (2): `f(Y_0)` lies in every line of degree greater than `ϰ'` for `𝔤_ξ`. -/
theorem map_line_le (hξ : ξ ∈ dualModule C.L.carrierModule) (ht : C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ)
    {ℓ : (h.pair.plane ξ).Saturated} (hr : moduleRank ℓ.1 = 1) (hl : kappa' P.Θ < (h.pair.plane ξ).metric.degree ℓ.1) :
    imageUnder ((pairOf P.Θ q χ G).f ξ) (C.L.line y).1 ≤ ℓ.1 := by
  obtain ⟨hp, hd, -⟩ := h.pure h0 hy
  have lt_add : Real.log (3 * P.Θ ^ 11 * P.Θ ^ 2 * μ ^ 2 : ℚ) / 2 <
      C.L.metric.degree (C.L.line y).1 + (h.pair.plane ξ).metric.degree ℓ.1 := by
    rw [Real.log_mul (by positivity [h.large.pos, h.root.pos]) (Real.exp_ne_zero _), Real.log_exp] at hd
    push_cast
    linarith
  by_contra hn
  have add_le := h.pair.pullback_line hξ (by positivity) (by positivity) (h.supFun_circ_le ht) h.supFun_χ_le
    h.upsilon_le (C.L.rk_line (HermitianLattice.mem_span _ y) h0)
      (h.valid.spannedByReal h0 (h.valid.flag_of_pure y h0 hp)) hr hn
  exact lt_add.not_ge add_le

/-- Proof of Lemma 22.15 (2): `f(Y_0)` lies in every line `ℓ` of 2 (e), that is, `(ξ - z_ℓ χ)(y_0) = 0`. -/
theorem mem_line {ask} (hask : P.Approximates ask) (hξ : ξ ∈ dualModule C.L.carrierModule)
    (ht : C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ) {S : Submodule (EN k) (Fin 2 → EN k)}
    (hS : (ask ((pairOf P.Θ q χ G).t ξ)).IsLine S) :
    (pairOf P.Θ q χ G).f ξ *ᵥ y ∈ S ∧ (ξ - slope S • χ) ⬝ᵥ y = 0 := by
  have hm := h.map_line_le h0 hy hξ ht (h.kappa'_lt hask hS).1 (h.kappa'_lt hask hS).2
  obtain ⟨t', e, -⟩ := hask ((pairOf P.Θ q χ G).t ξ)
  rw [e] at hS
  obtain ⟨d, hd0, hdy⟩ := exists_nsmul_mem (C.L.mem_span y)
  have hy : (pairOf P.Θ q χ G).f ξ *ᵥ y ∈ S := by
    rw [← S.smul_mem_iff (Nat.cast_ne_zero.2 hd0 : (d : EN k) ≠ 0), ← mulVec_smul]
    exact (hm ⟨_, ⟨hdy, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)⟩, rfl⟩).2
  exact ⟨hy, (pairOf P.Θ q χ G).f_mem_span_iff.1 ((span_slope (one_le_pow₀ P.one_le) hS).le hy)⟩

/-- Proof of Lemma 22.15 (2): if `y_0 ∈ J` and `dim J ≤ 1`, the tests of 2 (e) are passed. -/
theorem lineTest [Enumeration ι] {J : Submodule (EN k) (ι → EN k)} (hJ : y ∈ J) (h1 : finrank (EN k) J ≤ 1) :
    C.LineTest (expOmega P.Θ c) J (C.L.intersection J) := by
  obtain rfl : .span (EN k) {y} = J := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 hJ) (h1.trans (finrank_span_singleton h0).ge)
  obtain ⟨hp, lt_deg, le_log⟩ := h.pure h0 hy
  obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 (C.L.data.head_rows_written (.span _ {y}) (by simpa using h0)).1
  exact ⟨finrank_span_singleton h0, (Test.degGe_iff C.L.over (C.L.fg_of_le (C.L.intersection_le _)) h.expOmega_pos).2
    (le_log.trans lt_deg.le), e ▸ hp.smul a⟩

end Calculus.After

omit [DecidableEq ι] in
/-- Proof of Lemma 22.15 (3): a vector `0 ≠ e ∈ Γ_E ∩ J`; if `ξ(e) ≠ 0`, the dimension of `J` decreases. -/
theorem Pair.exists_finrank_cut_lt (d : Pair k ι) {J : Submodule (EN k) (ι → EN k)} (hJ : 2 ≤ finrank (EN k) J) :
    ∃ e, e ≠ 0 ∧ d.χ ⬝ᵥ e = 0 ∧ ∀ ξ z, ξ ⬝ᵥ e ≠ 0 → finrank (EN k) (d.cut J ξ z) < finrank (EN k) J := by
  obtain ⟨e, he, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (dotProductBilin (EN k) (EN k) d.χ).domRestrict J) (by rw [finrank_self]; exact hJ))
  have he : d.χ ⬝ᵥ e = 0 := he
  refine ⟨e, fun h => h0 (Subtype.ext h), he, fun ξ z hξ => Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge inf_le_left fun h => hξ ?_)⟩
  simpa [he] using (Pair.mem_cut.1 (h e.2)).2

end QL.Descent
