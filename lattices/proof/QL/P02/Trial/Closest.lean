/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Trial.Pass
import QL.Num.Logs.Basic
import QL.Algo.Problems.Det
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
public import QL.P02.Cut.Proof
import QL.Num.Field.Grid
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Theorem 8.3: approximate CVP from trials. The dimension of the target is `k = n - 1`. -/

public section

open scoped ENNReal

namespace QL.P02

open Euclid InnerProductSpace Real Submodule Matrix Alg

attribute [local instance] Ties.upward

variable {k : ℕ}

/-- The least power of two `r̂` with `r̂ ≥ ‖v₀ - t‖`. -/
@[expose]
noncomputable def embedRadius (B : List (QVec k)) (t : QVec k) : ℚ := 2 ^ Int.clog 4 (normSq (nearest (lll B) t - t))

/-- The number `d = 2^(2 - j) r̂`. -/
@[expose] noncomputable def embedScale (B : List (QVec k)) (t : QVec k) (j : ℕ) : ℚ := 4 * embedRadius B t / 2 ^ j

/-- The runs and the output, for `t ∉ L₀`. -/
@[expose] noncomputable def embedRuns (B : List (QVec k)) (t : QVec k) : Alg (subSig (k + 1)) (QVec k) :=
  (mapA (List.range (k + 4)) (embedRun B t (embedRadius B t))).bind fun S =>
    Alg.step [8, 3, 6] ((Common.closest t (nearest (lll B) t :: S.flatten)).getD t)

/-- What holds of the runs and is kept by a computation before them holds of the algorithm. -/
theorem closestSub_cases {B : List (QVec k)} {t : QVec k} {Φ : Alg (subSig (k + 1)) (QVec k) → Prop} (hB : Indep B)
    (mem : t ∈ listSpan ℤ B → Φ (Alg.step [8, 3, 2] t)) (runs : t ∉ listSpan ℤ B → Φ (embedRuns B t))
    (computed : ∀ {α : Type} {u : Alg noInterface α} {a k}, u.Out ⊤ a → Φ (k a) → Φ ((compute u).bind k))
    (step : ∀ {α : Type} [Enc α] l (a : α) k, Φ (k a) → Φ ((Alg.step l a).bind k)) : Φ (closestSub B t) := by
  refine step _ _ _ ?_
  split_ifs with inside
  · exact mem (by simpa using inside)
  · exact computed hB.out_lllList (computed (out_nearestText.2 rfl) (step _ _ _ (runs (by simpa using inside))))

/-- Proof of Theorem 8.3: `J` is polynomially bounded. -/
theorem closestJ_le {n : ℕ} {b P κ K η : ℚ} (hn : 1 ≤ n) (hκ : 0 < κ) (hK : 0 ≤ K) : closestJ n b P κ K η ≤
    14 * phaseC * n ^ 6 * ⌈K⌉₊ ^ 2 * ⌈κ⁻¹⌉₊ ^ 2 + stepC * (4 * ⌈b * P * η⌉₊ + 13 * n) * ⌈κ⁻¹⌉₊ := by
  have hl : (trialL n : ℚ) ≤ 13 * n := by exact_mod_cast trialL_le hn
  refine max_le ((trialJ_le hn hκ hK).trans le_self_add) (le_add_left (Nat.ceil_le.2 ?_))
  rw [div_eq_mul_inv, mul_assoc 4, mul_assoc 4]
  push_cast
  gcongr <;> exact Nat.le_ceil _

/-! ## The embedding lattice -/

/-- `x ↦ (x, 0)` -/
@[expose] def pad (k : ℕ) : QVec k →ₗ[ℚ] QVec (k + 1) where
  toFun x := Fin.snoc x 0
  map_add' x y := funext fun i => by induction i using Fin.lastCases <;> simp
  map_smul' c x := funext fun i => by induction i using Fin.lastCases <;> simp

@[simp] theorem pad_last (x : QVec k) : pad k x (.last k) = 0 := by simp [pad]
@[simp] theorem pad_castSucc (x : QVec k) (i) : pad k x (.castSucc i) = x i := by simp [pad]

theorem mem_spanZ_embed {B : List (QVec k)} {t : QVec k} {d : ℚ} {y : QVec (k + 1)} :
    y ∈ listSpan ℤ (embed B t d) ↔ ∃ z : ℤ, y (.last k) = z * (d / 2) ∧ Fin.init y - z • t ∈ listSpan ℤ B := by
  have gens : {y | y ∈ embed B t d} = insert (Fin.snoc t (d / 2)) ((pad k).restrictScalars ℤ '' {x | x ∈ B}) := by
    ext
    simp [embed, pad, or_comm]
  rw [listSpan, gens, mem_span_insert', span_image]
  refine ⟨fun ⟨z, x, hx, e⟩ => ⟨-z, ?_, ?_⟩, fun ⟨z, last, init⟩ => ⟨-z, _, init, funext fun i => ?_⟩⟩
  · simpa [add_eq_zero_iff_eq_neg] using (congrFun e (.last k)).symm
  · have init : Fin.init y - -z • t = x := funext fun i => by simpa [Fin.init] using (congrFun e i.castSucc).symm
    exact init ▸ hx
  · induction i using Fin.lastCases <;> simp [last, Fin.init, sub_eq_add_neg]

theorem Indep.embed {B : List (QVec k)} (h : Indep B) (t : QVec k) {d : ℚ} (hd : d ≠ 0) : Indep (embed B t d) := by
  have inj : LinearMap.ker (pad k) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun x hx => funext fun i => by simpa using congrFun hx (.castSucc i)
  have last_zero : listSpan ℚ (B.map (pad k)) ≤ LinearMap.ker (LinearMap.proj (.last k)) := span_le.2 fun y hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    simp
  refine indep_concat.2 ⟨?_, fun mem => hd (by simpa using last_zero mem)⟩
  exact List.ofFn_getElem_eq_map .. ▸ indep_ofFn.2 ((indep_iff_rat.1 h).map' (pad k) inj :)

theorem normSq_succ (y : QVec (k + 1)) : normSq y = normSq (Fin.init y) + y (.last k) ^ 2 := by
  simp [normSq, dotProduct, Fin.sum_univ_castSucc, Fin.init, sq]

theorem mem_candidates {B : List (QVec k)} {t x : QVec k} {d : ℚ} {S : List (QVec (k + 1))} : x ∈ candidates B t d S ↔
    x ∈ listSpan ℤ B ∧ ∃ u ∈ S, ∃ u' ∈ S, (u - u') (.last k) = d / 2 ∧ t - Fin.init (u - u') = x := by
  simp only [candidates, List.mem_filterMap, List.mem_flatMap, List.mem_map, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨u, hu, u', hu', rfl⟩, ⟨last, mem⟩, rfl⟩
    exact ⟨mem, u, hu, u', hu', last, rfl⟩
  · rintro ⟨mem, u, hu, u', hu', last, rfl⟩
    exact ⟨_, ⟨u, hu, u', hu', rfl⟩, ⟨last, mem⟩, rfl⟩

theorem nearest_mem (B : List (QVec k)) (t : QVec k) : nearest B t ∈ listSpan ℤ B := by
  rw [nearest_eq, vecMul_eq_sum]
  refine sum_mem fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact smul_mem _ _ (subset_span (List.getElem_mem _))

/-- A closest lattice point. -/
theorem exists_closest {B : List (QVec k)} (h : Indep B) (t : QVec k) :
    ∃ x₀ ∈ listSpan ℤ B, ∀ x ∈ latL B, ‖toSpace x₀ - toSpace t‖ ≤ ‖x - toSpace t‖ := by
  obtain ⟨v, hv, e⟩ := Euclid.exists_closest h.isBasis.isLat (toSpace t)
  obtain ⟨x, hx, rfl⟩ := exists_of_mem_latL hv
  exact ⟨x, hx, fun y hy => e.trans_le (distanceTo_le hy _)⟩

theorem embedScale_pos (B : List (QVec k)) (t : QVec k) (j : ℕ) : 0 < embedScale B t j := by
  unfold embedScale embedRadius
  positivity

/-- The step "The choice of `d`": `r ≤ r̂ < 2^(n/2 + 1) r` for the distance `r` to the lattice; so one of the numbers
`d` satisfies `1.2 r ≤ d < 2.4 r`. -/
private theorem exists_embedScale {B : List (QVec k)} {t x₀ : QVec k} (hB : Indep B) (len : B.length = k)
    (ht : t ∉ listSpan ℤ B) (hx : x₀ ∈ listSpan ℤ B) (min : ∀ x ∈ latL B, ‖toSpace x₀ - toSpace t‖ ≤ ‖x - toSpace t‖) :
    ∃ j < k + 4, 1.2 * ‖toSpace x₀ - toSpace t‖ ≤ embedScale B t j ∧
      embedScale B t j < 2.4 * ‖toSpace x₀ - toSpace t‖ := by
  obtain ⟨indep, lat, length, red, -⟩ := hB.lll
  have top : spanL (lll B) = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [finrank_span_eq_card indep, length, len])
  have near := indep.isNearest (t := t) (mem_spanQ.2 (top ▸ trivial))
  have hr : 0 < ‖toSpace x₀ - toSpace t‖ :=
    norm_sub_pos_iff.2 fun e => ht (toSpace_injective e ▸ hx)
  have lower : ‖toSpace x₀ - toSpace t‖ ≤ ‖toSpace (nearest (lll B) t - t)‖ := by
    rw [map_sub toSpace]
    exact min _ (lat.le near.1)
  have upper : ‖toSpace (nearest (lll B) t - t)‖ ≤ √2 ^ k * ‖toSpace x₀ - toSpace t‖ := by
    have babai := near.norm_sub_le indep red _ (show _ ∈ latL (lll B) from lat ▸ mem_spanZ.1 hx)
    rwa [norm_sub_rev, norm_sub_rev (toSpace t), length, len, ← map_sub toSpace] at babai
  obtain ⟨le_R, R_lt⟩ := Int.two_zpow_clog_bounds (hr.trans_le lower) (norm_vecR_sq _)
  generalize ‖toSpace x₀ - toSpace t‖ = r at *
  have le_radius : r ≤ embedRadius B t := lower.trans le_R
  have radius_lt : embedRadius B t < 2 * √2 ^ (k + 1) * r :=
    calc _ < 2 * ‖toSpace (nearest (lll B) t - t)‖ := R_lt
      _ ≤ 2 * (√2 ^ k * r) := by gcongr
      _ ≤ 2 * √2 ^ (k + 1) * r := by
          rw [mul_assoc]
          gcongr
          exacts [one_le_sqrt.2 one_le_two, k.le_succ]
  have last : (4 * embedRadius B t : ℝ) < 2 ^ (k + 3 + 1) * (1.2 * r) :=
    calc _ < 4 * (2 * √2 ^ (k + 1) * r) := by gcongr
      _ ≤ 4 * (2 * 2 ^ (k + 1) * (1.2 * r)) := by
          gcongr 4 * (2 * ?_ * ?_)
          exacts [sqrt_two_pow_le le_rfl, by linarith]
      _ = _ := by ring
  obtain ⟨j, hj, large, small⟩ := exists_div_pow_mem_Ico two_pos (by linarith) last
  unfold embedScale
  exact ⟨j, by omega, mod_cast large, mod_cast small.trans_eq (by ring)⟩

/-! ## One run -/

/-- The vector `f` of the step "The last coordinate". -/
private theorem exists_last {A : QMat (k + 1)} (hA : ∀ y, ‖lin (matR A) y‖ ≤ ‖y‖) (W : Submodule ℝ (Vec (Fin (k + 1))))
    {c : ℝ} (hc : 0 ≤ c) : ∃ f ∈ W, ‖f‖ ≤ c ∧ ∀ y ∈ W, ⟪f, y⟫_ℝ = c * lin (matR A) y (.last k) := by
  let g : Vec (Fin (k + 1)) := WithLp.toLp 2 fun j => c * matR A (.last k) j
  have inner_eq (y) (hy : y ∈ W) : ⟪W.starProjection g, y⟫_ℝ = c * lin (matR A) y (.last k) := by
    rw [inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hy]
    simp [g, PiLp.inner_apply, act_coord, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have mem := W.starProjection_apply_mem g
  generalize W.starProjection g = f at inner_eq mem
  refine ⟨f, mem, le_of_mul_self_le_mul hc ?_, inner_eq⟩
  calc ‖f‖ * ‖f‖ = c * lin (matR A) f (.last k) := by rw [← inner_eq f mem, real_inner_self_eq_norm_mul_norm]
    _ ≤ c * ‖lin (matR A) f‖ := by
        gcongr
        exact (le_abs_self _).trans (PiLp.norm_apply_le (lin (matR A) f) (Fin.last k))
    _ ≤ c * ‖f‖ := by gcongr; exact hA f

variable {ε : ℝ} {b P κ K η d : ℚ} {B : List (QVec k)} {t : QVec k}

section
variable {A : QMat (k + 1)} {C : List (QVec (k + 1))} (inv : CutInv (embed B t d) A C) (hd : 0 < d)
include inv

private theorem CutInv.inv_mem {y} (hy : y ∈ latL C) : lin (matR A⁻¹) y ∈ latL (embed B t d) :=
  inv.isSat_map_inv.le (inv.map_inv.2.ge ⟨y, hy, rfl⟩)

include hd

/-- The last coordinate of `A⁻¹ y`, in units of `d / 2`, is `⟨f, y⟩` for a vector `f` of the dual lattice. -/
private theorem exists_dual_last : ∃ f ∈ dual (latL C), ‖f‖ ≤ 2 / d ∧
    ∀ y ∈ latL C, ⟪f, y⟫_ℝ = 2 / d * lin (matR A⁻¹) y (.last k) := by
  obtain ⟨f, fm, fn, hf⟩ := exists_last inv.norm_inv_le (spanL C) (c := 2 / d) (by positivity)
  refine ⟨f, mem_dual.2 ⟨sp_latL C ▸ fm, fun y hy => ?_⟩, fn, fun y hy => hf y (mem_spanL_of_mem_latL hy)⟩
  obtain ⟨y', hy', e⟩ := exists_of_mem_latL (inv.inv_mem hy)
  obtain ⟨z, hz, -⟩ := mem_spanZ_embed.1 hy'
  refine ⟨z, (hf y (mem_spanL_of_mem_latL hy)).trans ?_⟩
  rw [show lin (matR A⁻¹) y = toSpace y' from e.symm, castPoint_apply, eq_ratCast, hz]
  push_cast
  field_simp

/-- Two vectors of the list whose last coordinates differ by `d / 2` give a candidate. -/
private theorem exists_candidate {S : List (QVec (k + 1))} {u u'} (hu : u ∈ S) (hu' : u' ∈ S)
    (mem : toSpace u - toSpace u' ∈ latL C)
    (e : 2 / d * lin (matR A⁻¹) (toSpace u - toSpace u') (.last k) = 1) :
    ∃ x ∈ candidates B t d (S.map (A⁻¹ *ᵥ ·)), ‖toSpace x - toSpace t‖ ≤ ‖toSpace u - toSpace u'‖ := by
  have ey : toSpace (A⁻¹ *ᵥ u - A⁻¹ *ᵥ u') = lin (matR A⁻¹) (toSpace u - toSpace u') := by
    rw [map_sub toSpace, vecR_mulVec, vecR_mulVec, map_sub]
  have last : (A⁻¹ *ᵥ u - A⁻¹ *ᵥ u') (.last k) = d / 2 := by
    rw [← ey, castPoint_apply, eq_ratCast] at e
    rw [← Rat.cast_inj (α := ℝ)]
    push_cast
    field_simp at e ⊢
    linarith
  obtain ⟨z, hz, init⟩ := mem_spanZ_embed.1 (mem_spanZ.2 (ey ▸ inv.inv_mem mem))
  obtain rfl : z = 1 := by
    rw [last] at hz
    exact_mod_cast (mul_eq_right₀ (by positivity)).1 hz.symm
  have cand : t - Fin.init (A⁻¹ *ᵥ u - A⁻¹ *ᵥ u') ∈ candidates B t d (S.map (A⁻¹ *ᵥ ·)) := mem_candidates.2
    ⟨by simpa using neg_mem init, _, List.mem_map_of_mem hu, _, List.mem_map_of_mem hu', last, rfl⟩
  refine ⟨_, cand, le_trans ?_ (ey ▸ inv.norm_inv_le _)⟩
  rw [← map_sub toSpace, sub_sub_cancel_left, map_neg toSpace, norm_neg, ← sq_le_sq₀ (norm_nonneg _)
    (norm_nonneg _), norm_vecR_sq,
    norm_vecR_sq, normSq_succ, Rat.cast_le]
  exact le_add_of_nonneg_right (sq_nonneg _)

end

/-- The vector `w = (t - x₀, d/2)` satisfies `‖w‖ ≤ d`; so it lies in the term at the scale `η d`. -/
private theorem snoc_mem_smoothTerm (hε : 0 < ε) (hε' : ε < 1) (hB : Indep B) (hd : 0 < d) {x₀ : QVec k}
    (hx : x₀ ∈ listSpan ℤ B) (le : 1.2 * ‖toSpace x₀ - toSpace t‖ ≤ d) :
    ‖toSpace (Fin.snoc (t - x₀) (d / 2) : QVec (k + 1))‖ ≤ d ∧
      toSpace (Fin.snoc (t - x₀) (d / 2)) ∈ smoothTerm ε (latL (embed B t d)) (integerSmoothing ε * d) := by
  have norm : ‖toSpace (Fin.snoc (t - x₀) (d / 2) : QVec (k + 1))‖ ≤ d := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_vecR_sq, normSq_succ, Rat.cast_add, ← norm_vecR_sq,
      Fin.init_snoc, Fin.snoc_last, map_sub toSpace, norm_sub_rev]
    push_cast
    have near : ‖toSpace x₀ - toSpace t‖ ≤ d / 1.2 := (le_div_iff₀' (by norm_num)).2 le
    calc _ ≤ (d / 1.2 : ℝ) ^ 2 + (d / 2) ^ 2 := by grw [near]
      _ = (1 / 1.2 ^ 2 + 1 / 4) * (d : ℝ) ^ 2 := by ring
      _ ≤ (d : ℝ) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  have mem : Fin.snoc (t - x₀) (d / 2) ∈ listSpan ℤ (embed B t d) := mem_spanZ_embed.2 ⟨1, by simp, by simpa using hx⟩
  exact ⟨norm, mem_smoothTerm hε hε' (hB.embed t hd.ne').isLat (by positivity) (mem_spanZ.1 mem) (by gcongr)⟩

/-- At a point of a run with correct answers: the dual vector `f` and a short lattice vector `v` with `⟨f, v⟩ = 1`. -/
private theorem exists_step_vectors (hn : 2 ≤ k + 1) (hε : 0 < ε) (hε' : ε < 1) (hB : Indep B) (hd : 0 < d)
    {x₀ : QVec k} (hx : x₀ ∈ listSpan ℤ B) (le : 1.2 * ‖toSpace x₀ - toSpace t‖ ≤ d) {γ A C}
    (point : CutPoint dil unchanged (correctAns ε γ) (embed B t d) d A C) :
    ∃ f ∈ dual (latL C), ‖f‖ ≤ 2 / d ∧ (∀ y ∈ latL C, ⟪f, y⟫_ℝ = 2 / d * lin (matR A⁻¹) y (.last k)) ∧
      ∃ v ∈ latL C, ‖v‖ ≤ 1.2 * d ∧ ⟪f, v⟫_ℝ = 1 := by
  have hE : Indep (embed B t d) := hB.embed t hd.ne'
  have inv : CutInv (embed B t d) A C := (variant_dil hn).point hd hE trivial point
  obtain ⟨short, mem⟩ := snoc_mem_smoothTerm hε hε' hB hd hx le
  obtain ⟨B₁, j, reach, at_point⟩ := point
  obtain ⟨kept, norm⟩ := (cut_spec hn hε hε' hE hd).keep A C
    ⟨B₁, j, .mono (fun _ _ o => o.mono fun _ _ h => ⟨_, h⟩) _ _ reach, at_point⟩
  obtain ⟨f, hf, fn, last⟩ := exists_dual_last inv hd
  obtain ⟨v, hv, ev⟩ := inv.map_inv.2.le (kept mem)
  replace ev : lin (matR A⁻¹) v = _ := ev
  refine ⟨f, hf, fn, last, v, hv, ?_, ?_⟩
  · rw [← act_act_inv inv.isUnit v, ev]
    exact (norm _ (subset_span mem)).trans (by gcongr)
  · rw [last v hv, ev]
    simp [hd.ne']

variable (hp : TrialParams (k + 1) ε b P κ K) (hη : integerSmoothing ε ≤ η)
include hp hη

section
variable (hη' : η ≤ 2 * integerSmoothing ε) {L : Laws (trialSig (k + 1))} {J : ℕ} {l : ℝ}
  (hJ : stepC * (4 * b * P * η + l) / κ ≤ J) (form : ∀ q, TrialPair b q.1 q.2 → ∀ x, L.ans q x → trialAns b q x)
  (h : ∀ B s, TrialPair b B s → PhaseBound ε P κ l J L B s ∧ StepBound ε b P κ l J L B s)
include hη' hJ form h

/-- A call to Sub, answered by IterateTrials: Lemma 8.2 applies at the width `s₀`. -/
private theorem prob_pass_le {C : List (QVec (k + 1))} (hC : Bounded C (2 * d)) {f v} (hf : f ∈ dual (latL C))
    (fn : ‖f‖ ≤ 2 / d) (hv : v ∈ latL C) (vn : ‖v‖ ≤ 1.2 * d) (fv : ⟪f, v⟫_ℝ = 1) :
    (pass J b P κ η C (2 * d)).prob L (fun a => ¬(Correct ε (2 * b * P) C (2 * d) a ∧ ∀ S, a = some (.inl S) →
      (∀ u ∈ S, ‖toSpace u‖ ≤ b * (2 * P * η * d)) ∧
        ∃ u ∈ Set.range (fam S), ∃ u' ∈ Set.range (fam S), ⟪f, u⟫_ℝ - ⟪f, u'⟫_ℝ = 1)) ≤
      (k + 1 : ℕ) * .ofReal (2 * exp (-l)) := by
  have hd : (0 : ℝ) < d := mod_cast pos_of_mul_pos_right hC.pos zero_le_two
  have η_pos : 0 < integerSmoothing ε := etaZ_pos hp.eps_pos
  have last_width : ((2 ^ 0 * (P * η * (2 * d)) : ℚ) : ℝ) = 2 * P * η * d := by push_cast; ring
  have width : P * integerSmoothing ε * ‖v‖ ≤ 2 * P * η * d :=
    calc _ ≤ P * integerSmoothing ε * (1.2 * d) := by gcongr
      _ = 1.2 * P * integerSmoothing ε * d := by ring
      _ ≤ 2 * P * η * d := by gcongr; norm_num
  have values : b * (2 * P * η * d) * ‖f‖ ≤ 4 * b * P * η :=
    calc _ ≤ b * (2 * P * η * d) * (2 / d : ℝ) := by gcongr; positivity [η_pos.trans_le hη]
      _ = _ := by field
  have runs : stepC * (b * (2 * P * η * d) * ‖f‖ + l) / κ ≤ J := le_trans (by gcongr) hJ
  refine pass_prob_of hp hη hC hη' (fun q pair _ => form q pair) fun B' i pair lat => ?_
  obtain ⟨phase, step⟩ := h _ _ pair
  obtain rfl | hi := eq_or_ne i 0
  · refine (prob_mono fun o out bad good => bad ⟨good.1, fun _ small => ⟨fun u hu => ?_, good.2 small⟩⟩).trans
      (step f (by rwa [lat]) v (by rwa [lat]) fv (last_width ▸ width) (last_width ▸ runs))
    exact last_width ▸ (listQ_form (fun x hx => form _ pair x (out_runTrials out x hx)) u hu).2
  · refine (prob_mono fun o _ bad good => bad ⟨good, fun e => (hi e).elim⟩).trans (phase.trans ?_)
    exact ENNReal.ofReal_le_ofReal (by linarith [exp_pos (-l)])

/-- The run for a number `d ≥ 1.2 r`. -/
private theorem prob_embedRun (hB : Indep B) (hd : 0 < d) {x₀ : QVec k} (hx : x₀ ∈ listSpan ℤ B)
    (le : 1.2 * ‖toSpace x₀ - toSpace t‖ ≤ d) : (viaTrials J b P κ η (cut (embed B t d) d)).prob L
      (fun o => ¬∃ x ∈ candidates B t d o.list, ‖toSpace x - toSpace t‖ ≤ 8 * b * P * integerSmoothing ε * d) ≤
      (3 * (k + 1) ^ 2 + 1 : ℕ) * ((k + 1 : ℕ) * .ofReal (2 * exp (-l))) := by
  have hE := hB.embed t hd.ne'
  refine (prob_loop_le (r := (k + 1 : ℕ) * .ofReal (2 * exp (-l)))
    (Reach (correctAns ε (2 * b * P)) (cutRound dil unchanged d) (1, embed B t d, 0))
    (fun s => 3 * (k + 1) ^ 2 - s.2.2) .refl ?_).trans (by simp)
  rintro ⟨A, B₁, j⟩ r
  set C := reduce unchanged d B₁
  have point : CutPoint dil unchanged (correctAns ε (2 * b * P)) (embed B t d) d A C :=
    ⟨B₁, j, r, .inr (.inr rfl)⟩
  have inv : CutInv (embed B t d) A C := (variant_dil hp.two_le).point hd hE trivial point
  obtain ⟨f, hf, fn, last, v, hv, vn, fv⟩ := exists_step_vectors hp.two_le hp.eps_pos hp.lt_one hB hd hx le point
  have ne : C ≠ [] := fun e => by
    rw [e] at hv
    simp [show v = 0 by simpa [latL, spannedLattice] using hv] at fv
  have start := (variant_dil hp.two_le).inv hd hE trivial r
  have first := (variant_dil hp.two_le).out_stepOne hd start.indep trivial
  have adm : Admissible C (2 * d) := ((variant_dil hp.two_le).reduce hd start.indep trivial).ok ne
  refine (prob_subst_cutRound first ne _ _).trans_le
    (le_trans (prob_mono ?_) (prob_pass_le hp hη hη' hJ form h adm.bounded hf fn hv vn fv))
  refine fun a _ bad good => bad ?_
  have o : (cutRound dil unchanged d (A, B₁, j)).Out (correctAns ε (2 * b * P)) (cutNext dil A C j a) :=
    out_cutRound.2 ⟨first, .inr ⟨ne, a, good.1, rfl⟩⟩
  rcases a with _ | S | a
  · exact good.1.elim
  · obtain ⟨short, step⟩ := good.2 S rfl
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, e⟩ := range_fam S ▸ step
    have mem : toSpace u - toSpace u' ∈ latL C := sub_mem (good.1.1 u hu).1 (good.1.1 u' hu').1
    rw [← inner_sub_right, last _ mem] at e
    obtain ⟨x, hx, near⟩ := exists_candidate inv hd hu hu' mem e
    refine ⟨x, hx, ?_⟩
    calc _ ≤ ‖toSpace u - toSpace u'‖ := near
      _ ≤ 2 * (b * (2 * P * η * d)) := by grw [norm_sub_le, short u hu, short u' hu', two_mul (b * _ : ℝ)]
      _ = 4 * b * P * η * d := by ring
      _ ≤ 4 * b * P * (2 * integerSmoothing ε) * d := by gcongr
      _ = _ := by ring
  · have lt : j < 3 * (k + 1) ^ 2 :=
      ((variant_dil hp.two_le).few _ _ _ _ hp.eps_pos hp.lt_one hE trivial hd _ r).trans_lt
        (Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity))
    simp only [cutNext, ite_eq_left (And.intro good.1.1 lt)] at o ⊢
    exact ⟨r.tail o, Nat.sub_succ_lt_self _ _ lt⟩

end

/-! ## The theorem -/

variable (hB : Indep B)
include hB

omit hη in
/-- The calls of the algorithm over Sub, for arbitrary answers. -/
theorem calls_closestSub : SubCalls Admissible ((k + 4) * (3 * (k + 1) ^ 2 + 1)) (closestSub B t) := by
  refine closestSub_cases hB (fun _ => ⟨zero_le, .step, .step⟩) (fun _ => ?_) .compute_bind
    fun _ _ _ => .step_bind
  have run (j) : SubCalls Admissible (3 * (k + 1) ^ 2 + 1) (embedRun B t (embedRadius B t) j) := by
    have pos : 0 < embedScale B t j := embedScale_pos B t j
    have indep := hB.embed t pos.ne'
    have spec := cut_spec hp.two_le hp.eps_pos hp.lt_one indep pos
    refine .step_bind ⟨spec.calls, spec.ends.bind fun _ _ => .step,
      .bind (spec.asks.mono ?_) fun _ _ => .step⟩
    exact fun q ⟨adm, e⟩ => ⟨adm, e ▸ by positivity⟩
  exact ⟨(wp_mapA fun j _ => (run j).calls).trans_eq (by simp),
    (Finitary.mapA fun j _ => (run j).ends).bind fun _ _ => .step,
    .bind (.mapA fun j _ => (run j).asks) fun _ _ => .step⟩

omit hp hη in
/-- The output is a lattice vector that is at least as close to `t` as the vector of the nearest plane algorithm. -/
theorem sure_closestSub :
    (closestSub B t).Sure ⊤ fun v => v ∈ listSpan ℤ B ∧ normSq (v - t) ≤ normSq (nearest (lll B) t - t) := by
  refine closestSub_cases (Φ := (·.Sure ⊤ _)) hB (fun mem => .step ⟨mem, ?_⟩) (fun _ => ?_)
    (fun o => o.computed.sure_bind) fun _ _ _ => .step_bind
  · rw [sub_self]
    exact (zero_dotProduct _).trans_le (dotProduct_self_nonneg _)
  rintro _ ⟨S, runs, out⟩
  obtain rfl := out_step.1 out
  obtain ⟨v, closest, mem, -⟩ :=
    Common.exists_closest_list t (List.mem_cons_self (a := nearest (lll B) t) (l := S.flatten))
  rw [show Common.closest .. = some v from closest, Option.getD_some]
  refine ⟨?_, List.le_of_mem_argmin (f := fun v => normSq (v - t)) (.head _) closest⟩
  obtain rfl | found := List.mem_cons.1 mem
  · exact mem_spanZ.2 (hB.latL_lll ▸ mem_spanZ.1 (nearest_mem _ _))
  · obtain ⟨l, hl, hv⟩ := List.mem_flatten.1 found
    obtain ⟨j, -, _, -, o, -, listed⟩ := Crypto.forall₂_mem_right (out_mapA runs) hl
    exact (mem_candidates.1 (out_step.1 listed ▸ hv)).1

omit hp hη hB in
/-- The error of a run, with at most `3 n² + 1` calls and `n` executions of step 2 in each, is at most `2^(-n-2)`. -/
private theorem run_error_le (k : ℕ) : ((3 * (k + 1) ^ 2 + 1 : ℕ) : ℝ≥0∞) *
    ((k + 1 : ℕ) * .ofReal (2 * exp (-trialL (k + 1)))) ≤ .ofReal (2⁻¹ ^ (k + 3)) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (trialL_spec (k + 1)))
  generalize trialL (k + 1) = l
  logs [(3 * (k + 1) ^ 2 + 1 : ℝ) ≤ 4 * (k + 1) ^ 2]

variable (len : B.length = k)
include len

/-- Proof of Theorem 8.3, correctness, from the conclusions of Proposition 6.3 and Lemma 8.2. -/
private theorem closest_prob (hη' : η ≤ 2 * integerSmoothing ε) {L : Laws (trialSig (k + 1))}
    (form : ∀ q, TrialPair b q.1 q.2 → ∀ x, L.ans q x → trialAns b q x)
    (h : ∀ B s, TrialPair b B s → PhaseBound ε P κ (trialL (k + 1)) (closestJ (k + 1) b P κ K η) L B s ∧
      StepBound ε b P κ (trialL (k + 1)) (closestJ (k + 1) b P κ K η) L B s) :
    (closest b P κ K η B t).prob L
      (fun v => ¬∀ x ∈ latL B, ‖toSpace v - toSpace t‖ ≤ 20 * b * P * integerSmoothing ε * ‖x - toSpace t‖) ≤
      .ofReal (2⁻¹ ^ (k + 3)) := by
  refine closestSub_cases (Φ := fun u => (viaTrials _ b P κ η u).prob L _ ≤ _) hB (fun _ => ?_) (fun out => ?_)
    (fun o h => ?_) fun _ _ _ => id
  rotate_right
  · rw [prob_viaTrials, subst, subst_compute, o.computed.prob_bind]
    exact h
  · refine (prob_eq_zero fun _ out => ?_).trans_le zero_le
    obtain rfl := out_step.1 (out_subst.1 (out_step_bind.1 out))
    refine not_not.2 fun x _ => ?_
    rw [sub_self, norm_zero, mul_assoc 20, mul_assoc 20]
    positivity
  obtain ⟨x₀, hx, min⟩ := exists_closest hB t
  obtain ⟨j, hj, le_scale, scale_lt⟩ := exists_embedScale hB len out hx min
  have hJ : stepC * (4 * b * P * η + trialL (k + 1) : ℝ) / κ ≤ closestJ (k + 1) b P κ K η := by
    exact_mod_cast (Nat.le_ceil (stepC * (4 * b * P * η + trialL (k + 1)) / κ : ℚ)).trans
      (Nat.cast_le.2 (le_max_right ..))
  have run := prob_embedRun hp hη hη' hJ form h hB (embedScale_pos B t j) hx le_scale
  rw [prob_viaTrials, embedRuns, subst, subst_mapA]
  refine ((prob_mono ?_).trans (Common.prob_mapA_one (P := fun S => ∃ x ∈ S,
    ‖toSpace x - toSpace t‖ ≤ 8 * b * P * integerSmoothing ε * embedScale B t j) (List.mem_range.2 hj) run)).trans
      (run_error_le k)
  rintro S - bad ⟨T, hT, y, hy, near⟩
  refine bad fun x hx => ?_
  obtain ⟨v, e, -, le⟩ := Common.exists_closest_list t
    (List.mem_cons_of_mem (nearest (lll B) t) (List.mem_flatten.2 ⟨T, hT, hy⟩))
  rw [show Common.closest .. = some v from e, Option.getD_some]
  calc _ ≤ 8 * b * P * integerSmoothing ε * embedScale B t j := le.trans near
    _ ≤ 8 * b * P * integerSmoothing ε * (2.4 * ‖toSpace x₀ - toSpace t‖) := by grw [scale_lt]
    _ = 19.2 * (b * P * integerSmoothing ε * ‖toSpace x₀ - toSpace t‖) := by ring
    _ ≤ 20 * (b * P * integerSmoothing ε * ‖x - toSpace t‖) := by gcongr; exacts [by norm_num, min x hx]
    _ = _ := by ring

/-- P02 Theorem 8.3, also in the form of P02 Remark 8.6. -/
theorem closest_spec : FromTrials ε b P κ K η (fun q => TrialPair b q.1 q.2) True (closestJ (k + 1) b P κ K η)
    (closest b P κ K η B t) (· ∈ listSpan ℤ B) fun v =>
      toSpace v ∈ latL B ∧ ∀ x ∈ latL B,
        ‖toSpace v - toSpace t‖ ≤ 20 * b * P * integerSmoothing ε * ‖x - toSpace t‖ := by
  have mem : (closest b P κ K η B t).Sure ⊤ (· ∈ listSpan ℤ B) :=
    .step_bind (.subst (fun _ _ _ => trivial) ((sure_closestSub hB).mono fun _ => And.left))
  refine (viaTrials_any hp hη (calls_closestSub hp hB) (variant_dil hp.two_le).bounded).fromTrials hp ?_ mem
    ((le_trialJ _ κ K).trans (Nat.cast_le.2 (le_max_left ..))) (fun _ pair _ => pair) fun hη' L form h =>
      (prob_mono fun v o bad good => bad ⟨mem_spanZ.1 (mem.of_top v o), good⟩).trans (closest_prob hp hη hB len hη'
        (fun q pair => form q pair trivial) fun B s pair => (h B s pair trivial).imp_right (· trivial))
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  logs [hp.two_le, k + 4 ≤ 3 * (k + 1), 3 * (k + 1) ^ 2 + 1 ≤ 3 * (k + 1) ^ 3]

end QL.P02
