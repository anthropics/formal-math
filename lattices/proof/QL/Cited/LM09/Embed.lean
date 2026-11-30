/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.LM09
import QL.LinAlg.Integer.Content
import QL.Algo.Lattice.Basis.Babai
import QL.Lattice.Euclid.Short.Minima
import QL.Num.Field.Grid
import QL.Data.Number.Root

/-! # [LM09], Lemmas 1, 3, 5 and the proof of Theorem 1: one of the embedding lattices has the unique shortest vector -/

public section

namespace QL.LM09

open Matrix Common Euclid

variable {d n : ℕ} {B : RatMatrix d n} {t v : RatVector d} {γ : ℝ} {a μ : ℚ}

theorem member_eq_some {w} : member B w = some v ↔ w = v ∧ toSpace v ∈ latticeOf B := by
  simp only [member, Option.ite_none_right_eq_some, Option.some.injEq, mem_latP_iff_qlat]
  exact ⟨fun ⟨h, e⟩ => ⟨e, e ▸ h⟩, fun ⟨e, h⟩ => ⟨e ▸ h, e⟩⟩

/-- An integer multiple of a lattice vector has the multiples of its coordinates. -/
theorem eq_zsmul_of_pt_eq (h : HasIndependentColumns B) {y z : Fin n → ℤ} {k : ℤ}
    (e : toSpace (B *ᵥ ratV z) = k • toSpace (B *ᵥ ratV y)) : z = k • y :=
  h.mulVec_ratV_injective (toSpace_injective (by simpa only [map_zsmul, mulVec_smul] using e))

/-- [LM09] Lemma 1: the shortest vector of `L(B) ∩ w ℝ` is a shortest vector of `L(B)`. -/
theorem primitive_sol {w} (inst : (uSVPIn n γ d).IsInstance B) (hw : (uSVP' n γ d).IsSolution B w) :
    (uSVPIn n γ d).IsSolution B (primitive B w) := by
  obtain ⟨h, gap⟩ := inst
  obtain ⟨mem, ne, short⟩ := hw
  have hn : 1 ≤ n := not_lt.1 fun h0 => ne (by
    obtain rfl := Nat.lt_one_iff.1 h0
    simpa [mem_latP] using mem)
  obtain ⟨u, hu, u0, shortest⟩ := h.exists_shortest hn
  obtain ⟨k, hk⟩ := exists_zsmul_of_lt_lam_two hu (by simpa) shortest.le mem (short.trans_lt gap)
  obtain ⟨y, rfl⟩ := mem_latP.1 hu
  set z := icoords B w
  have coords : B *ᵥ ratV z = w := h.mulVec_icoords mem
  have z_ne : z ≠ 0 := fun e => ne (by simp [← coords, e])
  have multiple : z = k • y := eq_zsmul_of_pt_eq h (coords ▸ hk)
  have g_pos := Nat.pos_of_ne_zero (content_ne_zero z_ne)
  have k_le : k.natAbs ≤ content z := Nat.le_of_dvd g_pos (dvd_content.2 fun j => by simp [multiple])
  have g_ne : (content z : ℚ) ≠ 0 := mod_cast g_pos.ne'
  refine ⟨mem_latP.2 ⟨fun j => z j / content z, ?_⟩, smul_ne_zero (inv_ne_zero g_ne) ne, ?_⟩
  · rw [primitive, inv_smul_eq_iff₀ g_ne, ← mulVec_smul, ← coords]
    refine congrArg _ (funext fun j => ?_)
    exact (mod_cast (Int.mul_ediv_cancel' (content_dvd z j)).symm : (z j : ℚ) = content z * (z j / content z : ℤ))
  · rw [primitive, toSpace_smul, hk, norm_smul, norm_zsmul ℝ, shortest, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (lam_nonneg ..)
    rw [Rat.cast_inv, norm_inv, Rat.cast_natCast, Real.norm_natCast, inv_mul_le_one₀ (mod_cast g_pos),
      Int.norm_cast_real, Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast k_le

/-- The frame of the basis that the LLL algorithm returns. -/
@[expose] noncomputable def frameOf (B : RatMatrix d n) : Frame d n :=
  (lllOf B, of (gsMu (colGram (lllOf B))), (dualOf (lllOf B))ᵀ)

/-- The distance from `t` to the vector that Babai's algorithm finds, rounded up to a rational number. -/
@[expose] noncomputable def approx (B : RatMatrix d n) (t : RatVector d) : ℚ :=
  let e := t - babai (lllOf B) t
  if e = 0 then 0 else rootAbove (e ⬝ᵥ e) 2 3

/-- The number `a` lies between the distance and `2ⁿ` times the distance. -/
@[expose] def Estimates (B : RatMatrix d n) (t : RatVector d) (a : ℚ) : Prop :=
  Metric.infDist (toSpace t) (latticeOf B) ≤ a ∧ a ≤ 2 ^ n * Metric.infDist (toSpace t) (latticeOf B)

/-- [LM09] Lemma 3: the distance to the vector found, as a rational number, estimates `dist(t, L(B))`. -/
theorem approx_mem (h : HasIndependentColumns B) (hn : 1 ≤ n) (t : RatVector d) : Estimates B t (approx B t) := by
  unfold Estimates
  set e := t - babai (lllOf B) t with he
  have norm_e : ‖toSpace e‖ = ‖toSpace (babai (lllOf B) t) - toSpace t‖ := by
    rw [map_sub toSpace, norm_sub_rev]
  have lower := (distanceTo_le (h.latP_lllOf.le (babai_mem _ t)) _).trans norm_e.ge
  have upper := norm_e.trans_le (h.norm_babai_lllOf_le t)
  rw [approx, ← he]
  split_ifs with zero
  · exact ⟨by simpa [zero] using lower, by push_cast; positivity⟩
  obtain ⟨lt, le⟩ := rootAbove_spec (p := 3) (norm_pos_iff.2 (toSpace_eq_zero.not.2 zero)) one_le_two (by norm_num)
    (norm_pt_two_sq e)
  refine ⟨lower.trans lt.le, le.trans ?_⟩
  have slack : (1 + 1 / (3 : ℕ) : ℝ) ≤ 2 ^ ((n : ℝ) / 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.rpow_half_sq zero_le_two, Real.rpow_natCast]
    exact le_trans (by norm_num) (le_self_pow₀ one_le_two (by omega))
  calc _ ≤ 2 ^ ((n : ℝ) / 2) * (2 ^ ((n : ℝ) / 2) * Metric.infDist (toSpace t) (latticeOf B)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← sq, Real.rpow_half_sq zero_le_two, Real.rpow_natCast]

theorem exists_guess {a r : ℚ} {N : ℕ} {x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (le : x ≤ a) (le' : a ≤ r ^ N * x) :
    ∃ g ∈ guesses a r N, x ≤ g ∧ g ≤ r * x := by
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  obtain ⟨i, hi, bounds⟩ := exists_div_pow_mem_Icc (N := N) (one_pos.trans_le hr') le
    (le'.trans (by gcongr; exact N.le_succ))
  exact ⟨a / r ^ i, List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi)), mod_cast bounds⟩

private theorem norm_add_single (w : RatVector d) (i) (δ : ℚ) :
    ‖toSpace (w + Pi.single i δ)‖ ^ 2 = ‖toSpace w‖ ^ 2 + 2 * w i * δ + δ ^ 2 := by
  simp only [norm_pt_two_sq, add_dotProduct, dotProduct_add, dotProduct_single, single_dotProduct, Pi.add_apply,
    Pi.single_eq_same]
  push_cast
  ring

/-- [LM09] Lemma 5: one of the shifted targets is closer to a closest vector `v` by the factor `√(1 - 1/(2d))`. -/
theorem exists_shift (h : HasIndependentColumns B)
    (hv : ‖toSpace v - toSpace t‖ = Metric.infDist (toSpace t) (latticeOf B)) (hn : 1 ≤ n)
    (ha : Estimates B t a) :
    ∃ t' ∈ shifts n a t, ‖toSpace v - toSpace t'‖ ^ 2 ≤
      (1 - 1 / (2 * d)) * ‖toSpace v - toSpace t‖ ^ 2 := by
  have hd : 1 ≤ d := hn.trans h.le
  obtain ⟨lower, upper⟩ :
      Metric.infDist (toSpace t) (latticeOf B) ≤ a ∧ a ≤ 2 ^ n * Metric.infDist (toSpace t) (latticeOf B) :=
        ha
  rw [← hv, ← map_sub toSpace] at lower upper
  rw [← map_sub toSpace]
  have one_le : (1 : ℝ) ≤ d := mod_cast hd
  have one_le_root : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 one_le
  obtain ⟨y, norm_eq⟩ : ∃ y, ‖toSpace (v - t)‖ = √d * y := ⟨_, (mul_div_cancel₀ _ (by linarith)).symm⟩
  have y_nonneg : 0 ≤ y := by nlinarith [norm_nonneg (toSpace (v - t))]
  have norm_sq : ‖toSpace (v - t)‖ ^ 2 = d * y ^ 2 := by rw [norm_eq, mul_pow, Real.sq_sqrt (by linarith)]
  have a_le : (a : ℝ) ≤ (2 : ℚ) ^ (d + n + 1) * (y / 2) :=
    calc (a : ℝ) ≤ √d * (2 ^ n * y) := upper.trans_eq (by rw [norm_eq]; ring)
      _ ≤ 2 ^ d * (2 ^ n * y) := by
          gcongr
          exact (Real.sqrt_le_self_iff.2 (.inr one_le)).trans d.cast_le_two_pow
      _ = _ := by push_cast; ring
  obtain ⟨δ, hδ, le_δ, δ_le⟩ := exists_guess one_le_two (by linarith) (by nlinarith) a_le
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, -, large⟩ := Finset.exists_le_of_sum_le (f := fun _ => y ^ 2) (g := fun i => ((v - t) i : ℝ) ^ 2)
    Finset.univ_nonempty (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← norm_sq, norm_pt_two_sq]
      simp [dotProduct, pow_two])
  have target : (1 - 1 / (2 * d)) * ‖toSpace (v - t)‖ ^ 2 = ‖toSpace (v - t)‖ ^ 2 - y ^ 2 / 2 := by
    rw [norm_sq]
    field_simp
  have mem {t'} (e : t' ∈ [t - Pi.single i δ, t + Pi.single i δ]) : t' ∈ shifts n a t :=
    List.mem_flatMap.2 ⟨δ, hδ, List.mem_flatMap.2 ⟨i, List.mem_finRange i, e⟩⟩
  push_cast at δ_le
  have gain {c : ℝ} (large : y ≤ c) : -(2 * c * δ) + δ ^ 2 ≤ -(y ^ 2 / 2) :=
    calc -(2 * c * δ) + δ ^ 2 ≤ -(2 * y * δ) + δ ^ 2 := by gcongr; linarith
      _ = (δ - y) ^ 2 - y ^ 2 := by ring
      _ ≤ (y / 2) ^ 2 - y ^ 2 := by gcongr ?_ - _; exact sq_le_sq' (by linarith) (by linarith)
      _ ≤ _ := by nlinarith [sq_nonneg y]
  rcases le_abs'.1 ((le_abs_self y).trans (sq_le_sq.1 large)) with negative | positive
  · refine ⟨_, mem (.head _), ?_⟩
    rw [target, ← map_sub toSpace, show v - (t - Pi.single i δ) = v - t + Pi.single i δ by abel, norm_add_single]
    linarith [gain (le_neg.1 negative)]
  · refine ⟨_, mem (.tail _ (.head _)), ?_⟩
    rw [target, ← map_sub toSpace, show v - (t + Pi.single i δ) = v - t + Pi.single i
      (-δ) by rw [Pi.single_neg]; abel,
      norm_add_single]
    push_cast
    linarith [gain positive]

private theorem embed_mulVec (B : RatMatrix d n) (t : RatVector d) (μ : ℚ) (z : RatVector (n + 1)) :
    embed B t μ *ᵥ z = Fin.snoc (α := fun _ => ℚ) (B *ᵥ Fin.init z + z (.last n) • t) (z (.last n) * μ) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    simp [embed, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.init, mul_comm]

private theorem norm_snoc (w : RatVector d) (a : ℚ) :
    ‖toSpace (Fin.snoc (α := fun _ => ℚ) w a)‖ ^ 2 = ‖toSpace w‖ ^ 2 + a ^ 2 := by
  rw [norm_pt_two_sq, norm_pt_two_sq]
  simp [dotProduct, Fin.sum_univ_castSucc, pow_two]

theorem isBasis_embed (h : HasIndependentColumns B) (hμ : μ ≠ 0) : HasIndependentColumns (embed B t μ) := by
  refine isBasis_iff_injective.2 fun x y e => ?_
  rw [embed_mulVec, embed_mulVec, Fin.snoc_inj] at e
  have last : x (.last n) = y (.last n) := mul_right_cancel₀ hμ e.2
  rw [last, add_left_inj] at e
  rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, last, isBasis_iff_injective.1 h e.1]

/-- By the Cauchy-Schwarz inequality, `((a + b D) m)² ≤ (a² + b² m²) (D² + m²)`. -/
private theorem sq_mul_lt {γ a b D m : ℝ} (hγ : 0 ≤ γ) (hm : 0 < m) (lt : γ * (D ^ 2 + m ^ 2) < (a + b * D) * m) :
    γ ^ 2 * (D ^ 2 + m ^ 2) < a ^ 2 + b ^ 2 * m ^ 2 := by
  have pos : 0 < D ^ 2 + m ^ 2 := by positivity
  have squared := pow_lt_pow_left₀ lt (by positivity) two_ne_zero
  refine lt_of_mul_lt_mul_right ?_ pos.le
  nlinarith [sq_nonneg (a * D - b * m ^ 2)]

section
variable (hγ : 1 ≤ γ) (hμ : 0 < μ) (hv : toSpace v ∈ latticeOf B)
  (lt : γ * (‖toSpace v - toSpace t‖ ^ 2 + μ ^ 2) < successiveMinimum (latticeOf B) 1 * μ)
include hγ hμ hv lt

/-- A vector of the embedding lattice is a multiple of `u = (t - v, μ)` or longer than `γ ‖u‖`. -/
private theorem multiple_or_long {u w : RatVector (d + 1)} (hu : u = Fin.snoc (α := fun _ => ℚ) (t - v) μ)
    (hw : toSpace w ∈ latticeOf (embed B t μ)) :
    (∃ β : ℤ, w = (β : ℚ) • u) ∨ γ * ‖toSpace u‖ < ‖toSpace w‖ := by
  obtain ⟨y, rfl⟩ := mem_latP.1 hw
  rw [embed_mulVec, show Fin.init (ratV y) = ratV (Fin.init y) from rfl, castVec_apply, eq_intCast, hu]
  generalize y (.last n) = β, Fin.init y = y
  by_cases zero : B *ᵥ ratV y + (β : ℚ) • v = 0
  · refine .inl ⟨β, ?_⟩
    rw [eq_neg_of_add_eq_zero_left zero]
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    ring
  have mem : toSpace (B *ᵥ ratV y + (β : ℚ) • v) ∈ latticeOf B := by
    rw [Int.cast_smul_eq_zsmul, map_add toSpace, map_zsmul toSpace]
    exact add_mem (mulVec_mem_latP B y) (Submodule.smul_mem _ _ hv)
  have triangle :
      successiveMinimum (latticeOf B) 1 ≤ ‖toSpace (B *ᵥ ratV y + (β : ℚ) • t)‖ +
        |(β : ℝ)| * ‖toSpace v - toSpace t‖ :=
    calc successiveMinimum (latticeOf B) 1 ≤ ‖toSpace (B *ᵥ ratV y + (β : ℚ) • v)‖ :=
      lam_one_le mem (toSpace_eq_zero.not.2 zero)
      _ = ‖toSpace (B *ᵥ ratV y + (β : ℚ) • t) + (β : ℝ) • (toSpace v - toSpace t)‖ := by
          rw [← map_sub toSpace, ← Rat.cast_intCast (α := ℝ), ← toSpace_smul, ← map_add toSpace, smul_sub,
            add_add_sub_cancel]
      _ ≤ _ := (norm_add_le ..).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  refine .inr (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_)
  rw [mul_pow, norm_snoc, norm_snoc, map_sub toSpace, norm_sub_rev]
  push_cast
  rw [mul_pow, ← sq_abs (β : ℝ)]
  exact sq_mul_lt (by positivity) (mod_cast hμ) (lt.trans_le (by gcongr))

/-- The proof of Theorem 1 for an approximate `μ`: `(t - v, μ)` is a `γ`-unique shortest vector. -/
theorem embed_unique (h : HasIndependentColumns B) (hn : 1 ≤ n) : (uSVPIn (n + 1) γ (d + 1)).IsInstance (embed B t μ) ∧
    ∀ w, (uSVPIn (n + 1) γ (d + 1)).IsSolution (embed B t μ) w → unembed B t w = some v := by
  obtain ⟨z, hz⟩ := mem_latP.1 hv
  set u : RatVector (d + 1) := Fin.snoc (α := fun _ => ℚ) (t - v) μ with hu
  have mem : toSpace u ∈ latticeOf (embed B t μ) := mem_latP.2 ⟨Fin.snoc (α := fun _ => ℤ) (-z) 1, by
    rw [embed_mulVec, hu, hz,
      show Fin.init (ratV (Fin.snoc (α := fun _ => ℤ) (-z) 1)) = -ratV z by ext; simp [Fin.init]]
    simp [mulVec_neg, sub_eq_neg_add]⟩
  have ne : toSpace u ≠ 0 := toSpace_eq_zero.not.2 fun zero => hμ.ne' (by simpa [hu] using congrFun zero (.last d))
  have basis : HasIndependentColumns (embed B t μ) := isBasis_embed h hμ.ne'
  have lam_le : successiveMinimum (latticeOf (embed B t μ)) 1 ≤ ‖toSpace u‖ := lam_one_le mem ne
  refine ⟨⟨basis, ?_⟩, fun w hw => ?_⟩
  · obtain ⟨x, hx, independent, norm_le⟩ := exists_notMem_norm_le_lam (isLat_latP (embed B t μ)) (j := 2)
      (by rw [basis.rk_latP]; omega) (W := .span ℝ {toSpace u})
        (by rw [finrank_span_singleton ne]; exact one_lt_two)
    obtain ⟨w, rfl⟩ := exists_pt_of_mem hx
    obtain ⟨β, rfl⟩ | long := multiple_or_long hγ hμ hv lt hu hx
    · exact absurd (toSpace_smul β u ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) independent
    calc γ * successiveMinimum (latticeOf (embed B t μ)) 1 ≤ γ * ‖toSpace u‖ := by gcongr
      _ < ‖toSpace w‖ := long
      _ ≤ successiveMinimum (latticeOf (embed B t μ)) 2 := norm_le
  · have short : ‖toSpace w‖ ≤ ‖toSpace u‖ := hw.2.2.trans ((one_mul _).trans_le lam_le)
    obtain ⟨β, rfl⟩ := (multiple_or_long hγ hμ hv lt hu hw.1).resolve_right
      (short.trans (le_mul_of_one_le_left (norm_nonneg _) hγ)).not_gt
    have β_ne : β ≠ 0 := fun zero => hw.2.1 (by simp [zero])
    have β_le : |β| ≤ 1 := by
      rw [toSpace_smul, norm_smul, mul_le_iff_le_one_left (norm_pos_iff.2 ne), Real.norm_eq_abs] at short
      exact_mod_cast short
    refine member_eq_some.2 ⟨?_, hv⟩
    obtain rfl | rfl : β = 1 ∨ β = -1 := by have := abs_le.1 β_le; omega
    · simp [hu, hμ.not_gt]
    · ext i
      simp [hu, hμ, Fin.init]

end

theorem pos_of_mem_radii (h : μ ∈ radii d n a) : 0 < μ := (of_decide_eq_true (List.mem_filter.1 h).2).1

/-- The guesses in the proof of Theorem 1: one of them is within the factor `1 + 1/d` of the distance. -/
theorem exists_radius (h : HasIndependentColumns B) (hn : 1 ≤ n)
    (pos : 0 < Metric.infDist (toSpace t) (latticeOf B)) (ha : Estimates B t a) : ∃ μ ∈ radii d n a,
    Metric.infDist (toSpace t) (latticeOf B) ≤ μ ∧
      μ ≤ (1 + 1 / d) * Metric.infDist (toSpace t) (latticeOf B) := by
  have d_pos : (0 : ℝ) < d := mod_cast hn.trans h.le
  obtain ⟨le, le_mul⟩ := ha
  have two : (2 : ℝ) ≤ (1 + 1 / d) ^ d :=
    le_trans (by field_simp; norm_num) (one_add_mul_le_pow (by linarith [one_div_pos.2 d_pos]) d)
  obtain ⟨μ, hμ, lower, upper⟩ := exists_guess (a := a) (r := 1 + 1 / d) (N := d * n)
    (le_add_of_nonneg_right (by positivity)) pos.le le (le_mul.trans (by push_cast; rw [pow_mul]; gcongr))
  have μ_pos : 0 < μ := mod_cast pos.trans_le lower
  have a_le : a ≤ 2 ^ n * μ := mod_cast le_mul.trans (mul_le_mul_of_nonneg_left lower (by positivity))
  exact ⟨μ, List.mem_filter.2 ⟨hμ, decide_eq_true ⟨μ_pos, a_le⟩⟩, lower, by simpa using upper⟩

/-- The proof of Theorem 1, redone with a guessed `μ`, for the slightly easier problem. -/
theorem exists_good_embed (hγ : 1 ≤ γ) (hx : (BDDIn n (√(1 - 1 / (2 * d)) * (1 / (2 * γ))) d).IsInstance (B, t))
    (hn : 1 ≤ n) (pos : 0 < Metric.infDist (toSpace t) (latticeOf B)) (ha : Estimates B t a) :
    ∃ μ ∈ radii d n a, (uSVPIn (n + 1) γ (d + 1)).IsInstance (embed B t μ) ∧
      ∃ v, (CVPIn n 1 d).IsSolution (B, t) v ∧ ∀ w, (uSVPIn (n + 1) γ (d + 1)).IsSolution (embed B t μ) w →
        unembed B t w = some v := by
  obtain ⟨h, lt⟩ :
      HasIndependentColumns B ∧ Metric.infDist (toSpace t) (latticeOf B) <
        √(1 - 1 / (2 * d)) * (1 / (2 * γ)) * successiveMinimum (latticeOf B) 1 := hx
  obtain ⟨v, hv, closest⟩ := exists_closest_pt B (toSpace t)
  obtain ⟨μ, hμ, lower, upper⟩ := exists_radius h hn pos ha
  have one_le : (1 : ℝ) ≤ d := mod_cast hn.trans h.le
  have inv_pos : (0 : ℝ) < 1 / d := by positivity
  have inv_le : (1 : ℝ) / d ≤ 1 := (div_le_one (by positivity)).2 one_le
  have factor : √(1 - 1 / (2 * d)) * (1 + 1 / d / 4) ≤ 1 := by
    rw [show (1 : ℝ) / (2 * d) = 1 / d / 2 by ring]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [mul_pos inv_pos inv_pos, pow_pos inv_pos 3]
  have room : 2 * γ * ((1 + 1 / d / 4) * Metric.infDist (toSpace t) (latticeOf B)) <
      successiveMinimum (latticeOf B) 1 :=
    calc _ < 2 * γ * ((1 + 1 / d / 4) * (√(1 - 1 / (2 * d)) * (1 / (2 * γ)) * successiveMinimum (latticeOf B) 1)) := by
          gcongr
      _ = √(1 - 1 / (2 * d)) * (1 + 1 / d / 4) * successiveMinimum (latticeOf B) 1 := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (lam_nonneg ..) factor
  have gap : γ * (‖toSpace v - toSpace t‖ ^ 2 + μ ^ 2) < successiveMinimum (latticeOf B) 1 * μ := by
    rw [closest]
    generalize Metric.infDist (toSpace t) (latticeOf B) = D, (μ : ℝ) = m, (1 : ℝ) / d = a at *
    have excess : (m - D) * (m - D) ≤ a * D * (m / 2) :=
      mul_le_mul (by linarith) (by nlinarith) (by linarith) (by positivity)
    calc γ * (D ^ 2 + m ^ 2) ≤ γ * (2 * ((1 + a / 4) * D) * m) := by gcongr; nlinarith
      _ = 2 * γ * ((1 + a / 4) * D) * m := by ring
      _ < _ := by gcongr; linarith
  obtain ⟨inst, decodes⟩ := embed_unique hγ (pos_of_mem_radii hμ) hv gap h hn
  exact ⟨μ, hμ, inst, v, ⟨hv, closest.trans_le (one_mul _).ge⟩, decodes⟩

theorem length_shifts (a : ℚ) (t : RatVector d) : (shifts n a t).length = shiftCount d n := by
  simp [shifts, guesses, shiftCount, List.length_flatMap, Function.comp_def]

theorem length_radii_le (a : ℚ) : (radii d n a).length ≤ d * n + 1 :=
  (List.length_filter_le ..).trans_eq (by simp [guesses])

end QL.LM09
