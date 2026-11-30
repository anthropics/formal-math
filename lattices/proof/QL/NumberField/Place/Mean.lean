/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Places
public import QL.Tactic.Num.Sign

/-! # The number of places; means over the places -/

public section

namespace QL

open NumberField Module

variable {E 𝕜 κ : Type} [Field E] [RCLike 𝕜]

section
variable [IsTotallyReal E]

/-- The real place that a complex embedding of a totally real field defines. -/
@[expose] noncomputable def realPlace (v : Place E ℂ) : Place E := (IsTotallyReal.complexEmbedding_isReal v).embedding

theorem coe_realPlace (v : Place E ℂ) (x : E) : (realPlace v x : ℂ) = v x :=
  (IsTotallyReal.complexEmbedding_isReal v).coe_embedding_apply x

theorem realPlace_bijective : Function.Bijective (realPlace (E := E)) :=
  Function.bijective_iff_has_inverse.2 ⟨Complex.ofRealHom.comp, fun v => RingHom.ext (coe_realPlace v),
    fun _ => RingHom.ext fun x => Complex.ofReal_injective (coe_realPlace _ x)⟩

theorem mean_realPlace [NumberField E] (x : Place E → ℝ) : mean (fun v => x (realPlace v)) = mean x := by
  simp only [mean, realPlace_bijective.sum_comp]

end

variable [NumberField E]

@[sign] theorem degree_pos : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos

theorem mean_add (x y : Place E 𝕜 → ℝ) : mean (fun v => x v + y v) = mean x + mean y := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_sub (x y : Place E 𝕜 → ℝ) : mean (fun v => x v - y v) = mean x - mean y := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

theorem mean_neg (x : Place E 𝕜 → ℝ) : mean (fun v => -x v) = -mean x := by simp [mean, neg_div]

theorem mean_mul_left (c : ℝ) (x : Place E 𝕜 → ℝ) : mean (fun v => c * x v) = c * mean x := by
  simp [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_sum (s : Finset κ) (x : κ → Place E 𝕜 → ℝ) : mean (fun v => ∑ k ∈ s, x k v) = ∑ k ∈ s, mean (x k) := by
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem mean_le_mean {x y : Place E 𝕜 → ℝ} (h : ∀ v, x v ≤ y v) : mean x ≤ mean y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => h v) degree_pos.le

theorem mean_nonneg {x : Place E 𝕜 → ℝ} (h : ∀ v, 0 ≤ x v) : 0 ≤ mean x :=
  div_nonneg (Finset.sum_nonneg fun v _ => h v) degree_pos.le

theorem le_mul_mean {x : Place E 𝕜 → ℝ} (h : ∀ v, 0 ≤ x v) (v : Place E 𝕜) : x v ≤ finrank ℚ E * mean x := by
  rw [mean, mul_div_cancel₀ _ degree_pos.ne']
  exact Finset.single_le_sum (fun v _ => h v) (Finset.mem_univ v)

/-- The inequality of the arithmetic and the geometric mean, over the infinite places with their multiplicities. -/
theorem mul_prod_rpow_le {y : InfinitePlace E → ℝ} (hy : ∀ v, 0 ≤ y v) :
    finrank ℚ E * (∏ v : InfinitePlace E, y v ^ v.mult) ^ (1 / finrank ℚ E : ℝ) ≤ ∑ v, v.mult * y v := by
  have := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun v : InfinitePlace E => (v.mult : ℝ) / finrank ℚ E) y
    (fun _ _ => by positivity)
    (by rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self degree_pos.ne']) fun v _ => hy v
  rw [← Real.finsetProd_rpow _ _ fun v _ => pow_nonneg (hy v) _, ← le_div_iff₀' degree_pos, Finset.sum_div]
  convert this using 2 with v _ v
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (hy v), mul_one_div]
  · ring

instance : AllPlaces E ℂ := ⟨Embeddings.card E ℂ⟩

variable [AllPlaces E 𝕜]

theorem card_place : Fintype.card (Place E 𝕜) = finrank ℚ E := AllPlaces.card_eq

instance : Nonempty (Place E 𝕜) := Fintype.card_pos_iff.1 (card_place (E := E) (𝕜 := 𝕜) ▸ finrank_pos)

@[simp] theorem mean_const (c : ℝ) : mean (fun _ : Place E 𝕜 => c) = c := by
  simp [mean, card_place, mul_div_cancel_left₀ _ (degree_pos (E := E)).ne']

theorem mean_pos {x : Place E 𝕜 → ℝ} (h : ∀ v, 0 < x v) : 0 < mean x :=
  div_pos (Finset.sum_pos (fun v _ => h v) Finset.univ_nonempty) degree_pos

theorem mean_le_of_le {x : Place E 𝕜 → ℝ} {c : ℝ} (h : ∀ v, x v ≤ c) : mean x ≤ c :=
  (mean_le_mean h).trans_eq (mean_const c)

theorem le_mean_of_le {x : Place E 𝕜 → ℝ} {c : ℝ} (h : ∀ v, c ≤ x v) : c ≤ mean x :=
  (mean_const c).symm.trans_le (mean_le_mean h)

/-- The same inequality over the embeddings, in logarithms. -/
theorem mean_log_le {x : Place E 𝕜 → ℝ} (h : ∀ v, 0 < x v) : mean (fun v => Real.log (x v)) ≤ Real.log (mean x) := by
  have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := fun _ => (finrank ℚ E : ℝ)⁻¹)
    (p := x) (fun _ _ => inv_nonneg.2 degree_pos.le) (by simp [card_place, (degree_pos (E := E)).ne']) fun v _ => h v
  simpa only [mean, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using jensen

end QL
