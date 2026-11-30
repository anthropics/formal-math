/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Maps
import QL.P01.Shape.Alpha
import QL.P01.Weyl.Tab
import QL.P01.Weyl.Dim
import QL.P01.Shape.Basic

/-! # The ordered sets `𝒜_m` and `𝒜_m⁺` (Section 21.1, Convention 21.12); the counts for Proposition 21.13 -/

public section

namespace QL.Square

open Finset

variable {δ g m : ℕ}

namespace Alpha

variable {hg : g ∈ Set.Ioo 0 δ}

theorem row_min (α : Alpha hg m) : α.sh.row (min g (δ - g)) = 0 := (mem_Aset.1 α.mem).2

theorem size_mono : Monotone (size : Alpha hg m → ℕ) := fun _ _ h => Prod.Lex.monotone_fst _ _ h

@[simp] theorem sh_bot : (⊥ : Alpha hg m).sh = 0 := rfl

theorem nu_bot : (⊥ : Alpha hg m).nu = (2 * m) • Shape.ω δ g := nuOf_zero

/-- Hypothesis (ii) of Proposition 20.6: if `ν(β) < ν(α)` in the dominance order, then `α < β`. -/
theorem lt_of_nu_lt {α β : Alpha hg m} (h : β.nu < α.nu) : α < β := by
  have h1 := psum_nuOf hg.2 α.mem
  have h2 := psum_nuOf hg.2 β.mem
  have h3 : psum ⇑β.nu g ≤ psum ⇑α.nu g := h.le.1 g
  rcases (show α.size < β.size ∨ α.size = β.size by unfold size; unfold nu at h3; omega) with e | e
  · exact lt_of_size_lt e
  · exact lt_iff.2 (.inr ⟨e, (Dom.toLex_le h.le).lt_of_ne fun e' => h.ne (DFunLike.coe_injective e')⟩)

end Alpha

/-! ## The counts in Steps 3 and 5 of the proof of Proposition 21.13 -/

open Real Shape

/-- Fact 20.2 (Dimension), in the form used in Section 21: `dim V_ν ≤ (1 + l)^(δ²/2)` for `ν_1 ≤ l`. -/
theorem dimV_le_rpow {ν : Shape δ} {l : ℝ} (h : ν.cols ≤ l) : (dimV ν : ℝ) ≤ (1 + l) ^ (δ ^ 2 / 2 : ℝ) := by
  calc (dimV ν : ℝ) ≤ (1 + ν.cols) ^ (δ * (δ - 1) / 2) := mod_cast dimV_le ν
    _ ≤ (1 + l) ^ (δ * (δ - 1) / 2) := by gcongr
    _ ≤ _ := pow_pairs_le_rpow (by linarith) δ

private theorem rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (δ : ℕ) : (x ^ (δ ^ 2 / 2 : ℝ)) ^ 2 = x ^ δ ^ 2 := by
  rw [Real.rpow_half_sq hx]; norm_cast

theorem sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (δ : ℕ) : (x ^ 2) ^ (δ ^ 2 / 2 : ℝ) = x ^ δ ^ 2 := by
  rw [← rpow_half_sq hx, ← rpow_pow_comm hx]

variable {hg : g ∈ Set.Ioo 0 δ}

/-- The columns of a partition of `e` form a composition of `e`. -/
private theorem card_size_eq (e : ℕ) : #{α : Alpha hg m | α.size = e} ≤ 2 ^ (e - 1) := by
  rw [← composition_card, ← Fintype.card_subtype]
  refine Fintype.card_le_of_injective (fun α => ⟨(List.range α.1.sh.cols).map α.1.sh.colLen, fun hi => ?_, ?_⟩)
    fun α β h => Subtype.ext (Alpha.ext ?_)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
    exact colLen_pos.2 (List.mem_range.1 hk)
  · exact (α.1.sh.size_eq_sum_colLen le_rfl).symm.trans α.2
  · have h : (List.range α.1.sh.cols).map α.1.sh.colLen = (List.range β.1.sh.cols).map β.1.sh.colLen :=
      congrArg Composition.blocks h
    have hc : α.1.sh.cols = β.1.sh.cols := by simpa using congrArg List.length h
    rw [← hc] at h
    refine (α.1.sh.sum_ω_colLen le_rfl).symm.trans (.trans ?_ (β.1.sh.sum_ω_colLen hc.ge))
    exact sum_congr rfl fun k hk => congrArg _ (List.map_inj_left.1 h k (by simpa using hk))

/-- Proof of 21.13, Step 3: there are at most `2^e` partitions with fewer than `e` boxes. -/
theorem card_size_lt (e : ℕ) : #{α : Alpha hg m | α.size < e} ≤ 2 ^ e := by
  rw [card_eq_sum_card_fiberwise (t := range e) (f := Alpha.size) fun α hα => by simpa using hα]
  refine (sum_le_sum fun i _ => ?_).trans (Nat.geomSum_lt le_rfl fun _ => mem_range.1).le
  exact (card_le_card fun α hα => by simpa using (mem_filter.1 hα).2).trans
    ((card_size_eq (hg := hg) (m := m) i).trans (Nat.pow_le_pow_right two_pos (i.sub_le 1)))

/-- Proof of 21.13, Step 3: `𝖻_e ≤ 2^(t + e_*)` for `e < e_*`. -/
theorem bE_le {t e : ℕ} (h : e < eStar t) : bE t e ≤ 2 ^ (t + eStar t) :=
  (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega))

/-- Proof of 21.13, Step 3: `t ≤ δ²/4` and `e_* = O(δ²)`. -/
private theorem tg_eStar_le (hg : g ∈ Set.Ioo 0 δ) : 4 * tg δ g ≤ δ ^ 2 ∧ eStar (tg δ g) ≤ 3 * δ ^ 2 := by
  have h : 4 * tg δ g ≤ δ ^ 2 := four_mul_tg_le
  have := tg_pos hg.1 hg.2
  unfold eStar; omega

/-- Proof of 21.13, Step 3: the sum of the bounds `2^t 𝖻_e²` over the `α` with `|α| < e_*` is at most `2^O(δ²)`. -/
theorem sum_low_le : ∑ α : Alpha hg m with α.size < eStar (tg δ g), 2 ^ tg δ g * bE (tg δ g) α.size ^ 2 ≤
    cLow δ := by
  obtain ⟨h1, h2⟩ := tg_eStar_le hg
  refine (sum_le_card_nsmul _ _ (2 ^ tg δ g * (2 ^ (tg δ g + eStar (tg δ g))) ^ 2) fun α hα => by
    gcongr; exact bE_le (mem_filter.1 hα).2).trans ((Nat.mul_le_mul_right _ (card_size_lt _)).trans ?_)
  rw [← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- Proof of 21.13, Step 5: the representations that occur have dimension at most `(1 + 2 m)^(δ²/2)`. -/
theorem dimV_le_of_cols {ν : Shape δ} (h : ν.cols ≤ 2 * m) : (dimV ν : ℝ) ≤ (1 + 2 * m) ^ (δ ^ 2 / 2 : ℝ) :=
  dimV_le_rpow (mod_cast h)

private theorem dimV_le_pow (hδ : 2 ≤ δ) (hm : 0 < m) {ν : Shape δ} (h : ν.cols ≤ 2 * m) :
    dimV ν ≤ (δ * m) ^ δ ^ 2 := by
  have h1 : 1 + 2 * m ≤ (δ * m) ^ 2 := le_trans (by nlinarith) (Nat.pow_le_pow_left (Nat.mul_le_mul_right m hδ) 2)
  have h2 : (dimV ν : ℝ) ≤ (δ * m) ^ δ ^ 2 :=
    (dimV_le_of_cols h).trans <| (rpow_le_rpow (by positivity) (mod_cast h1) (by positivity)).trans_eq
      (sq_rpow_half (by positivity) δ)
  exact_mod_cast h2

/-- Proof of 21.13, Step 5: the sets `𝒩`, of at most `4 max {dim V_ν, dim V_μ}²` elements, have `(δ m)^O(δ²)`
elements. -/
theorem four_mul_sq_le (hδ : 2 ≤ δ) (hm : 0 < m) {ν μ : Shape δ} (hν : ν.cols ≤ 2 * m) (hμ : μ.cols ≤ 2 * m) :
    4 * max (dimV ν) (dimV μ) ^ 2 ≤ (δ * m) ^ (3 * δ ^ 2) := by
  have h : 2 ^ 2 ≤ (δ * m) ^ δ ^ 2 := pow_le_pow_left' (by nlinarith) 2 |>.trans
    (Nat.pow_le_pow_right (by positivity) (by nlinarith))
  rw [pow_mul', pow_succ' _ 2]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (max_le (dimV_le_pow hδ hm hν) (dimV_le_pow hδ hm hμ)) 2)

/-- Proof of 21.13, Step 5: `2^(e_*) dim V_m` times the bound for the sets `𝒩` is at most `n_Z = (δ m)^(8 δ²)`. -/
theorem card_pairs_le (hg : g ∈ Set.Ioo 0 δ) (hm : 0 < m) :
    2 ^ eStar (tg δ g) * dimV (m • ω δ g) * (δ * m) ^ (3 * δ ^ 2) ≤ (δ * m) ^ (8 * δ ^ 2) := by
  have hδ : 2 ≤ δ := Nat.le_trans (Nat.succ_le_succ hg.1) hg.2
  have h : 2 ≤ δ * m := by nlinarith
  calc _ ≤ (δ * m) ^ (3 * δ ^ 2) * (δ * m) ^ δ ^ 2 * (δ * m) ^ (3 * δ ^ 2) := by
        gcongr ?_ * ?_ * _
        · exact pow_le_pow_left' h _ |>.trans (Nat.pow_le_pow_right (by omega) (tg_eStar_le hg).2)
        · exact dimV_le_pow hδ hm (by simp [cols_ω hg.1 hg.2.le]; omega)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

end QL.Square
