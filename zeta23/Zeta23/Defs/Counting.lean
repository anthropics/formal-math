/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs/Counting.lean — elementary counting facts for an abstract ZeroConfig.
[eq:trivialchain] at the abstract level; Statement.lean transfers it to ζ.
-/
import Zeta23.Defs

open Set

noncomputable section

namespace Zeta23.ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

lemma window_finite : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂

lemma window_subset_carrier : Z.window T₁ T₂ ⊆ Z.carrier := inter_subset_left

/-- For s inside a window: #s ≤ Σ_{ρ∈s} m_ρ (since m_ρ ≥ 1). -/
lemma ncard_le_finsum_mult {s : Set ℂ} (hs : s ⊆ Z.window T₁ T₂) :
    s.ncard ≤ ∑ᶠ ρ ∈ s, Z.mult ρ := by
  have hfin : s.Finite := (Z.window_finite T₁ T₂).subset hs
  rw [Set.ncard_eq_toFinset_card s hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro ρ hρ
  exact Z.one_le_mult ρ (Z.window_subset_carrier T₁ T₂ (hs (hfin.mem_toFinset.mp hρ)))

/-- Monotonicity of Σ m_ρ over finite subsets of a window. -/
lemma finsum_mult_mono {s t : Set ℂ} (hst : s ⊆ t) (ht : t ⊆ Z.window T₁ T₂) :
    ∑ᶠ ρ ∈ s, Z.mult ρ ≤ ∑ᶠ ρ ∈ t, Z.mult ρ := by
  have htf : t.Finite := (Z.window_finite T₁ T₂).subset ht
  have hsf : s.Finite := htf.subset hst
  rw [finsum_mem_eq_finite_toFinset_sum _ hsf, finsum_mem_eq_finite_toFinset_sum _ htf]
  apply Finset.sum_le_sum_of_subset
  exact Set.Finite.toFinset_subset_toFinset.mpr hst

lemma ncard_mono {s t : Set ℂ} (hst : s ⊆ t) (ht : t ⊆ Z.window T₁ T₂) : s.ncard ≤ t.ncard :=
  Set.ncard_le_ncard hst ((Z.window_finite T₁ T₂).subset ht)

/-- [eq:trivialchain] for an abstract zero configuration:
N₀ˢ ≤ N₀* ≤ N₀ ≤ N and N₀ˢ ≤ Nˢ ≤ N_d ≤ N. -/
theorem trivial_chain :
    Z.N0s T₁ T₂ ≤ Z.N0star T₁ T₂ ∧ Z.N0star T₁ T₂ ≤ Z.N0 T₁ T₂ ∧ Z.N0 T₁ T₂ ≤ Z.N T₁ T₂ ∧
    Z.N0s T₁ T₂ ≤ Z.Ns T₁ T₂ ∧ Z.Ns T₁ T₂ ≤ Z.Nd T₁ T₂ ∧ Z.Nd T₁ T₂ ≤ Z.N T₁ T₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Z.ncard_mono T₁ T₂ inter_subset_left inter_subset_left
  · exact Z.ncard_le_finsum_mult T₁ T₂ inter_subset_left
  · exact Z.finsum_mult_mono T₁ T₂ inter_subset_left subset_rfl
  · exact Z.ncard_mono T₁ T₂ (inter_subset_inter_left _ inter_subset_left) inter_subset_left
  · exact Z.ncard_mono T₁ T₂ inter_subset_left subset_rfl
  · exact Z.ncard_le_finsum_mult T₁ T₂ subset_rfl

/-- N_d ≤ N on any window (distinct ≤ with multiplicity). -/
lemma Nd_le_N : Z.Nd T₁ T₂ ≤ Z.N T₁ T₂ := (Z.trivial_chain T₁ T₂).2.2.2.2.2

/-- N₀* ≤ N_d. -/
lemma N0star_le_Nd : Z.N0star T₁ T₂ ≤ Z.Nd T₁ T₂ :=
  Z.ncard_mono T₁ T₂ inter_subset_left subset_rfl

/-- Window splitting: `(a, c] = (a, b] ∪ (b, c]` for `a ≤ b ≤ c`. -/
lemma window_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Z.window a c = Z.window a b ∪ Z.window b c := by
  ext ρ
  simp only [ZeroConfig.window, mem_inter_iff, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨h, h1, h2⟩
    rcases le_or_gt ρ.im b with hb | hb
    · exact Or.inl ⟨h, h1, hb⟩
    · exact Or.inr ⟨h, hb, h2⟩
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · exact ⟨h, h1, h2.trans hbc⟩
    · exact ⟨h, lt_of_le_of_lt hab h1, h2⟩

/-- Adjacent windows `(a, b]` and `(b, c]` are disjoint. -/
lemma window_disjoint (a b c : ℝ) : Disjoint (Z.window a b) (Z.window b c) := by
  rw [Set.disjoint_left]
  rintro ρ ⟨_, _, h2⟩ ⟨_, h1, _⟩
  exact absurd h1 (not_lt.2 h2)

/-- Interval additivity of `N` (with multiplicity): `N(a, c] = N(a, b] + N(b, c]`. -/
lemma N_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : Z.N a c = Z.N a b + Z.N b c := by
  unfold ZeroConfig.N
  rw [Z.window_union hab hbc, finsum_mem_union (Z.window_disjoint a b c)
    (Z.window_finite a b) (Z.window_finite b c)]

/-- Window monotonicity: `(a, b] ⊆ (c, d]` implies `N(a, b] ≤ N(c, d]`. -/
lemma N_mono {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) : Z.N a b ≤ Z.N c d := by
  refine Z.finsum_mult_mono c d ?_ subset_rfl
  rintro ρ ⟨hρ, ha, hb⟩
  exact ⟨hρ, lt_of_le_of_lt hca ha, le_trans hb hbd⟩

end Zeta23.ZeroConfig

namespace Zeta23

/-- Classical seam facts needed to package a zero set `P` with multiplicity `mult` as a
`ZeroConfig` (shared by `ZetaSeam`, `ThmE.LSeam`, and `XiPrime.XiDerivSeam`). -/
structure ZeroSeam (P : ℂ → Prop) (mult : ℂ → ℕ) : Prop where
  one_le_mult : ∀ ρ, P ρ → 1 ≤ mult ρ
  reflect_zero : ∀ ρ, P ρ → P (reflect ρ)
  mult_reflect : ∀ ρ, P ρ → mult (reflect ρ) = mult ρ
  finite_window : ∀ T₁ T₂ : ℝ, ({ρ | P ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

/-- Build a `ZeroConfig` from a `ZeroSeam` and the strip bound `0 ≤ Re ρ ≤ 1`. -/
def ZeroSeam.toZeroConfig {P : ℂ → Prop} {mult : ℂ → ℕ} (hs : ZeroSeam P mult)
    (hstrip : ∀ ρ, P ρ → 0 ≤ ρ.re ∧ ρ.re ≤ 1) : ZeroConfig where
  carrier := {ρ | P ρ}
  mult := mult
  one_le_mult := hs.one_le_mult
  strip := hstrip
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window

end Zeta23
