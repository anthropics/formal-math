/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.WeylLattice.Basic
import QL.Lattice.Hermitian.Rational
import QL.NumberField.Ideal.Basic
import QL.Lattice.Hermitian.Degree.Additivity

/-! # The Weyl module of `ℤ^δ` is the coSchur functor of [ABW82] (Overview; the text after Definition 15.10) -/

public section

namespace QL

open Matrix Finset

variable {δ l : ℕ}

/-- Having the same rows is an equivalence relation on tableaux. -/
private def Filling.rows (δ : ℕ) (c : Fin l → ℕ) : Setoid (Filling δ c) where
  r := RowEquiv
  iseqv :=
    { refl _ := ⟨1, fun _ => rfl, rfl⟩
      symm := by
        rintro _ T ⟨σ, rows, rfl⟩
        exact ⟨σ.symm, fun b => (rows _).symm.trans (by rw [σ.apply_symm_apply]), by ext; simp⟩
      trans := by
        rintro _ _ T ⟨σ, rows, rfl⟩ ⟨τ, rows', rfl⟩
        exact ⟨σ.trans τ, fun b => (rows' _).trans (rows b), rfl⟩ }

/-- The tensor product `⨂_k D_(ν_k) ℤ^δ` of the divided powers for the rows, embedded by comultiplication in the tensor
power of `ℤ^δ` with one factor for each box: the tensors that are symmetric within each row. -/
private def dividedPowers (δ : ℕ) (c : Fin l → ℕ) : Submodule ℤ (Filling δ c → ℤ) where
  carrier := {w | ∀ T T', T.RowEquiv T' → w T = w T'}
  zero_mem' _ _ _ := rfl
  add_mem' h h' T T' same := congrArg₂ (· + ·) (h T T' same) (h' T T' same)
  smul_mem' n _ h T T' same := congrArg (n • ·) (h T T' same)

/-- [ABW82, Definition II.1.3]: `K_ν(ℤ^δ)` is the image of the divided powers under the multiplication in the exterior
algebra, column by column; the columns are ordered from right to left, as in `𝒯_ν`. -/
private def coSchur (ν : Shape δ) : Submodule ℤ (Tab ν → ℤ) :=
  (dividedPowers δ ν.len).map (Fintype.linearCombination ℤ Filling.vec)

variable {ν : Shape δ}

private theorem bVec_mem_coSchur (Q : Tab ν) : bVec Q ∈ coSchur ν := by
  classical
  refine ⟨fun T => if T.RowEquiv Q.filling then 1 else 0, fun T T' same => if_congr ?_ rfl rfl, ?_⟩
  · exact ⟨(Filling.rows δ _).trans ((Filling.rows δ _).symm same), (Filling.rows δ _).trans same⟩
  · simp [Fintype.linearCombination_apply, bVec, sum_filter]

private theorem cast_mem_V {y : Tab ν → ℤ} (hy : y ∈ coSchur ν) : (fun A => (y A : ℚ)) ∈ V ν ℚ := by
  classical
  obtain ⟨w, symmetric, rfl⟩ := hy
  let cast : (Tab ν → ℤ) →ₗ[ℤ] Tab ν → ℚ := (Algebra.linearMap ℤ ℚ).compLeft _
  change cast _ ∈ _
  rw [Fintype.linearCombination_apply, sum_partition (Filling.rows δ _), map_sum]
  refine sum_mem fun q _ => ?_
  obtain ⟨T₀, rfl⟩ := q.exists_rep
  have class_sum : ∑ T with Quotient.mk (Filling.rows δ _) T = ⟦T₀⟧, w T • T.vec =
      w T₀ • ∑ T : Filling δ ν.len with T.RowEquiv T₀, T.vec := by
    rw [smul_sum]
    exact sum_congr (filter_congr fun _ _ => Quotient.eq) fun T hT => by rw [symmetric T T₀ (mem_filter.1 hT).2]
  rw [class_sum, map_smul]
  exact zsmul_mem (T₀.sum_rowEquiv_mem_VW ν.len_le) _

private theorem mem_weylLattice_iff_coSchur {𝕜 : Type} [RCLike 𝕜] (h : Metric ℚ (Fin δ) 𝕜) {x : Tab ν → ℚ} :
    x ∈ (weylLattice ν (.free h)).carrierModule ↔ ∃ y ∈ coSchur ν, x = fun A => (y A : ℚ) := by
  have coordinates (hx : x ∈ V ν ℚ) : x ∈ (weylLattice ν (.free h)).carrierModule ↔ ∀ Q : SST ν,
      ∃ n : ℤ, n = x Q.1 := by
    simpa only [HermitianLattice.free, idealPow, one_pow, prod_const_one, ← isIntegral_iff_mem_one,
      isIntegral_rat] using
      mem_weylLattice_ofIdeals (h := h) (fun _ => one_ne_zero) hx
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := SsCoord.exists_eq hx.2
    choose n hn using (SsCoord.forall_mem_iff (fun _ => (Int.castAddHom ℚ).range) z).1 ((coordinates hx.2).1 hx)
    refine ⟨∑ Q : SST ν, n Q • bVec Q.1, sum_mem fun Q _ => Submodule.smul_mem _ _ (bVec_mem_coSchur _), ?_⟩
    ext A
    simp [mulVec, dotProduct, bMat, ← hn, mul_comm]
  · rintro ⟨y, hy, rfl⟩
    exact (coordinates (cast_mem_V hy)).2 fun Q => ⟨_, rfl⟩

/-- PAPER. P01, after Definition 15.10, and the Overview (integral forms): `L_ν(ℤ^δ)` is `K_ν(ℤ^δ)` of [ABW82,
Definition II.1.3], the image of the tensors `w` that are symmetric within each row under the multiplication in the
exterior algebra, column by column; compare Lemma 20.10. -/
theorem mem_weylLattice_free {𝕜 : Type} [RCLike 𝕜] (h : Metric ℚ (Fin δ) 𝕜) {x : Tab ν → ℚ} :
    x ∈ (weylLattice ν (.free h)).carrierModule ↔ ∃ w : Filling δ ν.len → ℤ, (∀ T T', T.RowEquiv T' → w T = w T') ∧
      x = fun A => ((∑ T, w T • T.vec) A : ℚ) :=
  (mem_weylLattice_iff_coSchur h).trans
    ⟨by rintro ⟨_, ⟨w, symmetric, rfl⟩, e⟩; exact ⟨w, symmetric, e⟩,
      fun ⟨w, symmetric, e⟩ => ⟨_, ⟨w, symmetric, rfl⟩, e⟩⟩

end QL
