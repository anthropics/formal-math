/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.NumberField.Real.Norm
import QL.NumberField.Cyclo.Canonical
public import QL.NumberField.Cyclo.Integers
public import QLStatement.Base.Math.Cyclotomic
public import QLStatement.Base.Number.Ideals

/-! # The basis `1, ζ, …, ζⁿ⁻¹` of the integers of `ℚ[X]/(Xⁿ + 1)` under the canonical embedding -/

public section

namespace QL.NumberFields

open NumberField Module Polynomial

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {o : Basis (Fin n) ℤ (𝓞 K)} {σ : Fin n ≃ (K →+* ℂ)}

/-- The embedding `σ j` maps the basis `o` to the powers of the `j`-th root of `Xⁿ + 1`. -/
@[expose]
def IsPowers (o : Basis (Fin n) ℤ (𝓞 K)) (σ : Fin n ≃ (K →+* ℂ)) : Prop := ∀ j k, σ j (o k) = cycRoot n j ^ (k : ℕ)

theorem ringHom_ext_basis (o : Basis (Fin n) ℤ (𝓞 K)) {τ τ' : K →+* ℂ} (h : ∀ k, τ (o k) = τ' (o k)) : τ = τ' :=
  RingHom.ext (LinearMap.congr_fun (f := τ.toRatAlgHom.toLinearMap) (g := τ'.toRatAlgHom.toLinearMap)
    ((o.localizationLocalization ℚ (nonZeroDivisors ℤ) K).ext (by simpa using h)))

variable {a : ℕ} {ζ : K}

theorem exists_isPowers (hζ : ζ ^ n = -1) (ho : ∀ k, (o k : K) = ζ ^ (k : ℕ)) : ∃ σ, IsPowers o σ := by
  have hn : finrank ℚ K = n := by rw [← RingOfIntegers.rank, finrank_eq_card_basis o, Fintype.card_fin]
  have : NeZero n := ⟨hn ▸ finrank_pos.ne'⟩
  choose g hg using fun τ : K →+* ℂ => exists_cycRoot (z := τ ζ) (by rw [← map_pow, hζ, map_neg, map_one])
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2
    ⟨fun τ τ' e => ringHom_ext_basis o fun k => by rw [ho, map_pow, map_pow, ← hg, ← hg, e], by
      simp [Embeddings.card, hn]⟩)
  exact ⟨e.symm, fun j k => by rw [ho, map_pow, ← hg]; exact congrArg (cycRoot n · ^ _) (e.apply_symm_apply j)⟩

theorem exists_powers [IsCyclotomicExtension {2 ^ (a + 1)} ℚ K] (hζ : IsPrimitiveRoot ζ (2 ^ (a + 1)))
    (hn : n = 2 ^ a) :
    ∃ (o : Basis (Fin n) ℤ (𝓞 K)) (σ : _), (∀ k, (o k : K) = ζ ^ (k : ℕ)) ∧ IsPowers o σ := by
  subst hn
  obtain ⟨o, ho⟩ := exists_basis_pow hζ
  replace ho (k) : (o k : K) = ζ ^ (k : ℕ) := congrArg _ (ho k)
  obtain ⟨σ, h⟩ := exists_isPowers ((hζ.pow (by positivity) (pow_succ ..)).eq_neg_one_of_two_right) ho
  exact ⟨o, σ, ho, h⟩

/-- In `ℚ[X]/(Xⁿ + 1)` itself the coordinates in this basis are the coefficients. -/
theorem exists_powers_negacyclic [Fact (Irreducible (X ^ n + 1 : ℚ[X]))] (hn : n = 2 ^ a) :
    ∃ (o : Basis (Fin n) ℤ (𝓞 (Negacyclic ℚ n))) (σ : _), IsPowers o σ ∧ ∀ x, element o x = ofCoefficients x := by
  have : NeZero n := ⟨hn ▸ by positivity⟩
  have hζ : zeta ℚ n ^ 2 ^ a = -1 := hn ▸ zeta_pow_card
  have := isCyclotomic_of_pow hζ (Negacyclic.finrank_eq.trans hn)
  obtain ⟨o, σ, ho, h⟩ := exists_powers (isPrimitiveRoot_of_pow hζ) hn
  exact ⟨o, σ, h, fun x => by simp [element, Negacyclic.ofCoefficients_eq_sum, ho, Algebra.smul_def]⟩

namespace IsPowers

variable (h : IsPowers o σ)
include h

omit [NumberField K] in
theorem ev_sum (u : Fin n → ℝ) (j) :
    (∑ k, u k • ι₀ (o k : K) : RealAlgebra K).ev (σ j) = ∑ k, u k * cycRoot n j ^ (k : ℕ) := by
  simp only [RealAlgebra.ev_sum, RealAlgebra.ev_smul, RealAlgebra.ev_emb, h j _]

/-- The canonical norm is `√n` times the Euclidean norm of the vector of coefficients. -/
theorem norm_sum (u : Fin n → ℝ) :
    ‖(∑ k, u k • ι₀ (o k : K) : RealAlgebra K)‖ = √n * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ _)‖ := by
  have : NeZero n := ⟨fun e => (σ.symm (Classical.arbitrary _)).pos.ne' e⟩
  rw [← norm_canon, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), RealAlgebra.norm_sq_eq_sum_ev, ← σ.sum_comp,
    EuclideanSpace.norm_sq_eq]
  simp [h.ev_sum, canon]

theorem canonicalNorm_sum (x : Fin n → ℚ) : canonicalNorm (∑ k, x k • (o k : K)) = √n * √(∑ k, (x k : ℝ) ^ 2) := by
  simpa [← norm_emb, emb_rat_smul, EuclideanSpace.norm_eq, ← Rat.norm_cast_real] using h.norm_sum fun k => x k

end IsPowers

end QL.NumberFields
