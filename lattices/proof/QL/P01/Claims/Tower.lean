/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Theorems.ExactTheoremA
import QL.P01.RankTwoQueryBits
import QL.NumberField.RealSubfield.PrimeTwo

/-! # Section 14.3 (Running time), Remarks 23.7 and 23.10 -/

public section

open scoped ENNReal

namespace QL.Remarks

open Approx RankTwo NumberField

/-- PAPER. Section 14.3, Running time, first sentence: the rank-two oracle is called on inputs whose bit length is
bounded in terms of `N`, `δ` and `η` alone. The second sentence is Lemma 23.6 (`Part3.TowerTimes`). -/
theorem plane_inputs [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] : ∃ B : ℕ → ℕ → ℚ → ℕ,
    ∀ (k δ : ℕ) (η : ℚ) (U : LatData (EN k) (Fin δ)), ParOk (2 ^ k, δ, η) →
      (approx U η).Asks ⊤ (Sum.elim ⊤ fun q => q.bits ≤ B k δ η) := by
  have bound (k δ : ℕ) (η : ℚ) : ∃ b, ∀ U : LatData (EN k) (Fin δ), ParOk (2 ^ k, δ, η) →
      (approx U η).Asks ⊤ (Sum.elim ⊤ fun q => q.bits ≤ b) := by
    by_cases ok : ParOk (2 ^ k, δ, η)
    · obtain ⟨n, hn⟩ := (par_for ok).theta.pow.exists_nat (mod_cast (par k δ η).one_le)
      exact ⟨_, fun U _ => (approx_asks U ok).mono fun
        | .inl _ => fun _ => trivial
        | .inr _ => fun query => Descent.Par.IsQuery.bits_le_of_eq query (n := n) (mod_cast hn)⟩
    · exact ⟨0, fun _ => (absurd · ok)⟩
  choose B bound using bound
  exact ⟨B, bound⟩

/-- PAPER. Remark 23.7: the constants are the closed numbers of `QL.Const`, with the conditions for which they are
chosen: `C₁ = 17` (item 1); `C_z`, `C_c`, `C_m`, `C_M` as in Section 16.2 (items 2 and 6); `C_a` (item 3); `C_Θ` (item
4) and the constant in (22.1), where `D` occurs only as `log log D` (item 5, first reason). For given `N`, `δ`, `η` the
numbers `m_c`, `M`, `D`, `Θ`, `c_Q = 22 log Θ` can be chosen in this order. -/
theorem order_of_constants : (∀ N m, Theta0 N m = 17 * N * √(Real.log (2 * N * m))) ∧ Const.boot.Good ∧
    (6 ≤ Const.Ca ∧ 2 * Real.exp (1 + 16 * Const.Cc) ≤ Const.Ca) ∧
    (∀ (N δ D : ℕ) (Θ : ℝ), 1 ≤ N → 2 ≤ δ → 4 ≤ D → Near Θ (Delta N δ D ^ Const.CTheta) →
      (87 / 4 * Delta N δ D ^ (87 / 4 : ℝ) ≤ Θ ^ (1 / 8 : ℝ) ∧
        ∀ a₀ : ℝ, Near a₀ (Const.Ca * Theta0 N N ^ 4) → 2 ^ δ ^ 2 * a₀ ≤ Θ) ∧
        22 * Real.log Θ ≤ Const.CQ * (Real.log (2 * N) + δ ^ 2 + Real.log (Real.log D))) ∧
    ∀ (N δ : ℕ) (η : ℝ), 1 ≤ N → 2 ≤ δ → 0 < η → η ≤ 1 → ∀ mc M : ℕ, Near mc (Boot.mcBound Const.Cm N δ η) →
      Near M (Real.exp (Const.CM * Boot.bigL N δ η)) → ∀ Θ : ℝ, Near Θ (Delta N δ (16 * tau δ * M) ^ Const.CTheta) →
        ∃ P : Boot.Setting Const.boot N δ η, P.mc = mc ∧ P.M = M ∧ P.cQ = 22 * Real.log Θ := by
  refine ⟨fun _ _ => rfl, Const.boot_good, ⟨Const.six_le_Ca, Const.le_Ca⟩, fun N δ D Θ hN hδ hD hΘ => ?_,
    fun N δ η hN hδ pos le mc M hmc hM Θ hΘ => ⟨Const.setting hN hδ pos le hmc hM hΘ, rfl, rfl, rfl⟩⟩
  have root := Const.root_le hN hδ hD hΘ.le
  have cQ := Const.cQ_le hN hδ hD (le_trans (by norm_num) Const.le_CTheta) hΘ
  exact ⟨⟨root, fun _ ha => Const.two_pow_mul_le_theta hN hδ hD ha hΘ⟩, Const.CQ_eq ▸ cQ.2⟩

/-- PAPER. Remark 23.7, the second and the third reason: `c(l)` is the same for all choices of `c_Q`; the bound (17.5)
holds whatever the rank-two oracle answers and contains only `N`, `δ` and `C_c`; `a₀` is a function of `N` and `C_a`. -/
theorem order_reasons [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] :
    (∀ N δ η (P P' : Boot.Setting Const.boot N δ η) l, P.c l = P'.c l) ∧
    (∀ k δ (U : LatData (EN k) (Fin δ)) η, ParOk (2 ^ k, δ, η) → (approx U η).Sure ⊤ fun o =>
      Real.log o.a ≤ 2 * U.lat.polygonOf (U.lat.satSet o.𝒲) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * δ ^ 2) ∧
    ∀ N ≥ 1, Near (a0 N) (Const.Ca * Theta0 N N ^ 4) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ U _ ok => (approx_spec ok U).mono fun _ => And.right, fun _ => near_a0⟩

/-- PAPER. Remark 23.10: the properties of the rings `𝒪_N` that are listed there; the quadratic extensions are as in
Lemma 23.1 (a). -/
theorem ring_properties (k : ℕ) : IsTotallyReal (EN k) ∧
    (∃ b : Module.Basis (Fin (2 ^ k)) ℤ (ON k), (∀ i j, i ≠ j → Algebra.trace ℚ (EN k) (b i * b j) = 0) ∧
      ∀ (v : Place (EN k)) j, |v (b j)| ≤ 2) ∧
    (Module.finrank (EN k) (EN (k + 1)) = 2 ∧ Function.Bijective fun x : ON k × ON k =>
      algebraMap _ (ON (k + 1)) x.1 + algebraMap _ _ x.2 * thetaO (k + 1) 1) ∧
    ∃ p : Ideal (ON k), p.IsPrime ∧ Ideal.absNorm p = 2 := by
  refine ⟨inferInstance, ⟨thetaInt k, fun i j h => ?_, fun v j => by simpa using abs_theta_le v j⟩,
    ⟨finrank_tower k, (ring_tower k).1⟩, prime2 k, inferInstance, absNorm_prime2 k⟩
  have := tr_theta_mul k i j
  rw [ite_eq_right h, tr_apply] at this
  simpa using this

end QL.Remarks
