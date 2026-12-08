/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization.

Zeta23/XiPrime/PrimeSide/Density.lean — generalised-coefficient prime side: the density
ν = μ + cΠ·Π_X + P_c (XiPrime.nucW), its Gram entries / traces / 𝓜, and the §5 sub-results that
need no new idea: [lem:ends] via the ν-generic lem_ends_nu (NuBound for ν), [eq:Msplit]
(bilinearity), and the three sup-bound cross terms [prop:cross](ii)–(iv).
All statements are non-asymptotic in the coefficients: they hold for every coefficient sequence
c : ℕ → ℂ, with the coefficient size entering only through S₁(c) := Σ_{N≤X} ‖c_N‖/√N.
-/
import Zeta23.XiPrime.Defs
import Zeta23.PrimeSideA

noncomputable section

open Real Filter MeasureTheory Set Finset
open scoped BigOperators

namespace Zeta23
namespace XiPrime

open PrimeSide

/-! ## Gram entries, traces and 𝓜 for the density ν = nucW cPi X c -/

/-- `G_{kl} = ∫ φ̂(τ−τ_k) φ̂(τ−τ_l) ν(τ) dτ` at abstract taper data (= `PrimeSide.GentryNu` for
`ν = nucW cPi p.X c`): the entries of [XF′]'s fixed-coefficient matrix `Mᵀ`. -/
abbrev GentryW (cPi : ℝ) (c : ℕ → ℂ) (p : Setting) (F : LocalFun) (k l : ℤ) : ℝ :=
  GentryNu (nucW cPi p.X c) p F k l

/-- `tr M̃ᵀ = L⁻¹ Σ_{k<d} G_{kk}` (shape of `PrimeSide.trGtA`). -/
def trGtW (cPi : ℝ) (c : ℕ → ℂ) (p : Setting) (F : LocalFun) : ℝ :=
  (p.L)⁻¹ * ∑ k : Fin p.d, GentryW cPi c p F k k

/-- `tr (M̃ᵀ)² = L⁻² Σ_{k,l<d} G_{kl}²` (shape of `PrimeSide.trGt2A`). -/
def trGt2W (cPi : ℝ) (c : ℕ → ℂ) (p : Setting) (F : LocalFun) : ℝ :=
  (p.L)⁻¹ ^ 2 * ∑ k : Fin p.d, ∑ l : Fin p.d, GentryW cPi c p F k l ^ 2

/-- `𝓜 = 𝓜[ν, ν]` (= `PrimeSide.MtotalNu`). -/
abbrev MtotalW (cPi : ℝ) (c : ℕ → ℂ) (p : Setting) (F : LocalFun) : ℝ :=
  MtotalNu (nucW cPi p.X c) p F

/-- `S₁(c; X) := Σ_{1≤N≤X} ‖c_N‖/√N` — the only coefficient quantity the sup-bounds see. -/
def S1 (c : ℕ → ℂ) (X : ℝ) : ℝ := ∑ N ∈ Finset.Ioc 0 ⌊X⌋₊, ‖c N‖ / Real.sqrt N

lemma S1_nonneg (c : ℕ → ℂ) (X : ℝ) : 0 ≤ S1 c X :=
  Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-! ## P_c: triangle inequality and continuity -/

/-- `|P_c(X; τ)| ≤ (1/π) S₁(c; X)` for every τ (`Pc = PcDir`). -/
theorem Pc_abs_le (X : ℝ) (c : ℕ → ℂ) (τ : ℝ) : |Pc X c τ| ≤ (1 / π) * S1 c X :=
  PcDir_abs_le X c τ

lemma Pc_continuous (X : ℝ) (c : ℕ → ℂ) : Continuous (Pc X c) :=
  PcDir_continuous X c

lemma nucW_continuous (hΓ : Zeta23.GammaFacts) {X : ℝ} (hX : 0 < X) (cPi : ℝ) (c : ℕ → ℂ) :
    Continuous (nucW cPi X c) := by
  have := hΓ.smooth.continuous; have := Zeta23.PiX_continuous hX; have := Pc_continuous X c
  unfold nucW; fun_prop

/-! ## [eq:Bdef] for ν: NuBound -/

/-- the ν-version of `B`: `B_c := (l + 4√X) + (3|cΠ − 1| + 1)√X + (1/π) S₁(c; X)`. -/
def BcW (cPi : ℝ) (c : ℕ → ℂ) (p : Setting) : ℝ :=
  Bconst p + (3 * |cPi - 1| + 1) * Real.sqrt p.X + (1 / π) * S1 c p.X

lemma l_le_BcW (cPi : ℝ) (c : ℕ → ℂ) (p : Setting) : p.l ≤ BcW cPi c p := by
  unfold BcW Bconst
  nlinarith [abs_nonneg (cPi - 1), Real.sqrt_nonneg p.X,
    mul_nonneg (show (0:ℝ) ≤ 1 / π by positivity) (S1_nonneg c p.X)]

/-- **[eq:Bdef] for ν = μ + cΠ·Π_X + P_c**: for `T ≥ T₀(λ)`, every `c`, every `τ`,
`|ν(τ)| ≤ B_c + log⁺(|τ|/4T)`.  From the ζ bound `nuX_abs_le` (H-Γ + the Chebyshev bound) by
`ν − ν_X = (cΠ−1)Π_X + (P_c − P_X)`. -/
theorem nuBoundW_eventually (hΓ : Zeta23.GammaFacts) {lam : ℝ} (hlam : 0 < lam) (cPi : ℝ) :
    ∃ T₀ : ℝ, ∀ p : Setting, p.lam = lam → T₀ ≤ p.T → ∀ c : ℕ → ℂ,
      NuBound p (BcW cPi c p) (nucW cPi p.X c) := by
  obtain ⟨T₁, hT₁⟩ := nuBound_eventually lam hΓ hlam
  obtain ⟨x₀, hx₀⟩ := PrimeSide.PX_abs_le Zeta23.Cheb.chebyshevMertens
  refine ⟨max T₁ (2 * π * Real.exp (|x₀| / lam)), fun p hplam hT c τ => ?_⟩
  have hνX := hT₁ p hplam ((le_max_left _ _).trans hT) τ
  have hlam0 : 0 < p.lam := hplam ▸ hlam
  have hX : x₀ ≤ p.X := Setting.le_X_of_T hlam0 (by rw [hplam]; exact (le_max_right _ _).trans hT)
  have hX1 : 1 ≤ p.X := by
    have hl : 0 ≤ p.l := le_trans (by positivity)
      (Setting.le_l_of_T (p := p) (l₀ := |x₀| / lam) ((le_max_right _ _).trans hT))
    simpa [Setting.X, Setting.L] using Real.one_le_exp (mul_nonneg hlam0.le hl)
  have hPi : |Zeta23.PiX p.X τ| ≤ 3 * Real.sqrt p.X :=
    (Zeta23.PiX_abs_le hX1 τ).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg τ, Real.sqrt_nonneg p.X])
  have hPX : |Zeta23.PX p.X τ| ≤ Real.sqrt p.X := hx₀ _ hX τ
  have hPc := Pc_abs_le p.X c τ
  rw [show nucW cPi p.X c τ = Zeta23.nuX p.X τ + (cPi - 1) * Zeta23.PiX p.X τ + (Pc p.X c τ - Zeta23.PX p.X τ) by
    unfold nucW Zeta23.nuX; ring]
  unfold BcW
  calc _ ≤ |Zeta23.nuX p.X τ| + |cPi - 1| * |Zeta23.PiX p.X τ| + (|Pc p.X c τ| + |Zeta23.PX p.X τ|) := by
        linarith [abs_add_three (Zeta23.nuX p.X τ) ((cPi - 1) * Zeta23.PiX p.X τ) (Pc p.X c τ - Zeta23.PX p.X τ),
          abs_mul (cPi - 1) (Zeta23.PiX p.X τ), abs_sub (Pc p.X c τ) (Zeta23.PX p.X τ)]
    _ ≤ (Bconst p + max (Real.log (|τ| / (4 * p.T))) 0) + |cPi - 1| * (3 * Real.sqrt p.X)
        + ((1 / π) * S1 c p.X + Real.sqrt p.X) := by gcongr
    _ = _ := by ring

/-! ## [lem:ends] for ν -/

/-- **[lem:ends] for ν = μ + cΠ·Π_X + P_c** (from `lem_ends_nu`): for `T ≥ T₀` and every `c`,
`|tr G̃² − 𝓜| ≤ C · L · l · log l · B_c²`,  `B_c = l + O(√X) + (1/π)Σ‖c_N‖/√N`. -/
theorem lem_ends_W {cϱ lam : ℝ} (hΓ : Zeta23.GammaFacts) (hlam : 0 < lam ∧ lam ≤ 1) (cPi : ℝ) :
    ∃ C T₀ : ℝ, ∀ (p : Setting) (F : LocalFun) (c : ℕ → ℂ), p.lam = lam → T₀ ≤ p.T →
      LocalHypsCore cϱ p F →
      |trGt2W cPi c p F - MtotalW cPi c p F|
        ≤ C * (p.L * p.l * Real.log p.l * BcW cPi c p ^ 2) := by
  obtain ⟨C, T₁, h⟩ := lem_ends_nu cϱ lam
  obtain ⟨T₂, hB⟩ := nuBoundW_eventually hΓ hlam.1 cPi
  refine ⟨C, max T₁ T₂, fun p F c hplam hT hF => ?_⟩
  have hX0 : 0 < p.X := Real.exp_pos _
  exact h p F (BcW cPi c p) (nucW cPi p.X c) hplam ((le_max_left _ _).trans hT) hF
    (nucW_continuous hΓ hX0 cPi c) (hB p hplam ((le_max_right _ _).trans hT) c)
    (l_le_BcW cPi c p)

/-- size of `B_c²` under the crude first-moment hypothesis `S₁ ≤ C₁ √X · l`:
`B_c² ≤ K · l² (1 + X)` with `K = 2(6 + 3|cΠ−1| + C₁)²`. -/
theorem BcW_sq_le {cPi C₁ : ℝ} {c : ℕ → ℂ} {p : Setting} (hl : 1 ≤ p.l) (hX : 1 ≤ p.X)
    (hC₁ : 0 ≤ C₁) (hS : S1 c p.X ≤ C₁ * Real.sqrt p.X * p.l) :
    BcW cPi c p ^ 2 ≤ 2 * (6 + 3 * |cPi - 1| + C₁) ^ 2 * (p.l ^ 2 * (1 + p.X)) := by
  have hπ := Real.pi_gt_three; have hs0 := Real.sqrt_nonneg p.X
  set s := Real.sqrt p.X; set A := |cPi - 1|; have hA : 0 ≤ A := abs_nonneg _
  have hB : BcW cPi c p ≤ (6 + 3 * A + C₁) * (p.l * (1 + s)) := by
    have h1 : (1 / π) * S1 c p.X ≤ C₁ * s * p.l :=
      (mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by linarith)]; linarith : (1 / π : ℝ) ≤ 1) (S1_nonneg _ _)).trans
        (by rw [one_mul]; exact hS)
    change p.l + 4 * s + (3 * A + 1) * s + 1 / π * S1 c p.X ≤ _
    nlinarith [mul_nonneg hA hs0, mul_nonneg hA (by linarith : (0:ℝ) ≤ p.l),
      mul_nonneg (mul_nonneg hA hs0) (by linarith : (0:ℝ) ≤ p.l - 1),
      mul_nonneg hs0 (by linarith : (0:ℝ) ≤ p.l - 1)]
  have hsq : (1 + s) ^ 2 ≤ 2 * (1 + p.X) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ p.X), sq_nonneg (1 - s)]
  calc BcW cPi c p ^ 2 ≤ ((6 + 3 * A + C₁) * (p.l * (1 + s))) ^ 2 :=
        pow_le_pow_left₀ (le_trans (by linarith) (l_le_BcW cPi c p)) hB 2
    _ = (6 + 3 * A + C₁) ^ 2 * p.l ^ 2 * (1 + s) ^ 2 := by ring
    _ ≤ (6 + 3 * A + C₁) ^ 2 * p.l ^ 2 * (2 * (1 + p.X)) := by gcongr
    _ = _ := by ring

/-! ## [eq:Msplit] for ν -/

/-- **[eq:Msplit] for ν = μ + cΠ·Π_X + P_c**: the six-term bilinear expansion, with the pole
weight riding on the Π-terms. -/
theorem eq_Msplit_W {cϱ : ℝ} (hΓ : Zeta23.GammaFacts) (cPi : ℝ) (c : ℕ → ℂ) (p : Setting)
    (F : LocalFun) (hF : LocalHypsCore cϱ p F) :
    MtotalW cPi c p F =
      Mform F.Phi p.T Zeta23.mu Zeta23.mu + Mform F.Phi p.T (Pc p.X c) (Pc p.X c)
        + 2 * Mform F.Phi p.T Zeta23.mu (Pc p.X c)
        + 2 * (cPi * Mform F.Phi p.T Zeta23.mu (Zeta23.PiX p.X))
        + 2 * (cPi * Mform F.Phi p.T (Pc p.X c) (Zeta23.PiX p.X))
        + cPi ^ 2 * Mform F.Phi p.T (Zeta23.PiX p.X) (Zeta23.PiX p.X) := by
  have hν : nucW cPi p.X c = Zeta23.mu + (fun τ => cPi * Zeta23.PiX p.X τ) + Pc p.X c := by
    funext τ; simp [nucW]
  show Mform F.Phi p.T (nucW cPi p.X c) (nucW cPi p.X c) = _
  rw [hν, Mform_trinomial hF.Phi_contDiff.continuous hF.Phi_even hΓ.smooth.continuous
    (show Continuous fun τ => cPi * Zeta23.PiX p.X τ from continuous_const.mul hF.PiX_cont) (Pc_continuous p.X c)]
  simp_rw [Mform_const_mul_right, Mform_const_mul_left]; ring

/-! ## [prop:cross] (ii)–(iv) for ν: the sup-bound terms -/

/-- **[prop:cross](iii) for P_c**: `|𝓜[P_c, Π_X]| ≤ 6 S₁(c) · L √X` (sup bounds `|P_c| ≤ S₁/π`,
`|Π_X| ≤ 3√X/T` on `I`, `∫Φ² ≤ 2πL`). -/
theorem cross_PcPi_le {cϱ : ℝ} {p : Setting} {F : LocalFun} (hF : LocalHypsCore cϱ p F)
    (hT : 0 < p.T) (c : ℕ → ℂ) :
    |Mform F.Phi p.T (Pc p.X c) (Zeta23.PiX p.X)| ≤ 6 * S1 c p.X * (p.L * Real.sqrt p.X) := by
  have hπ := Real.pi_pos; have hS := S1_nonneg c p.X; have hX0 := hF.integral_Phi_sq_le
  calc _ ≤ (1 / π) * S1 c p.X * (3 * Real.sqrt p.X / p.T) * (p.T * ∫ x, F.Phi x ^ 2) :=
        abs_Mform_le hT.le hF.Phi_contDiff.continuous (Pc_continuous p.X c) hF.PiX_cont
          hF.Phi_sq_integrable (fun τ _ => Pc_abs_le p.X c τ) (hF.PiX_le_on_I hT)
    _ ≤ (1 / π) * S1 c p.X * (3 * Real.sqrt p.X / p.T) * (p.T * (2 * π * p.L)) := by gcongr
    _ = 6 * S1 c p.X * (p.L * Real.sqrt p.X) := by field_simp; ring

end XiPrime
end Zeta23
