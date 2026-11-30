/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Amplitude
import QL.Quantum.Stages.Rules.Forms
import QL.Quantum.Built.Estimate.Staged

/-! # Paper 3, Fact A.3 with the exact Fourier transform -/

public section

namespace QL.P03

open Matrix Ket Crypto.Quantum Real
open scoped Kronecker

/-- On registers in a basis state, the circuit is a trial. -/
private theorem hasLaw_trial {W Y : Type} [Fintype W] [DecidableEq W] {r : ℕ} {R : Caller W r Y} {zero : W} {μ : PMF Y}
    (h : R.HasLaw (ket zero) μ) : (R.trial zero).HasLaw μ := fun y => by
  classical
  have start (p : R.T × (Fin r → W)) : (R.trial zero).amp p = Caller.after R.circuit (ket zero) p := by
    refine ((congrFun₂ (Staged.mat_map_seq ..) p ()).trans ?_ :)
    simp [Caller.after, tensorOfFamily_single, mulVec, dotProduct, Fintype.sum_prod_type, ket, Pi.single_apply]
  have seen (t) : ‖(Caller.reduced (Caller.after R.circuit (ket zero))).mat t ()‖ ^ 2 =
      ∑ v, ‖Caller.after R.circuit (ket zero) (t, v)‖ ^ 2 := by
    simp [Caller.reduced, Real.sq_sqrt (nsq_nonneg _), ← nsq.eq_1]
  rw [h y]
  refine .trans (tsum_congr fun t => ?_) ENNReal.tsum_prod'.symm
  rw [tsum_fintype]
  change ite _ (ENNReal.ofReal (‖(Caller.reduced _).mat t ()‖ ^ 2)) _ = ∑ v, ite (y = R.out t) _ _
  rw [seen, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← start]

/-- PAPER. P03 Fact A.3, for `T = 2^l`: `𝒜` is any unitary, the fixed qubit is the first one, and `zero` is the state
`|0⟩` of the others. This is `AE.le_pr_close`, read on the circuit; the last sentence of the fact is
`AE.circuit_consists`. -/
theorem exactEstimation (l : ℕ) (W : Type) [Fintype W] [DecidableEq W] (zero : W)
    (𝒜 : Matrix.unitaryGroup (Bool × W) ℂ) :
    let a₀ := ∑ w, ‖𝒜 (true, w) (false, zero)‖ ^ 2
    let A := Staged.step (𝒜.1.submatrix (Prod.map id (· 0)) (Prod.map id fun r : Fin 1 → W => r 0))
    let F := Staged.step (.of fun j k : AE.Ctl l × Unit => ((√(2 ^ l) : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(k.1 0 * j.1 0)))
    ∃ μ, ((AE.circuit A false zero id F).trial zero).HasLaw μ ∧ 8 / π ^ 2 ≤
      μ.prob {y | |sin (π * y.val / 2 ^ l) ^ 2 - a₀| ≤ 2 * π * √(a₀ * (1 - a₀)) / 2 ^ l + π ^ 2 / (2 ^ l) ^ 2} := by
  intro a₀ A F
  have unitary : IsUnitary 𝒜.1 := 𝒜.2.1
  have call : A.mat = Hole.atReg 0 𝒜.1 := by
    ext p q
    simp [A, Hole.atReg, Fin.eq_zero, Prod.map]
  have exact : F.mat = (1 : ℂ) • (fourierMatrix (2 ^ l) (Fin 1) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    ext j k
    simp [F, fourierMatrix, dotProduct]
  have law := AE.hasLaw_circuit (s₀ := false) (zero := zero) (good := id) call unitary (nsq_ket zero)
    ⟨1, norm_one, exact⟩ (IsUnitary.kronecker (fourierMatrix_isometry ..) .one)
  refine ⟨_, hasLaw_trial law, ?_⟩
  have close := AE.le_pr_close (N := Unit) (l := l) (z := (false, zero)) (good := fun s => s.1) unitary
  have amp : AE.amp 𝒜.1 (false, zero) (fun s => s.1) = a₀ := by
    simp [AE.amp, a₀, weight, Finset.sum_filter, Fintype.sum_prod_type]
  rw [amp] at close
  rw [tensorOfTwo_single, tensorOfTwo_single]
  exact close

end QL.P03
