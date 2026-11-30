/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Comb.Sums
public import QL.Prob.Pmf.Pi
import QL.Prob.Distance.Rules
import QL.Num.Real.Error
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.ZMod.ValMinAbs
public import PaperDetails.Common.Parties

/-! # The calculus of advantages: hybrids, averaging, guessing -/

public section

namespace QL.Cryptography

variable {X Y C ι : Type} {ε : ℝ}

/-! ## The probability of acceptance -/

section
variable (μ ν : PMF Bool)

theorem acc_nonneg : 0 ≤ acceptProbability μ := μ.pr_nonneg _
theorem acc_le_one : acceptProbability μ ≤ 1 := μ.pr_le_one _
@[fun_prop] theorem bdd_acc (G : C → PMF Bool) : PMF.Bdd fun c => acceptProbability (G c) := .pr ..
theorem abs_acc_sub_le_tv : |acceptProbability μ - acceptProbability ν| ≤ μ.totalVariation ν := μ.abs_pr_sub_le_tv ν _
theorem abs_acc_sub_le_one : |acceptProbability μ - acceptProbability ν| ≤ 1 :=
  (abs_acc_sub_le_tv ..).trans (μ.tv_le_one ν)
@[simp] theorem acc_pure (b : Bool) : acceptProbability (.pure b) = if b then 1 else 0 := by
  cases b <;> simp [acceptProbability, PMF.real]
theorem acc_bind (P : PMF X) (D : X → PMF Bool) :
    acceptProbability (P.bind D) = P.expectation fun x => acceptProbability (D x) := P.pr_bind D _
theorem acc_map (P : PMF X) (f : X → Bool) : acceptProbability (P.map f) = P.prob {x | f x} := P.pr_map f _
@[simp] theorem acc_not : acceptProbability (μ.map not) = 1 - acceptProbability μ := by
  rw [acc_map, acceptProbability, ← PMF.pr_compl]
  congr
  ext
  simp
@[simp] theorem acc_beq_true : acceptProbability (μ.map (· == true)) = acceptProbability μ := by
  rw [acc_map]
  simp [acceptProbability]
@[simp] theorem acc_beq_false : acceptProbability (μ.map (· == false)) = 1 - acceptProbability μ := by
  rw [← acc_not]
  congr
  ext b
  cases b <;> rfl

theorem acc_uniform_bind [Fintype ι] [Nonempty ι] (G : ι → PMF Bool) :
    acceptProbability ((PMF.uniformOfFintype ι).bind G) = (∑ i, acceptProbability (G i)) / Fintype.card ι := by
  rw [acc_bind, PMF.ex_uniform_eq_div]

theorem acc_fair_bind (G : Bool → PMF Bool) :
    acceptProbability (fair.bind G) = (acceptProbability (G true) + acceptProbability (G false)) / 2 := by
  simp [fair, acc_uniform_bind]

end

/-- A common first step: the signed advantages average. -/
theorem acc_bind_sub (μ : PMF C) (G G' : C → PMF Bool) :
    acceptProbability (μ.bind G) - acceptProbability (μ.bind G') =
      μ.expectation fun c => acceptProbability (G c) - acceptProbability (G' c) := by
  rw [acc_bind, acc_bind, PMF.HasEx.ex_sub]

theorem abs_acc_bind_sub_le (μ : PMF C) (G G' : C → PMF Bool) :
    |acceptProbability (μ.bind G) - acceptProbability (μ.bind G')| ≤
      μ.expectation fun c => |acceptProbability (G c) - acceptProbability (G' c)| :=
  acc_bind_sub μ G G' ▸ PMF.HasEx.abs_ex_le

/-! ## Distinguishers -/

section
variable (D D' : X → PMF Bool) (P P' P'' : PMF X)

theorem adv_le_one : testAdvantage D P P' ≤ 1 := abs_acc_sub_le_one ..
theorem abs_adv_le_one : |testAdvantage D P P'| ≤ 1 := (abs_abs _).trans_le (adv_le_one ..)
@[fun_prop] theorem bdd_adv (D : C → X → PMF Bool) (P P' : C → PMF X) :
    PMF.Bdd fun c => testAdvantage (D c) (P c) (P' c) :=
  ⟨1, fun _ => abs_adv_le_one ..⟩
theorem adv_comm : testAdvantage D P P' = testAdvantage D P' P := abs_sub_comm ..
theorem adv_triangle : testAdvantage D P P'' ≤ testAdvantage D P P' + testAdvantage D P' P'' := abs_sub_le ..
theorem adv_le_tv : testAdvantage D P P' ≤ P.totalVariation P' := (abs_acc_sub_le_tv ..).trans (P.tv_bind_left P' D)

theorem adv_map (f : Y → X) (P P' : PMF Y) :
    testAdvantage D (P.map f) (P'.map f) = testAdvantage (fun y => D (f y)) P P' := by
  simp only [testAdvantage, Cryptography.signedAdvantage, PMF.bind_map, Function.comp_def]

/-- The distinguisher is replaced by a close one. -/
theorem adv_le_add {D D' : X → PMF Bool} (h : ∀ x, (D' x).totalVariation (D x) ≤ ε) (P P' : PMF X) :
    testAdvantage D P P' ≤ testAdvantage D' P P' + (ε + ε) := by
  have close (P : PMF X) : |acceptProbability (P.bind D') - acceptProbability (P.bind D)| ≤ ε :=
    (abs_acc_sub_le_tv ..).trans (PMF.tv_bind_le_of_forall fun x _ => h x)
  unfold testAdvantage Cryptography.signedAdvantage
  grind [close P, close P']

theorem adv_hybrid_le {H : ℕ → PMF X} {n : ℕ} (h : ∀ i < n, testAdvantage D (H i) (H (i + 1)) ≤ ε) :
    testAdvantage D (H 0) (H n) ≤ n * ε :=
  abs_sub_le_mul_of_steps (a := fun i => acceptProbability ((H i).bind D)) h

variable (μ : PMF C) (F F' : C → PMF X)

/-- Common parameters. -/
theorem adv_bind_le_ex :
    testAdvantage D (μ.bind F) (μ.bind F') ≤ μ.expectation fun c => testAdvantage D (F c) (F' c) := by
  simpa only [testAdvantage, Cryptography.signedAdvantage, PMF.bind_bind] using abs_acc_bind_sub_le ..

end

/-! ## Guessing a bit -/

theorem acc_guess (G : Bool → PMF Bool) :
    acceptProbability (fair.bind fun b => (G b).map (· == b)) =
      1 / 2 + (acceptProbability (G true) - acceptProbability (G false)) / 2 := by
  rw [acc_fair_bind, acc_beq_true, acc_beq_false]; ring

theorem guessAdv_eq (G : Bool → PMF Bool) :
    guessAdvantage G = |acceptProbability (G true) - acceptProbability (G false)| / 2 := by
  rw [guessAdvantage, acc_guess, add_sub_cancel_left, abs_div, abs_two]

theorem guessAdv_eq_adv (D : X → PMF Bool) (P : Bool → PMF X) :
    guessAdvantage (fun b => (P b).bind D) = testAdvantage D (P true) (P false) / 2 := guessAdv_eq _

section
variable (enc : Bool → Y → PMF X) (D : X → PMF Bool)

/-- The test for keys that encrypts a fair bit with its input and accepts if `D` finds the bit. -/
@[expose] noncomputable def guessing (k : Y) : PMF Bool := fair.bind fun b => ((enc b k).bind D).map (· == b)

theorem abs_acc_guessing (ν : PMF Y) :
    |acceptProbability (ν.bind (guessing enc D)) - 1 / 2| =
      testAdvantage D (ν.bind (enc false)) (ν.bind (enc true)) / 2 := by
  have bit_first : ν.bind (guessing enc D) = fair.bind fun b => ((ν.bind (enc b)).bind D).map (· == b) := by
    simp only [PMF.bind_bind, PMF.map_bind ν]
    exact PMF.bind_comm ..
  rw [bit_first, adv_comm]
  exact guessAdv_eq_adv D fun b => ν.bind (enc b)

/-- Encryption with a pseudorandom key: with keys from `ν₀`, the views for both bits are close to `ρ`. -/
theorem adv_le_adv_guessing (ν : PMF Y) {ν₀ : PMF Y} {ρ : PMF X} (h : ∀ b, (ν₀.bind (enc b)).totalVariation ρ ≤ ε) :
    testAdvantage D (ν.bind (enc false)) (ν.bind (enc true)) / 2 ≤ testAdvantage (guessing enc D) ν ν₀ + ε := by
  have hidden : |acceptProbability (ν₀.bind (guessing enc D)) - 1 / 2| ≤ ε := by
    grw [abs_acc_guessing, adv_le_tv, PMF.tv_triangle _ ρ, h, PMF.tv_comm, h, add_self_div_two]
  exact (abs_acc_guessing ..).ge.trans ((abs_sub_le ..).trans (add_le_add le_rfl hidden))

end

end QL.Cryptography
