/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartOne
import QL.Named.PartThree
import QL.P01.Zero.Total.End

/-! # Paper 1, Corollary 9.9 by the first paragraph of its proof, of named programs -/

namespace QL.ModuleLattices

open Crypto IntLat

extract exists_stopsOnSteps

/-- The quantum program that executes `F`, `A₀` and `A₁`, and its constant. -/
def stepCounter (F : Prog (Adjoin (Adjoin Empty)) Empty) (C₀ : ℕ) (C : ℕ → ℕ) (A₀ A₁ : Prog Empty Empty) (C₁ : ℕ)
    (e₀ : ℕ × ℕ) (e : ℕ) : Prog Empty Empty × ℕ :=
  let x := exists_stopsOnSteps.xdata F C₀ C A₀ A₁ C₁ e₀ e
  (x.1.prog, x.2)

/-- Corollary 9.9 under «Assume (Sampler)», with the stop on the total number of steps. -/
theorem firstStop_named : FirstStop stepCounter := fun _ C₀ F C A₀ A₁ C₁ e₀ e thm hyp => by
  dsimp only [stepCounter]
  exact exists_stopsOnSteps.xby _ _ _ _ F C₀ C A₀ A₁ C₁ e₀ e _ thm hyp

/-- The same for the program Find of Theorem A and the programs `𝒜₀`, `𝒜₁` of Corollary 1.5; nothing is assumed. -/
theorem firstStop_paper_named :
    let 𝒜₀ := oraclePair.1.prog; let 𝒜₁ := oraclePair.2.1.prog
    let C := oraclePair.2.2.1; let e₀ := oraclePair.2.2.2.1; let e := oraclePair.2.2.2.2
    let x := stepCounter finder.1.oracle verifyConst finderConst 𝒜₀ 𝒜₁ C (0, e₀) e
    StopsOnSteps finder.1.oracle verifier verifyConst 𝒜₀ 𝒜₁ (0, e₀) e x.1 x.2 :=
  firstStop_named _ _ _ _ _ _ _ _ _ theoremA_named hypSampler_named.2

end QL.ModuleLattices

#named
