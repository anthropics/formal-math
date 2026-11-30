/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Query

/-! TRUSTED; no machine here. Paper 2: idealized runs of Algorithm 14.1 with a state, which counts samples or queries or
is the state of the oracle. -/

public section

namespace QL.P02.Rand

open End

variable {n : ℕ} {ω α : Type}

/-- A sample from `μ`; the state changes by `f`. -/
@[expose] noncomputable def sample (f : ω → ω) (μ : PMF α) : StateT ω PMF α := fun m => μ.map (·, f m)

/-- Exact samples in a run with a state, which changes by `tick k` when `k` samples are drawn. Uniform bits, which
Algorithm 14.1 does not draw, leave it unchanged. -/
@[expose] noncomputable def stateDraws (n : ℕ) (tick : ℕ → ω → ω) : Draws (StateT ω PMF) n where
  step _ := pure
  reduce B := pure (redOf B)
  orth G L := pure (gsFrom G L)
  bit := sample id (exact n).bit
  bits p := sample id ((exact n).bits p)
  cols B s C := sample (tick n) ((exact n).cols B s C)
  zetas := sample (tick (n - 1)) (exact n).zetas
  unif a := sample (tick 1) ((exact n).unif a)
  bern θ := sample (tick 1) ((exact n).bern θ)
  bernW τ := sample (tick 1) ((exact n).bernW τ)
  hnf d := sample (tick (n.choose 2)) ((exact n).hnf d)

/-- The course of the idealized query procedure on `(B, s, σ)`, if oracle and test draw the valid answer and the next
state by `valid`, from the state `m` on. -/
@[expose] noncomputable def probeFrom (valid : ω → IMat n → PMF (Option (QVec n) × ω)) (m : ω) (B : QMat n) (s : ℚ)
    (σ : ℝ) : PMF (Run n) :=
  (course (stateDraws n fun _ => id) (sample id (noiseLaw n s σ)) (fun H m => valid m H) B s m).map Prod.fst

end QL.P02.Rand
