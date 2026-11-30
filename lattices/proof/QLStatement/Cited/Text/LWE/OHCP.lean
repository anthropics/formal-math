/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Marks
public import QLStatement.Base.Routines.Draw

/-! TRUSTED; no machine here. The algorithms of [PRS17, Lemma 4.2 and Proposition 4.4] for the oracle comparison problem
and the oracle hidden center problem, with the parameters of the proofs in the full version of June 4, 2020 (the version
of 2017 has others). A line `[2017, 4, n, j]` belongs to the statement `4.n` of [PRS17]; the year keeps it apart from
the lines of the papers that call these texts. -/

public section

namespace QL.OHCP

open Real Cryptography Process

/-! ## Lemma 4.2; the confidence parameter is `K` -/

/-- `λ` of the proof of Lemma 4.2: the function `h` is computed within `1/λ`, a quarter of the gap. -/
@[expose] def prec (K : ℕ) : ℕ := 4 * K ^ 2 * (1 + 100 * K * Nat.clog 2 K)

/-- `t_max = 100 κ log(κ λ)`; here and below a logarithm is rounded up to `⌈log₂⌉`. -/
@[expose] def tmax (K : ℕ) : ℕ := 100 * K * Nat.clog 2 (K * prec K)

/-- `1/Δ = 100 κ λ t_max` -/
@[expose, irreducible] def grid (K : ℕ) : ℕ := 100 * K * prec K * tmax K

/-- `T = ⌊t_max/Δ⌋` -/
@[expose, irreducible] def last (K : ℕ) : ℕ := grid K * tmax K

/-- `N = 500² t_max² κ λ² log T` -/
@[expose, irreducible] def reps (K : ℕ) : ℕ := 500 ^ 2 * tmax K ^ 2 * K * prec K ^ 2 * Nat.clog 2 (last K)

section
variable {X : Type}

/-- The oracle is called `N` times on `q`; the result is the fraction of the answers `1`. -/
@[expose] def freq (N : ℕ) (q : X) : Text (functionInterface X Bool) ℚ := do
  let l ← (List.range N).mapM fun _ => put (S := functionInterface X Bool) q
  step [2017, 4, 2, 1] ((l.count true : ℚ) / N)

/-- The number (4.3), from the fractions `p_0, …, p_T`. -/
@[expose] def peak (K : ℕ) (p : List ℚ) : ℚ :=
  ((List.range (last K + 1)).map fun i : ℕ => (1 + (i : ℚ) / grid K) * |p.getD i 0 - p.getD (last K) 0|).foldr max 0

/-- The approximation to `h(s)` for the oracle `𝒪(x, ·)`. -/
@[expose] def height (K : ℕ) (x : X) : Text (functionInterface (X × ℕ) Bool) ℚ := do
  let p ← (List.range (last K + 1)).mapM fun i => freq (reps K) (x, i)
  step [2017, 4, 2, 2] (peak K p)

/-- The algorithm of Lemma 4.2 for the oracles `𝒪(x₁, ·)` and `𝒪(x₂, ·)`; `true` is YES. -/
@[expose] def compare (K : ℕ) (x₁ x₂ : X) : Text (functionInterface (X × ℕ) Bool) Bool := do
  let h₁ ← height K x₁
  let h₂ ← height K x₂
  step [2017, 4, 2, 3] (decide (h₁ + 2 / prec K < h₂))

end

/-! ## Proposition 4.4: the guided random walk -/

/-- The oracle: a point and a multiple of `Δ`; one bit. -/
abbrev sig (k : ℕ) : Interface := functionInterface ((Fin k → ℚ) × ℕ) Bool

/-- `T` of the proof of Proposition 4.4 -/
@[expose] def rounds (k κ : ℕ) : ℕ := 2000 * κ ^ 3 * k ^ 4

/-- The number of steps `i = 0, …, T`. -/
@[expose, irreducible] def steps (k κ : ℕ) : ℕ := rounds k κ + 1

/-- `λ = 10 κ k² log T`; real numbers are taken to `λ` binary places. -/
@[expose] def depth (k κ : ℕ) : ℕ := 10 * κ * k ^ 2 * Nat.clog 2 (rounds k κ)

/-- The confidence parameter `κ + λ` of the comparisons. -/
@[expose] def conf (k κ : ℕ) : ℕ := κ + depth k κ

/-- `Δ` of Proposition 4.4: that of Lemma 4.2 for the confidence parameter `κ + λ`. -/
@[expose] def Delta (k κ : ℕ) : ℚ := 1 / grid (conf k κ)

/-- `i_max`: the calls are `𝒪(·, i Δ)` with `0 ≤ i ≤ i_max`. -/
@[expose] def imax (k κ : ℕ) : ℕ := last (conf k κ)

/-- The bound `N_𝒪` for the number of calls. -/
@[expose] def calls (k κ : ℕ) : ℕ := steps k κ * (2 * ((imax k κ + 1) * reps (conf k κ)))

/-- The number `ϱ/√(κ² k)` for `s = ϱ²`, from below, with a relative error of at most `2^(-λ)`. -/
@[expose] def scale (k κ : ℕ) (s : ℚ) : ℚ := sqrtBelow (depth k κ) (s / (κ ^ 2 * k))

/-- The vector `σ ℓ e_j`. -/
@[expose]
def vec (k : ℕ) (j : ℕ) (σ : Bool) (l : ℚ) : Fin k → ℚ := fun i => if i.1 = j then (if σ then l else -l) else 0

variable [∀ q : ℚ, HasApp (exp q)]

/-- The number `exp(i Δ)`, rounded to `λ` binary places. The algorithm below does not use it; the oracles do, whose
samples for `𝒪(·, i Δ)` have the width `exp(i Δ) r` (Lemma 5.4). -/
@[expose] noncomputable def growth (k κ i : ℕ) : ℚ :=
  round (app (exp (i * Delta k κ : ℚ)) (depth k κ + 2) * 2 ^ depth k κ) / 2 ^ depth k κ

/-- The number `2^λ exp(-2 κ x)` for `x = u/2^λ`, from below, with an error of at most `3`. -/
@[expose] noncomputable def shrink (k κ u : ℕ) : ℤ :=
  ⌊app (exp (-(2 * κ * u / 2 ^ depth k κ) : ℚ)) (depth k κ) * 2 ^ depth k κ⌋ - 1

/-- From `z_i` to `z_(i+1)`, with `v_i = σ exp(-2 κ x) e_j / √(κ² k)` at the scale `ϱ`; `d` is the number `scale`. -/
@[expose] noncomputable def advance (k κ : ℕ) (d : ℚ) (z : Fin k → ℚ) : Text (sig k) (Fin k → ℚ) := do
  let j ← sample [2017, 4, 4, 2] (uniformBelow k)
  let u ← sample [2017, 4, 4, 3] (uniformBelow (2 ^ depth k κ))
  let σ ← sample [2017, 4, 4, 4] fair
  let v ← step [2017, 4, 4, 5] (vec k j σ (d / 2 ^ depth k κ * shrink k κ u))
  let yes ← compare (conf k κ) z (z + v)
  step [2017, 4, 4, 6] (if yes then z + v else z)

/-- The algorithm of Proposition 4.4, given `s = ϱ²`; a query `(z, i)` stands for the call `𝒪(z, i Δ)`. -/
@[expose] noncomputable def findText (k κ : ℕ) (s : ℚ) : Text (sig k) (Fin k → ℚ) := do
  let d ← step [2017, 4, 4, 1] (scale k κ s)
  let z ← step [2017, 4, 4, 0] (0 : Fin k → ℚ)
  iter (fun _ => advance k κ d) z (steps k κ)

end QL.OHCP
