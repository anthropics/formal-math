/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Mixture
public import QLStatement.Base.RealModel
public import QLStatement.Base.Routines.Draw
public import QLStatement.Base.Tie.Party.Marks
public import QLStatement.Base.Tie.Text.Chance

/-! TRUSTED; no machine here. The exact sampler of [BLPRS13, Section 5], as a procedure over the real numbers. Its loops
are written here and not by `BLPRS.sampler`: they carry the vector of [GPV08, Section 4.2], whose real entries have no
code and cannot be recorded. -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal

namespace BLPRS.Exact

open Alg Draw

/-- From `l ≤ θ ≤ l + 2^(-t)` and an approximation `x` of `θ` to the next lower bound. -/
@[expose] noncomputable def raise (t : ℕ) (l x : ℝ) : ℝ := max l (min (x - 2⁻¹ ^ (t + 2)) (l + 2⁻¹ ^ (t + 1)))

/-- The third case of Section 5.1 for `a = c`, and the mirror image of the fourth case for `a = 1 - c`: `t` is drawn
from the restriction of `D_r` to `[a, ∞)`, `y = a + k` is the smallest element of `ℤ + a` that is larger than `t`, and
`k` is put out with probability `ρ_r(y) / ρ_r(t)`. -/
@[expose] noncomputable def beyond (r a : ℝ) : PMF (Option ℕ) := .avg (cond (Common.realGaussian r) (.Ici a)) fun t =>
  (PMF.bernoulliReal (BLPRS.ratio r t (a + (⌊t - a⌋₊ + 1 : ℕ)))).map fun b => if b then some (⌊t - a⌋₊ + 1) else none

/-- The steps of the procedure, for vectors in `F`. -/
inductive Step (F : Type) : Type
  /-- a Bernoulli draw -/
  | bern (θ : ℝ)
  /-- `beyond √q a`; the continuous draw and its use are one step, as the answers in a text have discrete laws -/
  | beyond (q a : ℝ)
  /-- `⌈x⌉` -/
  | ceil (x : ℝ)
  /-- `⌊x⌋` -/
  | floor (x : ℝ)
  /-- `ρ_r(t)` for `r = √q` -/
  | rho (q t : ℝ)
  /-- `∫_a^∞ ρ_r(t) dt` for `r = √q`, by the error function -/
  | tail (q a : ℝ)
  /-- `x + y` -/
  | add (x y : ℝ)
  /-- `⟨u, v⟩` -/
  | inner (u v : F)
  /-- `v + a u` -/
  | axpy (a : ℝ) (u v : F)
  /-- `x y` -/
  | mul (x y : ℝ)
  /-- `x / y` -/
  | div (x y : ℝ)
  /-- `√x` -/
  | sqrt (x : ℝ)
  /-- the test `x < y` -/
  | less (x y : ℝ)
  /-- `e^(-π q j²) cos(2π j x)` -/
  | wave (q x j : ℝ)
  /-- `raise t l x` -/
  | raise (t : ℕ) (l x : ℝ)
  /-- `2^(t+1) (y - x)` -/
  | gain (t : ℕ) (x y : ℝ)

/-- The steps with their results. -/
@[expose, reducible] def steps (F : Type) : Interface :=
  ⟨Step F, fun
    | .bern _ | .less .. => Bool | .beyond .. => Option ℕ | .ceil _ | .floor _ => ℤ | .axpy .. => F
    | .rho .. | .tail .. | .add .. | .inner .. | .mul .. | .div .. | .sqrt _ | .wave .. | .raise .. | .gain .. => ℝ⟩

variable {F α : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Draws and arithmetic are exact. -/
@[expose] noncomputable def answer : ∀ q, PMF ((steps F).Answer q)
  | .bern θ => PMF.bernoulliReal θ | .beyond q a => beyond √q a | .ceil x => .pure ⌈x⌉ | .rho q t =>
    .pure (gaussianWeight √q t)
  | .tail q a => .pure (BLPRS.tail √q a) | .axpy a u v => .pure (v + a • u) | .inner u v => .pure ⟪u, v⟫_ℝ
  | .add x y => .pure (x + y) | .mul x y => .pure (x * y) | .div x y => .pure (x / y)
  | .floor x => .pure ⌊x⌋ | .sqrt x => .pure √x | .less x y => .pure (decide (x < y))
  | .wave q x j => .pure (exp (-π * (q * j ^ 2)) * cos (2 * π * (j * x)))
  | .raise t l x => .pure (raise t l x) | .gain t x y => .pure (2 ^ (t + 1) * (y - x))

/-- The number of draws and of operations with real numbers in a step, for vectors with `n` coordinates. The step `rho`
is a square, a quotient, a product and `exp`; `tail` has two roots, four products and quotients, the error function and
a difference; `beyond` has a draw from a Gaussian on a half-line, a difference, `⌊·⌋`, two sums, twice `rho`, a quotient
and a Bernoulli draw; `wave` has six products, `exp` and `cos`; `raise` and `gain` form their powers of two by repeated
products. Changes of sign and arithmetic with the integers that count rounds or points are not counted. -/
@[expose] def price (n : ℕ) : Step F → ℕ
  | .inner .. | .axpy .. => 2 * n | .rho .. => 4 | .tail .. => 8 | .beyond .. => 15 | .wave .. => 8
  | .raise t .. | .gain t .. => t + 6 | _ => 1

/-- The expected number of draws, of operations with real numbers and of rounds of loops is at most `T`. Only the steps
that `t` asks for count; the texts below ask for each of their operations with real numbers. -/
@[expose] def Takes (n : ℕ) (t : Alg (steps F) α) (T : ℕ) : Prop := ∀ m,
  ∑' x, t.run (.fresh answer) m [] 0 x * ((x.history.map fun e => (price n e.1 : ℝ≥0∞)).sum + x.rounds) ≤ T

/-- The law of the output, as a measure. -/
@[expose] noncomputable def outcome [MeasurableSpace α] (t : Alg (steps F) α) : Measure α :=
  .sum fun a => ENNReal.ofReal (t.chance (.fresh answer) {a}) • .dirac a

/-- NOT PRINTED (see `coin`). The number of fair draws before the first success. -/
@[expose] noncomputable def count : Alg (steps F) ℕ :=
  loop (fun t => (ask (S := steps F) (.bern 2⁻¹)).bind fun a : Bool => .pure (bif a then .inr t else .inl (t + 1))) 0

/-- An iteration of Section 5.1 for `D_(ℤ + c, r)`, `c = m - x`, `m = ⌈x⌉`, `c' = 1 - c`, `r = √q`; the point `v - x` of
`ℤ + c` is held as the integer `v`. The case is chosen by Bernoulli draws: `θ i` is the probability of the case `i`,
given that none of the earlier ones is chosen. -/
@[expose] noncomputable def iteration (q : ℝ) (m : ℤ) (c c' : ℝ) (θ : Fin 3 → ℝ) : Alg (steps F) (Option ℤ) :=
  (ask (S := steps F) (.bern (θ 0))).bind fun first : Bool => if first then .pure (some m) else
  (ask (S := steps F) (.bern (θ 1))).bind fun second : Bool => if second then .pure (some (m - 1)) else
  (ask (S := steps F) (.bern (θ 2))).bind fun third : Bool =>
    if third then (ask (S := steps F) (.beyond q c)).bind fun o : Option ℕ => .pure (o.map fun k : ℕ => m + k)
    else (ask (S := steps F) (.beyond q c')).bind fun o : Option ℕ => .pure (o.map fun k : ℕ => m - 1 - k)

/-- Section 5.1, for `D_(ℤ, √q, x)`: the numbers `ρ_r(c)`, `ρ_r(c - 1)`, `Z₀`, `Z₁`, `Z` are computed, and the iteration
is repeated until it puts out an answer. -/
@[expose] noncomputable def onLine (q x : ℝ) : Alg (steps F) ℤ := do
  let m : ℤ ← ask (S := steps F) (.ceil x)
  let c : ℝ ← ask (S := steps F) (.add m (-x))
  let c' : ℝ ← ask (S := steps F) (.add 1 (-c))
  let ρ₀ : ℝ ← ask (S := steps F) (.rho q c)
  let ρ₁ : ℝ ← ask (S := steps F) (.rho q c')
  let Z₀ : ℝ ← ask (S := steps F) (.tail q c)
  let Z₁ : ℝ ← ask (S := steps F) (.tail q c')
  let tails : ℝ ← ask (S := steps F) (.add Z₀ Z₁)
  let rest : ℝ ← ask (S := steps F) (.add ρ₁ tails)
  let Z : ℝ ← ask (S := steps F) (.add ρ₀ rest)
  let θ₀ : ℝ ← ask (S := steps F) (.div ρ₀ Z)
  let θ₁ : ℝ ← ask (S := steps F) (.div ρ₁ rest)
  let θ₂ : ℝ ← ask (S := steps F) (.div Z₀ tails)
  retry (iteration q m c c' ![θ₀, θ₁, θ₂])

variable {k : ℕ} (b : Fin k → F) (g : Fin k → F × ℝ) (s : ℝ) (c : F)

/-- The Gram-Schmidt vectors `b̃_i` and the numbers `‖b̃_i‖²`. -/
@[expose] noncomputable def gram : Alg (steps F) (Fin k → F × ℝ) :=
  forEach (List.finRange k) 0 fun i g =>
    (forEach (Finset.Iio i).toList (b i) fun j v => (ask (S := steps F) (.inner (g j).1 (b i))).bind fun x : ℝ =>
      (ask (S := steps F) (.div (-x) (g j).2)).bind fun a : ℝ => ask (S := steps F) (.axpy a (g j).1 v)).bind fun v =>
    (ask (S := steps F) (.inner v v)).bind fun y : ℝ => .pure (Function.update g i (v, y))

/-- The numbers `s_i² = s² / ‖b̃_i‖²`, from the result `g` of `gram`. -/
@[expose] noncomputable def widths : Alg (steps F) (Fin k → ℝ) :=
  (ask (S := steps F) (.mul s s)).bind fun t : ℝ => forEach (List.finRange k) 0 fun i q =>
    (ask (S := steps F) (.div t (g i).2)).bind fun x : ℝ => .pure (Function.update q i x)

/-- SampleD, for `q i = s_i²`: the draws of `z_k, …, z_1`. The state is the vector `c + ∑_(j > i) z_j b_j`, which ends
as the output (its components along `b̃_j`, `j > i`, are not taken out, as in [GPV08, Section 4.2]), and the centers
`ĉ_j`, `j > i`. -/
@[expose] noncomputable def sampleD (q : Fin k → ℝ) : Alg (steps F) (F × (Fin k → ℝ)) :=
  forEach (List.finRange k).reverse (c, 0) fun i p => (ask (S := steps F) (.inner (g i).1 p.1)).bind fun x : ℝ =>
    (ask (S := steps F) (.div (-x) (g i).2)).bind fun m : ℝ =>
    (onLine (q i) m).bind fun z =>
    (ask (S := steps F) (.axpy z (b i) p.1)).bind fun v : F => .pure (v, Function.update p.2 i m)

/-- `ρ_r(ℤ - x)` for `r = √q`, without small terms: for `r < 1` the sum over the integers within `h` of `⌊x⌋`, for
`r ≥ 1` the series `r (1 + 2 ∑_(j ≥ 1) e^(-π q j²) cos(2π j x))` without the terms with `q j² > h²`. -/
@[expose] noncomputable def cut (q x : ℝ) (h : ℕ) : Alg (steps F) ℝ := do
  let narrow : Bool ← ask (S := steps F) (.less q 1)
  if narrow then
    let m : ℤ ← ask (S := steps F) (.floor x)
    forEach (Finset.Icc (m - h) (m + h)).toList 0 fun z σ => do
      let t : ℝ ← ask (S := steps F) (.add z (-x))
      let y : ℝ ← ask (S := steps F) (.rho q t)
      ask (S := steps F) (.add σ y)
  else
    let σ : ℝ ← forEach (List.range (2 * h)) 0 fun j σ => do
      let u : ℝ ← ask (S := steps F) (.mul q ((j + 1) ^ 2))
      let small : Bool ← ask (S := steps F) (.less (h ^ 2) u)
      if small then .pure σ else
        let y : ℝ ← ask (S := steps F) (.wave q x (j + 1))
        ask (S := steps F) (.add σ y)
    let twice : ℝ ← ask (S := steps F) (.mul 2 σ)
    let series : ℝ ← ask (S := steps F) (.add 1 twice)
    let r : ℝ ← ask (S := steps F) (.sqrt q)
    ask (S := steps F) (.mul r series)

section
variable (q m : Fin k → ℝ)

/-- The probability (5.1) for `q i = s_i²` and `m i = ĉ_i`, with the sums cut at `h`. -/
@[expose] noncomputable def ratio (h : ℕ) : Alg (steps F) ℝ :=
  forEach (List.finRange k) 1 fun i θ => (cut (q i) (m i) h).bind fun x => (cut (q i) 0 h).bind fun y =>
    (ask (S := steps F) (.div x y)).bind fun a : ℝ => ask (S := steps F) (.mul θ a)

/-- The lower bounds number `t` and `t + 1` for this probability. -/
@[expose] noncomputable def bounds (t : ℕ) : Alg (steps F) (ℝ × ℝ) :=
  forEach (List.finRange (t + 1)) (0, 0) fun j l => (ratio q m (k + 3 + j)).bind fun x =>
    (ask (S := steps F) (.raise j l.2 x)).bind fun y : ℝ => .pure (l.2, y)

/-- A bit that is one with the probability (5.1). The print says only that (5.1) is computed to any number of bits; the
exact coin that is made from these approximations (`count`, `bounds`, `raise`, `gain`) is NOT PRINTED. -/
@[expose] noncomputable def coin : Alg (steps F) Bool :=
  count.bind fun t => (bounds q m t).bind fun l => (ask (S := steps F) (.gain t l.1 l.2)).bind fun θ : ℝ =>
    ask (S := steps F) (.bern θ)

end

/-- A round of the outer loop: SampleD and the coin; `none` says that the output is not accepted. -/
@[expose] noncomputable def round (q : Fin k → ℝ) : Alg (steps F) (Option F) :=
  (sampleD b g c q).bind fun p => (coin q p.2).bind fun a => .pure (if a then some p.1 else none)

/-- The sampler for the basis `b`: SampleD is repeated until its output is accepted. -/
@[expose] noncomputable def sample : Alg (steps F) F :=
  (gram b).bind fun g => (widths g s).bind fun q => retry (round b g c q)

end BLPRS.Exact

end QL
