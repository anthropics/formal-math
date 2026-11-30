/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Round

/-! TRUSTED. The algorithms of Section 22 of paper 1 as texts.

Marks: in a construction the entries after the number are its printed items, and further entries count the lines of the
text within the item. In a proof (22.6, 22.18, 22.19) the third entry counts the lines of the text, not the steps of the
proof. A longer mark beside a shorter one is an unprinted line that prepares it or follows from it; this holds for
all texts of Part 3, except for `[17, 12]`, which records the round (head of `Approx`). An entry `0` in the place of an
item stands for the text before the first item; a count of lines may begin with `0`. -/

public section

namespace QL

open scoped Part3.Apps

variable [DegreeFacts] [Part3.Apps] [Pow2Rule]

/-! ## Random low-rank approximation (Lemma 22.18) -/

namespace Descent

open Matrix NumberField Alg

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι']

/-- `A = (1/n) ∑ f_i²`. -/
@[expose] noncomputable def meanSq {n : ℕ} (f : Fin n → ι → EN k) : Matrix ι ι (EN k) := (n : EN k)⁻¹ • ∑ i, sqf (f i)

variable [Enumeration ι]

/-- The power of two `ϱ_0` with `n b/4 < ϱ_0² ≤ n b`. -/
@[expose] def sketchBound (n : ℕ) (b : ℚ) : ℚ := 2 ^ Int.log 4 (n * b)

/-- `n_s ≃ Θ^{1/4}`. -/
@[expose] noncomputable def numSk (Θ : ℚ) : ℕ := simNat (ratRoot 4 Θ)

namespace Calculus

variable (C : Calculus (EN k) ι ι' υ 𝒜 κ) (n : ℕ) (b : ℚ) (B : Matrix ι ι (EN k))

/-- The least `ℓ ≥ 0` with `2^{1-ℓ} N ≤ ε (b τ_0)^{1/2}/(3R)`, where `ε = 2⁻⁷/c_*`. -/
@[expose] noncomputable def prec (τ₀ : ℚ) : ℕ :=
  Nat.clog 4 ⌈(6 * 2 ^ k * Fintype.card ι * (2 ^ 7 * C.cStar) : ℚ) ^ 2 / (b * τ₀)⌉₊

/-- The numbers `h_l` and the functionals `u_l` with `B = ∑ h_l u_l²`. -/
@[expose] noncomputable def _root_.QL.Descent.diagPairs (j : Fin (Enumeration.list : List ι).length) :
    EN k × (ι → EN k) :=
  (diagCoef Enumeration.list B j, diagFun Enumeration.list B j)

end Calculus

/-! The second remark after Definition D.2: the coordinates of the families `2^ℓ (f̂_(i,v)(e_a))_v` are approximated
with errors of at most `1/2`, from approximations `t` of the `θ_(j,v)` and `r` of the `h_(l,v)^(1/2)`. -/

section
variable {R : ℕ} (ℓ : ℕ) (d : Fin R → EN k × (ι → EN k)) (t : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℚ)

/-- A number of binary places that suffices for the pairs `d`. -/
@[expose] noncomputable def digits : ℕ :=
  ℓ + Nat.clog 2 ⌈20 * R * (1 + ∑ l, ∑ j, (|coord (d l).1 j| + ∑ a, |coord ((d l).2 a) j|)) ^ 2⌉₊

/-- Approximations of the numbers `2^ℓ h_(l,v)^(1/2) u_(l,v)(e_a)`. -/
@[expose] noncomputable def terms (r : Fin R → Fin (2 ^ k) → ℚ) (l : Fin R) (a : ι) (v : Fin (2 ^ k)) : ℚ :=
  2 ^ ℓ * r l v * ∑ j, coord ((d l).2 a) j * t j v

/-- Approximations of the numbers `2^ℓ f̂_v(e_a)`, from the terms `g` and the signs `s`. -/
@[expose] def signedSum (g : Fin R → ι → Fin (2 ^ k) → ℚ) (s : Fin R → Bool) (a : ι) (v : Fin (2 ^ k)) : ℚ :=
  ∑ l, (if s l then 1 else -1) * g l a v

/-- The values `f(e_a) ∈ 2^(-ℓ) 𝓞`: the coordinates of the families `x a` are rounded, as in Lemma 15.2 (c). -/
@[expose] noncomputable def rounded (x : ι → Fin (2 ^ k) → ℚ) (a : ι) : EN k :=
  (2 ^ ℓ)⁻¹ * ofCoord fun j => round (t j ⬝ᵥ x a / (2 ^ k * thetaSq j))

/-- The functional `f` near `f̂` that the lines of `Calculus.sketch` compute for the signs `s`. -/
@[expose] noncomputable def sketchFun (s : Fin R → Bool) : ι → EN k :=
  let t := basisTable k (digits ℓ d)
  rounded ℓ t (signedSum (terms ℓ d t fun l => rootRow (digits ℓ d) (d l).1) s)

end

namespace Calculus

variable (C : Calculus (EN k) ι ι' υ 𝒜 κ) (n : ℕ) (b : ℚ) (B : Matrix ι ι (EN k))

variable [Enc ι] [Enumeration ι'] [Enc ι']

variable (k ι) in
/-- Functionals `f_i` with the forms `A` and `pr_*(B - A)`. -/
abbrev _root_.QL.Descent.Sketched : Type := (Fin n → ι → EN k) × Matrix ι ι (EN k) × Matrix ι ι (EN k)

/-- One iteration: signs are drawn, the `f_i` are computed and tested. -/
@[expose] noncomputable def sketchTry {R : ℕ} (t : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℚ)
    (g : Fin R → ι → Fin (2 ^ k) → ℚ) (ℓ : ℕ) (ϱ₀ : ℚ) : Alg SamplingAndCoins (Option (Sketched k ι n)) := do
  let s ← coins (n * R)
  let x ← Alg.step [22, 18, 3, 0] fun i => signedSum g fun j => s (finProdFinEquiv (i, j))
  let f ← Alg.step [22, 18, 3] fun i => rounded ℓ t (x i)
  let A ← Alg.step [22, 18, 3, 1] (meanSq f)
  let W ← Alg.step [22, 18, 3, 2] (C.proj (B - A))
  let passed := (← Test.absLe₁ W (((b / 2 ^ 5 : ℚ) : EN k) • C.L.T)) &&
    (← Test.absLe (fun i => C.lift₀ (f i)) fun _ => (ϱ₀ : EN k) • C.L'.T)
  Alg.step [22, 18, 4] (if passed then some (f, A, W) else none)

/-- Lemma 22.18: the algorithm draws new signs until the tests are passed. The lines 2.1 to 2.4 are not printed here:
the approximations of the second remark after Definition D.2, formed once for all iterations. -/
@[expose] noncomputable def sketch : Alg SamplingAndCoins (Sketched k ι n) := do
  let d ← Alg.step [22, 18, 1] (diagPairs B)
  let τ₀ ← tauText C.L.T
  let p ← Alg.step [22, 18, 2] (C.prec b τ₀, sketchBound n b)
  let m ← Alg.step [22, 18, 2, 1] (digits p.1 d)
  let t ← Alg.step [22, 18, 2, 2] (basisTable k m)
  let r ← Alg.step [22, 18, 2, 3] fun l => rootRow m (d l).1
  let g ← Alg.step [22, 18, 2, 4] (terms p.1 d t r)
  retry (C.sketchTry n b B t g p.1 p.2)

end Calculus

end Descent

/-! ## Low rank and quadrics (Propositions 22.19, 22.6) -/

namespace Descent

open Matrix NumberField Alg

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)]

/-- `e^Ω = Θ⁻²² s` (Definition 22.5). -/
@[expose] def expOmega (Θ : ℚ) (c : MForm (EN k) ι) : ℚ := c.s / Θ ^ 22

/-- `χ²/𝗄²`. -/
@[expose] noncomputable def chiSq (Θ : ℚ) (χ : ι → EN k) : Matrix ι ι (EN k) := ((1 / (Θ ^ 12) ^ 2 : ℚ) : EN k) • sqf χ

namespace Calculus

variable (C : Calculus (EN k) ι ι' υ 𝒜 κ)

/-- The `α ∈ 𝒫_j` with `|α| < e_*`. -/
@[expose] def lowSet : Finset 𝒜 := {α | α ≠ ⊥ ∧ C.size α < eStar C.t}

/-- `ψ = χ/I`; here and below `μ = λ^{1/2}`. -/
@[expose] noncomputable def psi (Θ μ : ℚ) (χ : ι → EN k) : ι → EN k :=
  ((1 / (Θ ^ 12 * μ) : ℚ) : EN k) • χ

end Calculus

variable [Enumeration ι] [∀ α, Enumeration (κ α)]

/-- `i_0`, with `2^{i_0} ≃ Θ R`. -/
@[expose] noncomputable def numRounds (Θ : ℚ) (R : ℕ) : ℕ := (simExp (Θ * R : ℚ)).toNat

/-- `λ^{1/2} ≃ (Θ e^Ω)^{1/2}`. -/
@[expose] noncomputable def lamRoot (Θ : ℚ) (c : MForm (EN k) ι) : ℚ := nearSqrt (Θ * expOmega Θ c)

namespace Calculus

variable (C : Calculus (EN k) ι ι' υ 𝒜 κ) [Enc ι] [Enumeration ι'] [Enc ι'] [∀ α, Enc (κ α)]

/-- One round of Step 1 in the proof of Proposition 22.19: `A_i` and `W_{i+1} = pr_*(B_i - A_i)` are the forms of Lemma
22.18 for `B_i = K_1 + 2 W_i` and `b = 3λ`; the state is `W_i` and `∑_{i' < i} 2^{-i'-1} A_{i'}`. -/
@[expose] noncomputable def sumRound (n : ℕ) (lam : ℚ) (K₁ : Matrix ι ι (EN k)) (i : ℕ)
    (s : Matrix ι ι (EN k) × Matrix ι ι (EN k)) : Alg SamplingAndCoins (Matrix ι ι (EN k) × Matrix ι ι (EN k)) := do
  let B ← Alg.step [22, 19, 2] (K₁ + (2 : EN k) • s.1)
  let o ← C.sketch n (3 * lam) B
  Alg.step [22, 19, 3] (o.2.2, s.2 + ((1 / 2 ^ (i + 1) : ℚ) : EN k) • o.2.1)

/-- Proposition 22.19: the forms `F'` and `G`. If no `α` has `|α| ≥ e_*`, `orders` makes no rounding and returns
`F'' = 0`, as in Step 2. The form `K_2 = W^* + 3 λ_0 T + (F'' - F^*)` of Step 3 is `K - K^*`; the last line forms `G`
from `K = F' + Ψ`. -/
@[expose]
noncomputable def lowRank (Θ lam : ℚ) (F Ψ K₀ : Matrix ι ι (EN k)) (cs : ∀ α, MForm (EN k) (κ α)) (ρ : 𝒜 → ℚ) :
    Alg SamplingAndCoins (Matrix ι ι (EN k) × Matrix ι ι (EN k)) := do
  let n ← Alg.step [22, 19, 1] (numRounds Θ (Fintype.card ι), numSk Θ)
  let K₁ ← Alg.step [22, 19, 1, 1] (C.K₁ lam K₀)
  let s ← forEach (List.range n.1) (0, 0) (C.sumRound n.2 lam K₁)
  let W ← Alg.step [22, 19, 3, 1] (C.proj (K₁ - s.2))
  let F₀ ← Alg.step [22, 19, 4] (s.2 + W + ((3 * C.lam₀ lam : ℚ) : EN k) • C.L.T - Ψ - F)
  let o ← C.fil.orders C.L.T cs ρ C.highSet F₀
  let F' ← Alg.step [22, 19, 5, 0] (F + o.1)
  Alg.step [22, 19, 5] (F', C.majorant n.2 n.1 s.2 (F' + Ψ))

/-- `ϱ_α ≃ Θ^{1/2} ε_α s_α^{1/2}`, for `α ∈ 𝒫_j`; the entry at the empty partition is a placeholder, which no later line
reads. -/
@[expose] noncomputable def rho (Θ : ℚ) (cs : ∀ α, MForm (EN k) (κ α)) (α : 𝒜) : ℚ :=
  nearSqrt (Θ * C.eps α ^ 2 * (cs α).s)

/-- Proposition 22.6: `q`, `χ` and `G`, for `μ = λ^{1/2}`; `Q_ψ` is computed by D.1 (c). -/
@[expose] noncomputable def quadric [Enumeration 𝒜] [Enc 𝒜] (Θ μ : ℚ) (c : MForm (EN k) ι)
    (cs : ∀ α, MForm (EN k) (κ α)) :
    Alg SamplingAndCoins (Matrix ι ι (EN k) × (ι → EN k) × Matrix ι ι (EN k)) := do
  let ρ ← Alg.step [22, 6, 2] (C.rho Θ cs)
  let χ ← C.L.rounding c C.lift₀ C.L'.T (Θ ^ 12 * μ / 4) (((Θ ^ 12 * μ : ℚ) : EN k) • C.psi₀)
  let M ← Alg.step [22, 6, 3, 0] (C.values (C.Tpsi (Calculus.psi Θ μ χ)))
  let Q ← Alg.step [22, 6, 3, 1] (C.invᵀ * M * C.inv)
  let F₀ ← Alg.step [22, 6, 3] (((μ ^ 2 : ℚ) : EN k) • (Q - sqf (Calculus.psi Θ μ χ)))
  let o ← C.fil.orders C.L.T cs ρ C.lowSet F₀
  let K ← Alg.step [22, 6, 4] (chiSq Θ χ, ((μ ^ 2 : ℚ) : EN k) • Q + o.2)
  let r ← C.lowRank Θ (μ ^ 2) o.1 K.1 K.2 cs ρ
  return (r.1, χ, r.2)

end Calculus

end Descent

/-! ## The improvement step and the improvement procedure (Constructions 22.10, 22.16) -/

namespace Descent

open Matrix NumberField Module Alg RankTwo

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] [Enumeration ι]
  [Enc ι] [Enumeration ι'] [Enc ι'] [Enumeration υ] [Enc υ] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)]
  [Enumeration 𝒜] [Enc 𝒜]

variable (k ι υ) in
/-- What part 2 (e) of Construction 22.10 needs of `U`. -/
class Under where
  /-- the text that finds `W_E` from a flag vector that spans the line -/
  text : (ι → EN k) → Alg (Two (EN k)) (Submodule (EN k) (υ → EN k))
  /-- the HNF basis of `U ∩ S` -/
  written : Submodule (EN k) (υ → EN k) → List (List ℤ)

/-- D.1 (d) and Definition C.2 for the lattice `U`. -/
@[expose, reducible] noncomputable def Under.of {δ g m : ℕ} (U : LatData (EN k) (Fin δ)) :
    Under k (SST (m • Shape.ω δ g)) (Fin δ) :=
  ⟨fun y => if hg : g ≤ δ then Maps.underText hg y else .pure ⊥, U.written⟩

variable (k ι υ) in
/-- Saturated submodules `W` of `U` as they are returned: the value is `W_E`, the string is the HNF basis. -/
@[expose] def Held [Under k ι υ] : Type := Submodule (EN k) (υ → EN k)

instance [Under k ι υ] : Enc (Held k ι υ) := ⟨fun S => enc (Under.written ι S)⟩

variable (k ι υ) in
/-- The outputs of the improvement step and of the improvement procedure: a form on `Σ`, or a saturated submodule of
`U`. -/
abbrev Result [under : Under k ι υ] : Type := MForm (EN k) ι ⊕ Held k ι υ

namespace Calculus

variable [under : Under k ι υ] (C : Calculus (EN k) ι ι' υ 𝒜 κ) (P : Par)

section Text

variable (ask : EN k → Query (EN k)) (μ : ℚ) (c : MForm (EN k) ι) (d : Pair k ι) (G : Matrix ι ι (EN k))
  (H : List (List ℤ))

open Classical in
/-- The tests in part 2 (e) of Construction 22.10, in turn: `Y = Σ ∩ J` is a line, `2 deg_T Y ≥ Ω`, and
`R_α(y_0 ⊗ y_0) = 0` for `α ∈ 𝒫_j`. -/
@[expose]
noncomputable def lineTests (J : Submodule (EN k) (ι → EN k)) (Y : Submodule (ON k) (ι → EN k)) (y₀ : ι → EN k) :
    Alg (Two (EN k)) Bool := do
  if ← Alg.step [22, 10, 2, 5, 4, 2] (decide (finrank (EN k) J = 1)) then
    if ← Test.degGe C.L.T Y (expOmega P.Θ c) then
      Alg.step [22, 10, 2, 5, 5] (decide (C.Pure y₀))
    else
      return false
  else
    return false

open Classical in
/-- Part 2 (e) of Construction 22.10, for the new space `J` and the HNF basis `H` of `Σ ∩ J`; `y_0` is the first of its
vectors `V`. If the tests fail, `J = Σ_E` is written again. -/
@[expose]
noncomputable def afterLine (J : Submodule (EN k) (ι → EN k)) : Alg (Two (EN k)) (List (List ℤ) ⊕ Result k ι υ) := do
  if ← Alg.step [22, 10, 2, 5, 3] (decide (2 ≤ finrank (EN k) J)) then
    return .inl H
  else
    let V ← Alg.step [22, 10, 2, 5, 4, 1] (C.L.data.rows H)
    let Y ← Alg.step [22, 10, 2, 5, 4] (Submodule.span (ON k) {x | x ∈ V})
    if ← C.lineTests P c J Y (V.headD 0) then
      let W : Held k ι υ ← Under.text (V.headD 0)
      return .inr (.inr (← Alg.step [22, 10, 2, 5, 6] W))
    else
      Alg.step [22, 10, 2, 5, 7] (.inl (C.L.data.written ⊤))

/-- The test in 2 (c) and the parts 2 (d), 2 (e) of Construction 22.10, for `η = ξ°` and the answer `a` to the input
`q`. -/
@[expose] noncomputable def afterAnswer (ξ η : ι → EN k) (q : Query (EN k)) (a : Answer (EN k)) :
    Alg (Two (EN k)) (List (List ℤ) ⊕ Result k ι υ) := do
  if ← Test.correct q P.a₀ a then
    match a with
    | .inl F =>
      let c' ← Alg.step [22, 10, 2, 4] (P.pullback μ d G ξ η F)
      return .inr (.inl (← c'.normalText C.L.T (c.s / P.Θ ^ 2)))
    | .inr S =>
      let z ← Alg.step [22, 10, 2, 5, 1] (slope S.span)
      let J ← Alg.step [22, 10, 2, 5, 2] (d.cut (C.L.data.read H) ξ z)
      let H' ← Alg.step [22, 10, 2, 5, 2, 1] (C.L.data.written J)
      C.afterLine P c H' J
  else
    return .inl H

/-- A trial (Construction 22.10, part 2). The space `J` is given by the HNF basis `H` of `Σ ∩ J`; the trial returns this
basis for the next trial, or an output. The input of the rank-two oracle is `ask t`: the construction has
`ask = P.query`, Example 18.4 has `ask = P.exactQuery`. The vector `u`, the instance `p` (proof of D.4, Step 2) and the
form `B = Θ λ^{1/2} T'` of 2 (b) are the same for all trials; `t = t(ξ) = ξ(u)` and `η = ξ°`. -/
@[expose] noncomputable def trialOn (u : ι → EN k) (p : Test.Based k ι) (B : Matrix ι' ι' (EN k)) (H : List (List ℤ)) :
    Alg (Two (EN k)) (List (List ℤ) ⊕ Result k ι υ) := do
  let y ← (sample p.1).inl
  let ξ₀ ← Test.functionalOn p.2 y
  let ξ ← Alg.step [22, 10, 2, 1] (ξ₀ - nearestInt (ξ₀ ⬝ᵥ u) • d.χ)
  let t ← Alg.step [22, 10, 2, 1, 1] (ξ ⬝ᵥ u)
  let η ← Alg.step [22, 10, 2, 2] (ξ - t • d.χ)
  if ← Test.absLe₁ (C.lift₀ η) B then
    let q ← Alg.step [22, 10, 2, 3] (ask t)
    C.afterAnswer P μ c d G H ξ η q (← askPlane q)
  else
    return .inl H

/-- A trial for the values of `u`, `p` and `B` that are recorded before the trials. -/
noncomputable abbrev trial : Alg (Two (EN k)) (List (List ℤ) ⊕ Result k ι υ) :=
  C.trialOn P ask μ c d G d.u ⟨d.inst C.L.toHermitianLattice, Test.reader C.L.sharpBasis⟩
    (((P.Θ * μ : ℚ) : EN k) • C.L'.T) H

end Text

/-- Construction 22.10: the improvement step, for `ask = P.query`. The number `λ^{1/2}` of 22.6, and `u`, `Φ`, the
instance `p` of 2 (a) and the form `B` of 2 (b), which do not depend on the trial, are formed before the trials. -/
@[expose]
noncomputable def descentStep (ask : EN k → Query (EN k)) (cs : ∀ α, MForm (EN k) (κ α)) (c : MForm (EN k) ι) :
    Alg (Two (EN k)) (Result k ι υ) := do
  let μ ← Alg.step [22, 6, 1] (lamRoot P.Θ c)
  let o ← (C.quadric P.Θ μ c cs).inl
  let d ← Alg.step [22, 10, 1] (pairOf P.Θ o.1 o.2.1 o.2.2)
  let u ← Alg.step [22, 7, 1] d.u
  let Φ ← Alg.step [22, 7, 2] (d.Φ' + (2 ^ 8 * 2 ^ k - u ⬝ᵥ d.Φ' *ᵥ u) • sqf d.χ)
  let p ← Test.instText C.L.toHermitianLattice (d.q + sqf d.χ) Φ 0 true
  let H ← Alg.step [22, 10, 1, 1] (C.L.data.written ⊤)
  let B ← Alg.step [22, 10, 2, 2, 0] (((P.Θ * μ : ℚ) : EN k) • C.L'.T)
  loop (C.trialOn P ask μ c d o.2.2 u p B) H

end Calculus

namespace Calculus

variable [under : Under k ι υ] (C : Calculus (EN k) ι ι' υ 𝒜 κ) (P : Par) (cs : ∀ α, MForm (EN k) (κ α)) (x : ℚ)

/-- Part 2 of Construction 22.16, one round, and part 3; `x = e^{Ω_sum}`. -/
@[expose] noncomputable def descentRound (c : MForm (EN k) ι) : Alg (Two (EN k)) (MForm (EN k) ι ⊕ Result k ι υ) := do
  if ← Alg.step [22, 16, 2] (decide (P.Θ ^ 22 * x < c.s)) then
    match ← C.descentStep P P.query cs c with
    | .inl c' => return .inl c'
    | .inr W => return .inr (.inr W)
  else
    return .inr (.inl c)

/-- Construction 22.16: the improvement procedure. -/
@[expose] noncomputable def descent (c : MForm (EN k) ι) : Alg (Two (EN k)) (Result k ι υ) := do
  loop (C.descentRound P cs x) (← c.normalizationText C.L.T)

end Calculus

end Descent

/-! ## The improvement procedure on L_(2j,g) -/

namespace Descent

open Matrix NumberField Alg Shape Square Real

variable [WeylFacts] [FlagFacts] {k δ g j : ℕ} (U : LatData (EN k) (Fin δ)) (P : Par)

open Classical in
/-- The forms on the `L_{ν(α)}`, `α ∈ 𝒫_j`, indexed by `𝒜_m^+`; the entry at the empty partition is a
placeholder. -/
@[expose]
noncomputable def onEven (hg : g ∈ Set.Ioo 0 δ) (cs : ∀ α : Pset δ g j, MForm (EN k) (SST (nuOf g (2 * j) α.1)))
    (α : AlphaEven hg (2 * j)) : MForm (EN k) (SST α.1.nu) :=
  if h : α = ⊥ then ⟨0, 0, 0⟩ else cs (psetEquiv hg j ⟨α, h⟩)

/-- Construction 22.16 for `Σ = L_{2j,g}(U)`, with `x = e^{Ω_sum}`. On inputs as in (Improvement), with numbers as in
Definitions 17.7 and 22.2, its calls and outputs are those of executions of `P01.descent` of `PaperDetails`
(`P01.descent_refines`). -/
@[expose] noncomputable def descentOn (g j : ℕ) (c : MForm (EN k) (SST ((2 * j) • ω δ g)))
    (cs : ∀ α : Pset δ g j, MForm (EN k) (SST (nuOf g (2 * j) α.1))) (x : ℚ) :
    Alg (Two (EN k)) (Result k (SST ((2 * j) • ω δ g)) (Fin δ) (under := .of U)) :=
  if hg : g ∈ Set.Ioo 0 δ then (calculusText U hg j).bind fun C => C.descent (under := .of U) P (onEven hg cs) x c
  else .pure (.inl c)

end Descent

end QL
