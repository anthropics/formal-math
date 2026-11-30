/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Quotients
public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.Base.Tie.Gauss.Oracle
public import QLStatement.P01.Lemmas.AppendixC.Bits
public import QLStatement.P01.Three.Descent
public import QLStatement.P01.Three.Maps

/-! TRUSTED. The normalization of majorized forms, the infima of the logarithms of their bounds, and the sampling
instances of randomized rounding (paper 1, Sections 17.2, 17.4 and 19.1). Nothing is assumed. -/

public section

namespace QL

open Matrix NumberField Real

/-! ## Normalization -/

/-- The input of Lemma 17.4. -/
structure ToNormalize : Type where
  (k r : ℕ)
  S : NLat (EN k) (Fin r)
  c : MForm (EN k) (Fin r)
  s' : ℚ
  majorized : S.IsMajorized c
  orbits : S.Orbits
  pow : IsPow2 s'
  le : 4 * c.s ≤ s'

/-- Lemma 17.4, of the program `P`: given `(Σ, T)`, `(φ, G, s)` and `s'`, it executes the algorithm of the proof in
polynomial time and returns `(φ, G', s')`, the majorized form of Definition 17.5, of at most
`(β_Σ + |log s| + |log s'|)^C` bits. -/
@[expose] def LemNormal (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ G' : ∀ x : ToNormalize, Matrix (Fin x.r) (Fin x.r) (EN x.k),
    FPByText P C (fun x : ToNormalize => (x.S.data, x.c, x.s')) (fun x => x.c.normalText x.S.T x.s')
      (fun x => ⟨x.c.φ, G' x, x.s'⟩) ∧
    ∀ x, x.S.IsMajorized ⟨x.c.φ, G' x, x.s'⟩ ∧ Normalized x.S ⟨x.c.φ, G' x, x.s'⟩ ∧
      ∀ β : ℕ, bits x.S.data ≤ β → (bits (x.c.φ, G' x, x.s') : ℝ) ≤ (β + |log x.c.s| + |log x.s'|) ^ C

/-! ## The infima of the logarithms of the bounds -/

namespace Approx

variable [WeylFacts] [FlagFacts] {k δ : ℕ} (U : LatData (EN k) (Fin δ))

/-- The logarithms of the bounds of the majorized forms on `L_ν`. -/
@[expose] def logBounds (ν : Shape δ) : Set ℝ := {Ω | ∃ c, (U.weylN ν).IsMajorized c ∧ c.logBound = Ω}

/-- Remark 17.10, and Section 14.2: `H(0) = 0`, and `H(ν)` is the infimum of the logarithms of the bounds for `ν ≠
0`. -/
@[expose] noncomputable def infBound (ν : Shape δ) : ℝ := if ν = 0 then 0 else sInf (logBounds U ν)

/-- Definition 21.10: the numbers `w_α` for `m = 2 j`. -/
noncomputable abbrev descentWeight (δ : ℕ) [DegreeFacts] [Part3.Apps] [Pow2Rule] (g j : ℕ) : Shape δ → ℝ :=
  wOf δ g j fun α => Square.epsNear δ g (2 * j) α

end Approx

/-! ## Discrete Gaussians -/

/-- What Lemma 19.2 says of `I = (4 tr ∘ φ, tr ∘ S, tr ∘ c, ε)` on the `ℤ`-basis `e` of `𝓞^♯ Σ`. The law `D_{Σ^∨,√S,c}`
is that of the `χ ∈ Σ^∨` for which `tr ∘ χ` has the values `y ∼ I.law` on `e`. -/
structure IntegralSamples {k D : ℕ} {ι : Type} [Fintype ι] (M : HermitianLattice (EN k) ι) (φ S : Matrix ι ι (EN k))
    (c : ι → EN k)
    (eighth : Bool) (e : Fin D → ι → EN k) : Prop where
  /-- (a); the identification of `Σ^∨` with `Hom(𝓞^♯ Σ, ℤ)` is stated in `integralSampler` -/
  valid : (instOn e φ S c eighth).Valid
  gram : (instOn e φ S c eighth).b.map (↑) = (4 : ℚ) • trGram φ e
  dim : D = 2 ^ k * M.rank
  trace : ((instOn e φ S c eighth).SR⁻¹ * (instOn e φ S c eighth).bR).trace ≤ 1 / 2 ^ 4
  /-- (b) -/
  tail : ∀ (v : Place (EN k)) (z : ι → ℂ) (x : ℝ), 1 ≤ x →
    (instOn e φ S c eighth).law.prob {y | ∃ χ ∈ dualModule M.carrierModule, (trVal χ e = fun j => (y j : ℚ)) ∧
      ¬‖complexValue (atPlace v χ - atPlace v c) z‖ ^ 2 ≤ x * 2 ^ k * hermitianProduct (S.map v) z} ≤ 5 * exp (-x)

end QL
