/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartThree

/-! TRUSTED. Proposition 24.1 and Remark 24.10 of paper 1 on the machine. Certificates, and the lattice in the bounds
for their lengths, are measured by `leafCount`, the size of the encoding, the input of Find by the bit length of
Definition C.2 (see `bitLength_strings`). Nothing is assumed. -/

public section

namespace QL.Part3

open Shape Crypto Module
open scoped MatrixOrder

variable [DegreeFacts] [Apps] [WeylFacts] {k δ : ℕ}

/-- PROPOSITION 24.1, of the program `V`. It is given `U`, `η` and any string `w`, and returns the claim that `w` spells
if it accepts. -/
structure Verification (V : Prog Empty Empty) (C : ℕ) : Prop where
  time : PolyTime V C
  /-- (a); a certificate is accepted if the members of `𝒲` are given by bases -/
  decides : ∀ k δ (U : LatData (EN k) (Fin δ)) (η : ℚ) (w : BinaryTree), 2 ≤ δ → 0 < η → η ≤ 1 →
    MapsBy V C (U, η, w) (U.verifier η w) ∧ ∃ o : Option (Claim (EN k) δ), Maps V C (U, η, w) o ∧
      (∀ c, o = some c → enc c = w ∧ Certifies c U η) ∧
      ∀ c, enc c = w → (∀ l ∈ c.bases, LinearIndependent (EN k) l.get) → δ ^ 2 ≤ c.m → Certifies c U (3 / 4 * η) →
        o = some c
  /-- (b), certificates -/
  certificate : ∀ k δ (U : LatData (EN k) (Fin δ)) (η : ℝ) (c : Claim (EN k) δ), 2 ≤ δ → 0 < η → η ≤ 1 →
    Certifies c U η → leafCount (c.m, c.φ) ≤ ((1 + c.m) ^ δ ^ 2 * leafCount U) ^ C
  /-- (b), terms of the canonical filtration -/
  term : ∀ k δ (U : LatData (EN k) (Fin δ)) S, 2 ≤ δ → IsStep U S → leafCount (U.basisOf S) ≤ leafCount U ^ C

/-- `Y` lists the HNF bases (Definition C.2) of the terms of the canonical filtration, by increasing rank. -/
@[expose] def IsFiltration (U : LatData (EN k) (Fin δ)) (Y : List (List (List ℤ))) : Prop :=
  ∃ Z : List (Submodule (EN k) (Fin δ → EN k)), Y = Z.map U.written ∧ (∀ S, S ∈ Z ↔ IsStep U S) ∧
    Z.Pairwise fun S S' : Submodule (EN k) (Fin δ → EN k) => finrank (EN k) S < finrank (EN k) S'

/-- `π` has at most `(2δN)^(C δ²) β^C` bits, and `V` accepts `(U, Y, π)`. -/
@[expose] def IsWitness (V : Prog Empty Empty) (C : ℕ) (U : LatData (EN k) (Fin δ)) (Y : List (List (List ℤ)))
    (π : List Bool) : Prop :=
  leafCount π ≤ (2 * δ * 2 ^ k) ^ (C * δ ^ 2) * leafCount U ^ C ∧ Maps V C (U, Y, π) true

variable [FlagFacts] [SphereFacts]

/-- REMARK 24.10: Theorem A and Corollary 24.8 for the lattices over `𝓞_N`, with `N` and `δ` in place of `n` and `k`.
`V` is the program of Verify, and `F` that of Find; `gaussian` as in `TheoremA`. -/
structure TheoremAOver (V : Prog Empty Empty) (C₀ : ℕ) (F : Prog (Adjoin (Adjoin Empty)) Empty) (C : ℕ → ℕ) :
    Prop where
  time : PolyTime V C₀
  /-- (b) -/
  verifies : ∀ k δ (U : LatData (EN k) (Fin δ)) Y (π : List Bool), 1 ≤ δ →
    MapsBy V C₀ (U, Y, π) (U.verify U.written Y π) ∧ (¬IsFiltration U Y → Maps V C₀ (U, Y, π) false)
  /-- Corollary 24.8 -/
  certificate : ∀ k δ (U : LatData (EN k) (Fin δ)) Y, 1 ≤ δ → IsFiltration U Y → ∃ π, IsWitness V C₀ U Y π
  /-- (a), (c) -/
  finds : ∀ cs k δ (U : LatData (EN k) (Fin δ)) β, 1 ≤ δ → bits U ≤ β →
    let m := ModuleLattices.samplingRank (C cs) (2 ^ k) δ
    Samples F cs U (U.find U.written (Approx.approxN k δ)) (fun o => IsFiltration U o.1 ∧ IsWitness V C₀ U o.1 o.2)
      m ((m * β) ^ C cs) (2 ^ (C cs * Real.log (2 * 2 ^ k) ^ 2) * (m * β) ^ C cs)
  gaussian : ModuleLattices.GaussianExists

end QL.Part3
