/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Expected
public import QLStatement.P01.Side.RankTwo.Objects
public import QLStatement.P01.Text.Three.Plane

/-! TRUSTED. The algorithms of Sections 17, 21 and 22 of paper 1 in rank two over `ℤ` (Examples 18.3 to 18.6). -/

public section

namespace QL.Rank2

open Matrix Shape Square Descent Alg RankTwo

/-- For oracles whose answers have laws in `laws`, the expected number of calls and rounds of `t` is finite. -/
@[expose] def Ends {S : Interface} {α : Type} (laws : Laws S) (t : Alg S α) : Prop := ∃ T < ⊤, t.Expects laws 1 1 0 T

/-- `b` is a shortest nonzero vector of `(ℤ², G)`. -/
@[expose] def IsShortest (G : Matrix (Fin 2) (Fin 2) ℚ) (b : Fin 2 → ℤ) : Prop :=
  b ≠ 0 ∧ ∀ z ≠ 0, Tower.val G b b ≤ Tower.val G z z

variable [DegreeFacts] [WeylFacts] [FlagFacts] [SphereFacts] [Part3.Apps] [Pow2Rule] (U : LatData (EN 0) (Fin 2))

/-- The square-root step of Proposition 21.14 on `L_l`. -/
@[expose] noncomputable def rootRow (l : ℕ) (cs : Forms) : Alg SamplingAndCoins (MForm (EN 0) (SST (row l))) :=
  root U (row l) fun α => cs α.shape

variable (P : Par) {j : ℕ} (c : MForm (EN 0) (SST (row (2 * j)))) (cs : Forms)

/-- Example 18.4, items 1 and 2: the algorithm of Proposition 22.6; it returns `q`, `χ` and `G`. -/
@[expose] noncomputable def quadText := (objects U j).quadric P.Θ (lamRoot P.Θ c) c (onAlpha cs)

/-- Example 18.4: the improvement step, with Gauss reduction as the rank-two algorithm; `t` is not replaced by `t̃`. -/
@[expose] noncomputable def step :=
  ((objects U j).descentStep (under := .of U) P P.exactQuery (onAlpha cs) c).answer (rankTwo 0)

/-- `λ`, with `λ^{1/2} = lamRoot Θ c`. -/
@[expose] noncomputable def lam : ℚ := lamRoot P.Θ c ^ 2

/-- `I = r Θ λ^{1/2}`. -/
@[expose] noncomputable def bigI : ℚ := P.Θ ^ 11 * P.Θ * lamRoot P.Θ c

/-- `ϱ_a`. -/
@[expose]
noncomputable def rho {a : ℕ} (h : a ≤ 2 * j) (he : Even a) : ℚ := (objects U j).rho P.Θ (onAlpha cs) (evenPart h he)

/-- Example 18.4, items 3 and 4: the trials of Construction 22.10 for the objects `d` of Definition 22.7, over a
rank-two oracle. -/
@[expose] noncomputable def trials (d : Pair 0 (SST (row (2 * j))))
    (G : Matrix (SST (row (2 * j))) (SST (row (2 * j))) (EN 0)) :=
  loop ((objects U j).trial (under := .of U) P P.exactQuery (lamRoot P.Θ c) c d G) ((objects U j).L.data.written ⊤)

/-! ## The steps that lead to the form `q` (Example 18.4, item 2) -/

/-- The rounding along `B` of the form `F` treats `a`; `ζ_a` is integral, and the error `ι_a(2 ζ_a - c_a)` at the center
of Lemma 19.5 has operator norm at most `2 ϱ_a`. -/
structure IsRounding (B : Finset (AlphaEven inRange (2 * j)))
    (F : Matrix (SST (row (2 * j))) (SST (row (2 * j))) (EN 0))
    (ζ : ∀ α : AlphaEven inRange (2 * j), SST α.1.nu → EN 0) {a : ℕ} (h : a ≤ 2 * j) (he : Even a) : Prop where
  mem : evenPart h he ∈ B
  integral : ∀ y ∈ (Sigma U (2 * j) a).carrierModule, ∃ n : ℤ, ζ (evenPart h he) ⬝ᵥ y = n
  error : ∀ v : Place (EN 0), NormLe ((L U (2 * j)).T.map v) ((formOf (R (EN 0) h)
    ((2 : EN 0) • ζ (evenPart h he) - (objects U j).fil.center B F ζ (evenPart h he))).map v) (2 * rho U P cs h he)

/-- `q = ∑_a ϑ_a(ζ_a)`, where the `ζ_a` come from the roundings of `F = λ (Q_ψ - ψ²)` for `a < 12` (proof of Proposition
22.6) and of the form `F' = F^*` in the proof of Proposition 22.19 for `a ≥ 12`; `s = (W, K^*)` is an output of Step 1
of that proof. -/
@[expose] def FromRoundings (q : Matrix (SST (row (2 * j))) (SST (row (2 * j))) (EN 0))
    (χ : SST (row (2 * j)) → EN 0) : Prop :=
  let C := objects U j
  let round := C.fil.roundAlong C.L.T (onAlpha cs) (C.rho P.Θ (onAlpha cs))
  let ψ := Calculus.psi P.Θ (lamRoot P.Θ c) χ
  let F := (lam P c : EN 0) • (C.Q ψ - sqf ψ)
  ∃ o s o', let K₀ := (lam P c : EN 0) • C.Q ψ + o.2.2
    let F' := C.target (lam P c) K₀ s.2 - chiSq P.Θ χ - C.fil.rounded C.lowSet o.1
    (round C.lowSet F).Out ⊤ o ∧ (forEach (List.range (numRounds P.Θ (Fintype.card (SST (row (2 * j)))))) (0, 0)
      (C.sumRound (numSk P.Θ) (lam P c) (C.K₁ (lam P c) K₀))).Out ⊤ s ∧ (round C.highSet F').Out ⊤ o' ∧
    q = C.fil.rounded C.lowSet o.1 + C.fil.rounded C.highSet o'.1 ∧ ∀ a (h : a ≤ 2 * j) (he : Even a), 2 ≤ a →
      if a < 12 then IsRounding U P cs C.lowSet F o.1 h he else IsRounding U P cs C.highSet F' o'.1 h he

/-! ## The data of the two stages (Example 18.6) -/

/-- `c` is the product of the forms in `l`, as Lemma D.1 (c) computes it. -/
@[expose] def IsProduct (l : List (Σ μ : Shape 2, MForm (EN 0) (SST μ))) {ν : Shape 2} (c : MForm (EN 0) (SST ν)) :
    Prop := (Weyl.productText (S := SamplingAndCoins) (fun _ : Unit => ν) fun _ => l).Out ⊤ fun _ => c

open Approx

variable (η : ℚ) {D : ℕ}

/-- Majorized forms on the `L_l`, `1 ≤ l ≤ D`, with logarithms of the bounds at most `A l + c(l)`. -/
@[expose] def IsFamily (A : ℝ) (C : (kitOf U η).Tab D) : Prop :=
  ∀ l, 1 ≤ l → l ≤ D → HasBound U (C.get (row l)) (A * l + errorTerm l)

/-- The data of the example: `deg U = 0`, `A ≥ η / 4`, forms on the `(∧² U)^(⊗ a)` with bounds `c_φ`, and a
family. -/
structure Start (A : ℚ) (O C : (kitOf U η).Tab D) : Prop where
  deg : U.lat.deg = 0
  le : (η : ℝ) / 4 ≤ A
  ones : ∀ a, 1 ≤ a → a ≤ D → HasBound U (O.get (a • ω 2 2)) (cphi 1)
  family : IsFamily U η A C

end QL.Rank2
