/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Approx

/-! TRUSTED. The algorithms RankTwo_N (Construction 23.4) and Approx (proof of Theorem 14.1) of paper 1 as texts. -/

public section

namespace QL

/-! ## Binary forms at integer vectors -/

namespace Tower

open scoped Matrix

variable {K : Type*} [Field K]

/-- The value of the form with the matrix G at two integer vectors. -/
@[expose] def val (G : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → ℤ) : K :=
  (fun i => (x i : K)) ⬝ᵥ G *ᵥ fun i => (y i : K)

/-- A pair of integer vectors. -/
abbrev Pair := (Fin 2 → ℤ) × (Fin 2 → ℤ)

end Tower

/-! ## N = 1 (Construction 23.4) -/

namespace RankTwo

open Matrix NumberField Module Tower Alg

/-- One round of Gauss's algorithm (proof of Lemma 23.6, Step 1): subtract from b₂ the nearest multiple of b₁; stop if
𝔤(b₁, b₁) ≤ 𝔤(b₂, b₂), and otherwise exchange b₁ and b₂. The next round or the next mark shows the result of the test.
-/
@[expose] noncomputable def gaussRound (G : Matrix (Fin 2) (Fin 2) ℚ) (b : Pair) :
    Alg SamplingAndCoins (Pair ⊕ Pair) := do
  let x := val G b.1 b.1
  let b₂ ← Alg.step [23, 4, 1, 1] (b.2 - round (val G b.1 b.2 / x) • b.1)
  return if x ≤ val G b₂ b₂ then .inr (b.1, b₂) else .inl (b₂, b.1)

/-- Construction 23.4, N = 1, step 1: a basis that is reduced in the sense of Gauss. -/
@[expose]
noncomputable def gaussReduce (G : Matrix (Fin 2) (Fin 2) ℚ) : Alg SamplingAndCoins Pair :=
  loop (gaussRound G) (![1, 0], ![0, 1])

/-- The form whose Gram matrix in the basis b of ℤ² arises from that of c G by rounding the entries to nearest integers.
The adjugate of the matrix of a basis is its inverse up to a sign. -/
@[expose] def roundedForm (c : ℚ) (G : Matrix (Fin 2) (Fin 2) ℚ) (b : Pair) : Matrix (Fin 2) (Fin 2) ℤ :=
  let A := (of ![b.1, b.2]).adjugate
  A * (of fun i j => round (c * val G (![b.1, b.2] i) (![b.1, b.2] j))) * Aᵀ

variable {E : Type} [Field E] [NumberField E] [Enc E] [QCoord E]

/-- Construction 23.4, the case N = 1; the field has degree one, and `tr` identifies it with ℚ. The mark of the last
line shows the result of the test in step 2. -/
@[expose] noncomputable def base (q : Query E) : Alg SamplingAndCoins (Answer E) := do
  let G := q.gram.map tr
  let b ← gaussReduce G
  if val G b.1 b.1 < q.x⁻¹ then Alg.step [23, 4, 1, 2] (.inr (Submodule.span E {fun i => (b.1 i : E)}))
  else Alg.step [23, 4, 1, 3] (.inl ((roundedForm (4 * q.x) G b).map (↑)))

end RankTwo

/-! ## N ≥ 2 (Construction 23.4) -/

namespace RankTwo

open Matrix NumberField Module Approx

/-- The basis (b₀ e₀, b₀ e₁, b₁ e₀, b₁ e₁) of E² over E'; for b = (1, θ₁), vectors of Res Π are written in it. -/
@[expose] noncomputable def planeBasis {E' E : Type} [Field E'] [Field E] [Algebra E' E] (b : Basis (Fin 2) E' E) :
    Basis (Fin 4) E' (Fin 2 → E) := (b.smulTower (Pi.basisFun E (Fin 2))).reindex finProdFinEquiv

/-- For Construction 23.4, N ≥ 2, step 1: the encoding of the lattice Res Π of rank four by Lemma C.3 (b), as in Step 1
of the proof of Lemma 23.6, from the ℤ-basis of 𝓞_N², and the coordinates of its pseudo-basis. -/
@[expose] noncomputable def resText {S : Interface} {k : ℕ} (q : Query (EN (k + 1))) :
    Alg S (LatData (EN k) (Fin 4) × Matrix (Fin 4) (Fin 4) (EN k)) := do
  let b ← Alg.step [23, 4, 2, 0, 1]
    (rankBasis (2 * 2 ^ (k + 1)) ((standard (EN (k + 1))).lat.carrierModule.restrictScalars ℤ))
  let z ← Alg.step [23, 4, 2, 0, 2] (ZGiven.ofBasis b q.gram (algebraMap (EN k) _ (theta k 1)))
  let p ← z.text k (Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos k) (by omega))
  return (p.1, ← Alg.step [23, 4, 2, 0, 3] (pseudoCols p fun j => (planeBasis (towerBasis k)).equivFun (b j)))

open Classical in
/-- The vectors whose coordinates are the columns of f, if they are a basis. -/
@[expose]
noncomputable def resBasis {k : ℕ} (f : Matrix (Fin 4) (Fin 4) (EN k)) : Basis (Fin 4) (EN k) (Fin 2 → EN (k + 1)) :=
  if h : Function.Injective f.mulVecLin then
    (Pi.basisFun _ _).map ((LinearEquiv.ofInjectiveEndo _ h).trans (planeBasis (towerBasis k)).equivFun.symm)
  else planeBasis (towerBasis k)

variable [DegreeFacts] [WeylFacts] [FlagFacts] [SphereFacts] [Part3.Apps] [Pow2Rule]

/-- Construction 23.4, N ≥ 2, steps 2 and 3, for the output of Approx on U = Res Π with the pseudo-basis f. -/
@[expose] noncomputable def readAnswer {S : Interface} {k : ℕ} (q : Query (EN (k + 1))) (U : LatData (EN k) (Fin 4))
    (f : Matrix (Fin 4) (Fin 4) (EN k)) (o : Output U) : Alg S (Answer (EN (k + 1))) := do
  let Y := (← Alg.step [23, 4, 2, 1, 1] (U.hold o.first)).span
  if decide (Y ≠ ⊤) && (← Test.degGt U.T (U.lat.intersection Y) (finrank (EN k) Y) q.x) then
    return .inr (← Alg.step [23, 4, 2, 2] ((standard _).hold (lineSpace (resBasis f) (theta (k + 1) 1) Y)))
  else
    Alg.step [23, 4, 2, 3] (.inl (liftForm (resBasis f) (theta (k + 1) 1) o.F))

/-- Construction 23.4, the case N = 2^(k+1) ≥ 2, with a rank-two oracle over 𝓞_(N/2). -/
@[expose] noncomputable def step (k : ℕ) (q : Query (EN (k + 1))) : Alg (Two (EN k)) (Answer (EN (k + 1))) := do
  let p ← resText q
  readAnswer q p.1 p.2 (← Approx.approx p.1 1)

/-- Construction 23.4: the algorithms RankTwo_N. Their calls and outputs are those of executions of `P01.rankTwo` of
`PaperDetails` (`P01.rankTwo_refines`). -/
@[expose] noncomputable def rankTwo : ∀ k, Query (EN k) → Alg SamplingAndCoins (Answer (EN k))
  | 0 => base
  | k + 1 => fun q => (step k q).answer (rankTwo k)

end RankTwo

/-! ## Approx with the algorithms RankTwo_N (proof of Theorem 14.1) -/

open RankTwo

namespace Approx

variable [DegreeFacts] [WeylFacts] [FlagFacts] [SphereFacts] [Part3.Apps] [Pow2Rule]

/-- The algorithm Approx of Theorem 14.1: Construction 17.15 with RankTwo_N as the rank-two oracle. -/
@[expose] noncomputable def approxN : ApproxText := fun k _ U η => (approx U η).answer (rankTwo k)

end Approx

end QL
