/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Approx

/-! TRUSTED. The algorithms Verify and Find of paper 1 (Proposition 24.1, Construction 24.6) and the verifiers of
Corollary 24.9 as texts. -/

public section

namespace QL

/-! ## The verifier of certificates (Proposition 24.1) -/

section

open Matrix Module NumberField Shape Alg

section

variable {E : Type} [Field E] {δ : ℕ}

/-- What the verifier reads beside `U` and `η`: a set `𝒲`, an exponent `m` and matrices `φ_g`. -/
structure Claim (E : Type) [Field E] (δ : ℕ) where
  /-- for each member of `𝒲` the vectors that are to be a basis of its span -/
  bases : List (List (Fin δ → E))
  /-- the exponent -/
  m : ℕ
  /-- the matrices -/
  φ : ∀ g : Inner δ, Matrix (SST (m • ω δ g.1)) (SST (m • ω δ g.1)) E

noncomputable instance [Enc E] : Enc (Claim E δ) := ⟨fun c => enc (c.bases, c.m, c.φ)⟩

/-- The spans of the members of `𝒲`. -/
@[expose] def Claim.𝒲 (c : Claim E δ) : List (Submodule E (Fin δ → E)) := c.bases.map fun l => .span E {x | x ∈ l}

/-- Proof of Proposition 24.1 (a), the first tests. That `φ_g` has the order `rk L_{m,g}` is part of its type. -/
@[expose] def Claim.WellFormed (c : Claim E δ) : Prop :=
  δ ^ 2 ≤ c.m ∧ (∀ l ∈ c.bases, LinearIndependent E l.get) ∧ ⊥ ∈ c.𝒲 ∧ ⊤ ∈ c.𝒲 ∧ ∀ g, (c.φ g).IsSymm

end

namespace Claim

variable [DegreeFacts] [Part3.Apps] [WeylFacts] {k δ : ℕ} (c : Claim (EN k) δ) (U : LatData (EN k) (Fin δ)) (η : ℚ)

/-- The number `y`, for the ranks `i ≤ g < l` of consecutive vertices and approximations `a`, `b` of the two
logarithms. -/
@[expose] def exponent (g i l : ℕ) (a b : ℚ) : ℚ :=
  -(c.m / (2 ^ k : ℕ)) * ((l - g) / (l - i) * a + (g - i) / (l - i) * b) + 7 / 4 * c.m * η

open scoped Part3.Apps in
/-- Proof of 24.1 (a), the bound: the points of `W₁` and `W₂`, the two logarithms, `y` and `c_g`, if `P` lists the
points of the members of `𝒲` that are vertices. -/
@[expose] noncomputable def boundText {S : Interface} (P : List (ℕ × ℚ)) : Alg S (Inner δ → ℚ) := do
  let w ← Alg.step [24, 1, 4, 1] fun g : Inner δ => (lastLe P g.1, firstGt P g.1)
  let a ← Alg.step [24, 1, 4, 2] fun g => (logWithin (w g).1.2 (η / 16), logWithin (w g).2.2 (η / 16))
  let y ← Alg.step [24, 1, 4, 3] fun g => c.exponent η g.1 (w g).1.1 (w g).2.1 (a g).1 (a g).2
  Alg.step [24, 1, 4] fun g => expWithin (y g) (η / 16)

open Classical in
/-- Proposition 24.1 (a): the algorithm, on the string `w`; it returns the claim if it accepts. The lattices, the
vertices and the tests have the marks of Appendix C. -/
@[expose] noncomputable def _root_.QL.LatData.verifier {S : Interface} (w : BinaryTree) :
    Alg S (Option (Claim (EN k) δ)) := do
  match ← Alg.step [24, 1, 1] ((Function.partialInv enc w).filter fun c : Claim (EN k) δ => c.WellFormed) with
  | none => return none
  | some c =>
    let L ← Weyl.latText (fun g : Inner δ => c.m • ω δ g.1) U
    let V ← Test.vertices U c.bases
    let b ← c.boundText η (V.map Prod.snd)
    let passed := (← Test.valued L c.φ) && (← Test.positive true c.φ) && (← Test.le c.φ fun g => (b g : EN k) • (L g).T)
    Alg.step [24, 1, 5] (if passed then some c else none)

end Claim

end

/-! ## Verify and Find over 𝓞_N (Construction 24.6) -/

section

open Matrix Module NumberField Shape Echelon Alg

variable {k δ : ℕ} {β : Type}

open Classical in
/-- Construction 24.6 (a): the first element of the given `ℤ`-basis of `𝔞` outside `𝔭𝔞`. -/
@[expose] noncomputable def residueGen (𝔞 : FractionalIdealOf (EN k)) : EN k :=
  ((List.ofFn (idealBasis 𝔞)).find? (· ∉ prime2 k • (𝔞 : Submodule (ON k) (EN k)))).getD 0

/-- The number `η_U = 1/(3N)`. -/
@[expose] def etaU (k : ℕ) : ℚ := 1 / (3 * 2 ^ k)

/-- The part of an output of Approx on `V` that is written into `π`. -/
@[expose] noncomputable def Approx.Output.claim {V : LatData (EN k) (Fin δ)} (o : Approx.Output V) : Claim (EN k) δ :=
  ⟨o.𝒲.map V.basisOf, o.m, o.φ⟩

/-- The string that consists of the parts `l`, one after the other. -/
@[expose] noncomputable def Claim.written (l : List (Claim (EN k) δ)) : List Bool :=
  l.flatMap fun c => (enc c).prefixCode

/-- The first part of the string `π`, and the rest. -/
@[expose] noncomputable def firstPart (π : List Bool) : Option (BinaryTree × List Bool) :=
  Function.partialInv (fun p : BinaryTree × List Bool => p.1.prefixCode ++ p.2) π

/-- The problem that Approx solves for `η = 1/N`. -/
@[expose, reducible] def approxSig (k δ : ℕ) : Interface := ⟨LatData (EN k) (Fin δ), Approx.Output⟩

namespace LatData

variable (U : LatData (EN k) (Fin δ))

/-- The vectors `x_i e_i`. -/
@[expose] noncomputable def residueVec (i : Fin δ) : Fin δ → EN k := Pi.single i (residueGen (U.ideal i))

/-- The vectors `x_i e_i` and the module `𝔭U`, which is given by generators. -/
abbrev Residues (k δ : ℕ) : Type := (Fin δ → Fin δ → EN k) × Submodule (ON k) (Fin δ → EN k)

/-- Construction 24.6 (a): what is the same for all `S`. -/
@[expose] noncomputable def residueText {S : Interface} : Alg S (Residues k δ) := do
  let x ← Alg.step [24, 6, 1, 0, 1] U.residueVec
  return (x, ← Alg.step [24, 6, 1, 0, 2] (prime2 k • U.lat.carrierModule))

variable [DegreeFacts] [Part3.Apps] [WeylFacts] (r : Residues k δ)

/-- Construction 24.6 (a): for the subspace `S` with the basis `A`, the encoding of `U_S`, by a Hermite normal form and
Lemma C.3 (b), and its pseudo-basis in the coordinates of `U`. -/
@[expose]
noncomputable def modifText {S : Interface} (A : Mat δ) :
    Alg S (LatData (EN k) (Fin δ) × Matrix (Fin δ) (Fin δ) (EN k)) := do
  let v ← Alg.step [24, 6, 1, 2, 1] (rowVec r.1 A)
  let b ← Alg.step [24, 6, 1, 2] (rankBasis (δ * 2 ^ k) ((.span (ON k) (Set.range v) ⊔ r.2).restrictScalars ℤ))
  let q ← Alg.step [24, 6, 1, 3] (ZGiven.ofBasis b U.T (theta k 1))
  let p ← q.text k (Nat.mul_div_cancel δ (Nat.two_pow_pos k))
  return (p.1, ← Alg.step [24, 6, 1, 4] (pseudoCols p b))

/-- The pseudo-basis of a lattice `U_S` with the part of `π` that belongs to `S`. -/
abbrev Framed (k δ : ℕ) : Type := Matrix (Fin δ) (Fin δ) (EN k) × Claim (EN k) δ

/-- The candidates of Theorem 24.5 for the sets `𝒲^S` in `l`, by bases of their spans in the coordinates of `U`. -/
@[expose] noncomputable def candidates (l : List (Framed k δ)) : List (List (Fin δ → EN k)) :=
  [] :: List.ofFn (Pi.single · 1) :: l.flatMap fun p => p.2.bases.map (List.map p.1.mulVec)

variable [Enc β] (tr : Submodule (EN k) (Fin δ → EN k) → β) {S : Interface}

/-- The chain of the candidates whose points are vertices of the upper boundary, as `tr` writes it; the last line
includes the removal of repetitions and the ordering by rank. -/
@[expose] noncomputable def chainText (l : List (Framed k δ)) : Alg S (List β) := do
  let V ← Test.vertices U (← Alg.step [24, 6, 2, 2] (candidates l))
  let 𝒲 : List (Submodule (EN k) (Fin δ → EN k)) :=
    (V.map fun p => .span (EN k) {x | x ∈ p.1}).dedup.insertionSort fun X Y => finrank (EN k) X ≤ finrank (EN k) Y
  Alg.step [24, 6, 2, 3] (𝒲.map tr)

/-- Construction 24.6 (b) for the subspace that follows `s.1`; `s.2.1` is the part of `π` that has not been read,
`s.2.2` lists the parts read so far. -/
@[expose] noncomputable def verifyRound (s : Mat δ × List Bool × List (Framed k δ)) :
    Alg S ((Mat δ × List Bool × List (Framed k δ)) ⊕ Option (List (Framed k δ))) := do
  match ← Alg.step [24, 6, 1, 1] (after s.1).head? with
  | none => return .inr (if s.2.1 = [] then some s.2.2 else none)
  | some A =>
    let V ← U.modifText r A
    match ← Alg.step [24, 6, 2, 1] (firstPart s.2.1) with
    | none => return .inr none
    | some p =>
      match ← V.1.verifier (etaU k) p.1 with
      | none => return .inr none
      | some c => return .inl (A, p.2, s.2.2 ++ [(V.2, c)])

open Classical in
/-- Construction 24.6 (b) over `𝒪_N`: Verify on the chain `Y` and the string `π`. The first line, which is not printed,
records the given encoding of `U`. -/
@[expose] noncomputable def verify (Y : List β) (π : List Bool) : Alg S Bool := do
  let U ← Alg.step [24, 6, 0, 1] U
  if δ = 1 then
    Alg.step [24, 6, 0] (decide (Y = [tr ⊥, tr ⊤] ∧ π = []))
  else
    match ← loop (U.verifyRound (← U.residueText)) (0, π, []) with
    | none => return false
    | some l =>
      Alg.step [24, 6, 2, 4] (decide (Y = (← U.chainText tr l)))

/-- The execution of Approx on `(U_S, 1/N)` for the subspace that follows `s.1`; `s.2` lists the parts found so far. -/
@[expose] noncomputable def findRound (s : Mat δ × List (Framed k δ)) :
    Alg (S ⊞ approxSig k δ) ((Mat δ × List (Framed k δ)) ⊕ List (Framed k δ)) := do
  match ← Alg.step [24, 6, 3, 0, 2] (after s.1).head? with
  | none => return .inr s.2
  | some A =>
    let V ← U.modifText r A
    let o : Approx.Output V.1 ← .ask (S := S ⊞ approxSig k δ) (.inr V.1)
    return .inl (A, s.2 ++ [(V.2, ← Alg.step [24, 6, 3, 1] o.claim)])

/-- One pass of Find. -/
@[expose] noncomputable def findTry : Alg (S ⊞ approxSig k δ) (Option (List β × List Bool)) := do
  let l ← loop (U.findRound r) (0, [])
  let π ← Alg.step [24, 6, 3, 2] (Claim.written (l.map Prod.snd))
  let Y ← U.chainText tr l
  return if ← U.verify tr Y π then some (Y, π) else none

/-- Find, with calls for the executions of Approx. The first line, which is not printed, records the given
encoding of `U`. -/
@[expose] noncomputable def findCalls : Alg (S ⊞ approxSig k δ) (List β × List Bool) := do
  let U ← Alg.step [24, 6, 3, 0, 1] U
  if δ = 1 then Alg.step [24, 6, 3, 0] ([tr ⊥, tr ⊤], []) else retry (U.findTry (← U.residueText) tr)

variable (ap : ∀ V : LatData (EN k) (Fin δ), ℚ → Alg S (Approx.Output V))

/-- Construction 24.6 (c) over `𝒪_N`: Find, with `ap` for Approx. -/
@[expose] noncomputable def find : Alg S (List β × List Bool) := (U.findCalls tr).answer fun V => ap V (1 / 2 ^ k)

end LatData

end

/-! ## Module lattices -/

section

variable [DegreeFacts] [Part3.Apps] [WeylFacts]

namespace FiltQuery

variable (x : FiltQuery)

/-- The strings `π`; the type is the same for all inputs. -/
abbrev Cert (_ : FiltQuery) : Type := List Bool

/-- Chains of sublattices. -/
abbrev Chain : Type := List (Submodule ℤ (Fin x.r → ℤ))

/-- Construction 24.6: Verify on `(Λ, (Y_i), π)`. -/
@[expose] noncomputable def verify {S : Interface} (Y : x.Chain) (π : x.Cert) : Alg S Bool := do
  let (U, C, B) ← x.q.overText x.n
  U.verify (C.under U B) Y π

/-- Construction 24.6: Find on `Λ`, with `ap` for Approx. The encoding of `U` is formed once, as at the head of the
construction; the execution of Verify in (c) reads it. -/
@[expose] noncomputable def find (ap : ApproxText) : Alg SamplingAndCoins (x.Chain × x.Cert) := do
  let (U, C, B) ← x.q.overText x.n
  U.find (C.under U B) (ap _ _)

/-- Proof of Corollary 24.9: the verifier executes Verify and then the test `D`; it accepts if the result of the test is
`yes` (`true` for membership, `false` for non-membership). -/
@[expose] noncomputable def judge {S : Interface} (D : x.Chain → Alg S Bool) (yes : Bool) (Y : x.Chain) (π : x.Cert) :
    Alg S Bool := do
  if ← x.verify Y π then return (← D Y) == yes else return false

end FiltQuery

end

/-! ## The tests of Corollary 24.9 -/

open Module

variable {S : Interface} {r : ℕ}

open Classical in
/-- Proof of Corollary 24.9, first item: the test whether the chain is `0 ⊊ Λ`. -/
@[expose] noncomputable def trivialText (Y : List (Submodule ℤ (Fin r → ℤ))) : Alg S Bool :=
  Alg.step [24, 9, 1] (decide (Y = [⊥, ⊤]))

/-- Proof of Corollary 24.9, second item: the quotient `P = Y_i / Y_{i-1}` with `rk Y_{i-1} < j ≤ rk Y_i`, the number
`(covol P)²` and the test `(covol P)² ≤ (λ²) ^ rk P`; `L = λ²`. -/
@[expose] noncomputable def quotText (G : Matrix (Fin r) (Fin r) ℚ) (j : ℕ) (L : ℚ)
    (Y : List (Submodule ℤ (Fin r → ℤ))) : Alg S Bool := do
  match ← Alg.step [24, 9, 2, 1] ((Y.zip Y.tail).find? fun p => finrank ℤ p.1 < j ∧ j ≤ finrank ℤ p.2) with
  | none => return false
  | some p =>
    let c ← Alg.step [24, 9, 2, 2] ((gramOf G p.2).det / (gramOf G p.1).det)
    Alg.step [24, 9, 2] (decide (c ≤ L ^ (finrank ℤ p.2 - finrank ℤ p.1)))

end QL
