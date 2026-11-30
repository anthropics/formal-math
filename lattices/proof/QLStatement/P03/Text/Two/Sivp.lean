/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.TwoRuns
public import QLStatement.P03.Text.Two.Transfer

/-! TRUSTED; no machine here. Paper 3, Sections 17 and 18: the algorithm Peel and the algorithms for SIVP. -/

public section

namespace QL.P03

open P02 Euclid Real

/-! ## Peel

Algorithm 17.9 (Peel), and the rules of Appendix B.3 by which it is carried out with rational numbers and random bits.
In the marks, item 5 of Algorithm 17.9 is its last paragraph, `[17, 7]` is the paragraph after Convention 17.7, and
`[23, 3, ..]` is Appendix B.3. -/

section

open Matrix

variable {F V K : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {S : Interface}

/-! ### Algorithm 17.9 -/

/-- P03 (17.2): the number `r_*`. -/
@[expose] noncomputable def rstar (nb : ℕ) : ℕ := ⌈√(nb : ℝ)⌉₊ + ⌈5 * logb 2 nb⌉₊ + 16

/-- The parameters of Peel in rank `n`. -/
structure PeelPar (n : ℕ) : Type where
  (nb r₁ : ℕ)
  (γ w : ℝ)

/-- `M⁺ = M`, `M⁻ = M^*` -/
@[expose] noncomputable def side (M : Submodule ℤ F) (ς : Bool) : Submodule ℤ F := bif ς then M else dual M

/-- The signs (`true` is `+`, primal) and vectors drawn so far, the latest first. Peel holds lifts of the vectors to `X`
or `X^*`; they determine the block `M`, of rank `n` minus the length of the list. -/
abbrev Hist (V : Type) : Type := List (Bool × V)

/-- The members with the sign `ς`, in the order in which they were drawn. -/
@[expose] def Hist.held (h : Hist V) (ς : Bool) : List V := ((h.filter (·.1 == ς)).map (·.2)).reverse

/-- The numbers of Peel: `ω²`, the squared width in step 1; from a basis of the block or of its dual, the squared width
in step 2, the probability of a dual step and the squared bound of step 3. -/
structure Rules (V K : Type) : Type where
  val : K → ℝ
  om2 : K
  first : Hist V → K
  width : Hist V → Bool → List V → K
  prob : Hist V → List V → K
  last : Hist V → List V → K

/-- The computations of Peel on vectors. -/
structure Desk (F V K : Type) : Type 1 extends Rules V K where
  φ : V → F
  /-- the construction of the basis of step 1 -/
  quot : Hist V → Alg noInterface (List V)
  /-- a basis of the block or of its dual -/
  side : Hist V → Bool → List V
  /-- Fact 1.1 (b) -/
  ofFull : List V → List V → List V
  /-- a lift of a vector of the block or of its dual -/
  lift : Hist V → Bool → V → V
  /-- size reduction of a lift against the earlier lifts -/
  shorten : Hist V → Bool → V → Alg noInterface V
  /-- a lift of the generator of `(ℤ y)^*`; it is orthogonal to the earlier lifts to `X^*` -/
  gen : Hist V → V → V
  /-- size reduction of each member of the output against the earlier ones -/
  reduce : List V → Alg noInterface (List V)

/-- The subroutines: a sample for a basis and a squared width; the sign, `-` with a given probability; `𝒜`. -/
structure Subs (S : Interface) (V K : Type) : Type 1 where
  draw : List V → K → Alg S V
  flip : K → Alg S Bool
  sivp : List V → Alg S (Option (List V))

namespace Desk

variable (d : Desk F V K) (u : Subs S V K) (P : PeelPar n)

/-- The vectors of a list of data. -/
abbrev fam (C : List V) : Fin C.length → F := d.φ ∘ C.get

/-- The lifts of the generators of the lattices `(ℤ y)^*`, in the reverse order of the dual steps. -/
@[expose] def rear (h : Hist V) : List V :=
  h.tails.filterMap fun u => u.head?.bind fun p => if p.1 then none else some (d.gen u.tail p.2)

/-- The lifts of step 4, in the order of the output. -/
@[expose] def ordered (h : Hist V) (C : List V) : List V := h.held true ++ C.map (d.lift h true) ++ d.rear h

variable [Enc V] [Enc K]

open Classical in
/-- A basis `C'` computed with `𝒜`, if `a ‖C̃'‖² ≤ b`. -/
@[expose] noncomputable def withSivp (C : List V) (a b : ℝ) : Alg S (Option (List V)) := do
  let o ← u.sivp C
  let o ← .step [17, 9, 5, 2] (o.filter fun v => IsFull (spannedLattice (d.fam C)) (d.fam v))
  let o ← .step [17, 7] (o.map (d.ofFull C))
  .step [17, 9, 5, 3] (o.filter fun C' => a * maxGramSchmidtNorm (d.fam C') ^ 2 ≤ b)

open Classical in
/-- A vector is drawn at the squared width `s` and checked; the block is replaced. -/
@[expose]
noncomputable def drawStep (h : Hist V) (ς : Bool) (C : List V) (s : K) : Alg S (Hist V ⊕ Option (Hist V)) := do
  let x ← u.draw C s
  let primitive ← .step [17, 9, 5, 1] (decide (d.φ x ≠ 0 ∧ IsSaturated (ℤ ∙ d.φ x) (spannedLattice (d.fam C))))
  if primitive then
    let v ← .step [23, 3, 1, 1] (d.lift h ς x)
    let v ← .compute (d.shorten h ς v)
    .step [23, 3, 1, 2] (.inl ((ς, v) :: h))
  else pure (.inr none)

/-- An iteration of step 1. -/
@[expose] noncomputable def stepOne (h : Hist V) : Alg S (Hist V ⊕ Option (Hist V)) := do
  let h ← .step [17, 9, 1] h
  if P.r₁ < n - h.length then
    let C ← .compute (d.quot h)
    let C ← .step [17, 9, 1, 1] C
    let s ← .step [17, 9, 1, 2] (d.first h)
    d.drawStep u h true C s
  else pure (.inr (some h))

/-- A dual or a primal step; `C` is the basis of `M^*` or of `M`. -/
@[expose] noncomputable def sideStep (h : Hist V) (ς : Bool) (C : List V) : Alg S (Hist V ⊕ Option (Hist V)) := do
  let s ← .step [17, 9, 2, 3] (d.width h ς C)
  let o ← d.withSivp u C (d.val d.om2) (d.val s)
  o.elim (pure (.inr none)) (d.drawStep u h ς · s)

/-- An iteration of step 2. -/
@[expose] noncomputable def stepTwo (h : Hist V) : Alg S (Hist V ⊕ Option (Hist V)) := do
  let h ← .step [17, 9, 2] h
  if rstar P.nb ≤ n - h.length then
    let C ← .step [23, 3, 2, 3] (d.side h true)
    let p ← .step [17, 9, 2, 1] (d.prob h C)
    let ς ← u.flip p
    let ς ← .step [17, 9, 2, 2] ς
    if ς then d.sideStep u h true C else
      let C' ← .step [23, 3, 2, 4] (d.side h false)
      d.sideStep u h false C'
  else pure (.inr (some h))

/-- Step 3. -/
@[expose] noncomputable def stepThree (h : Hist V) : Alg S (Option (Hist V × List V)) := do
  let C ← .step [23, 3, 2, 5] (d.side h true)
  let b ← .step [17, 9, 3] (d.last h C)
  let o ← d.withSivp u C 1 (d.val b)
  pure (o.map (h, ·))

/-- Steps 1 to 3, after the history `h`: the final history and the basis of the last block. -/
@[expose] noncomputable def runFrom (h : Hist V) : Alg S (Option (Hist V × List V)) :=
  (Alg.loop (d.stepOne u P) h).andThen fun h => (Alg.loop (d.stepTwo u P) h).andThen (d.stepThree u)

/-- P03 Algorithm 17.9. Steps 1, 2, 3. -/
@[expose] noncomputable def peel : Alg S (Option (List V)) := do
  let o ← d.runFrom u P []
  let o ← .step [17, 9, 4] (o.map fun p => d.ordered p.1 p.2)
  o.elim (pure none) fun A => do
    let A ← .compute (d.reduce A)
    .step [23, 3, 1, 3] (some A)

end Desk

/-! ### Appendix B.3: vectors; `Θ` is the basis of `X` from which all bases are recomputed -/

section
variable [∀ h k, (smithTask h k).Method]

/-- The basis of `X` or of `X^*`. -/
@[expose] noncomputable def sideL (Θ : List (QVec n)) (ς : Bool) : List (QVec n) := bif ς then Θ else dualL Θ

/-- A basis of `X₂`, where the block or its dual is `X₂/X₁`: Fact 1.1 (c) for the space orthogonal to the lifts with
the other sign. -/
@[expose] noncomputable def topBasis (Θ : List (QVec n)) (h : Hist (QVec n)) (ς : Bool) : List (QVec n) :=
  (adapted (sideL Θ ς) (cols (1 - projL (h.held (!ς))))).take (n - (h.held (!ς)).length)

/-- The projections of the members of `C` along the span of `U`. -/
@[expose] noncomputable def project (U C : List (QVec n)) : List (QVec n) := C.map ((1 - projL U) *ᵥ ·)

/-- The basis of the block or of its dual, by Fact 1.1 (c). -/
@[expose] noncomputable def sideBasis (Θ : List (QVec n)) (h : Hist (QVec n)) (ς : Bool) : List (QVec n) :=
  project (h.held ς) ((adapted (topBasis Θ h ς) (h.held ς)).drop (h.held ς).length)

/-- A vector of the lattice with the basis `C` whose image under `A` is `v`. -/
@[expose] noncomputable def liftQ {k : ℕ} (C : List (QVec n)) (A : Matrix (Fin k) (Fin n) ℚ) (v : QVec k) : QVec n :=
  zSolve (listSpan ℤ C) (A.mulVecLin.restrictScalars ℤ) v

/-- P03 Appendix B.3, first and second rule: the computations on the input `B`, with the numbers `ρ`. -/
@[expose] noncomputable def Desk.rat (ρ : Rules (QVec n) K) (Θ B : List (QVec n)) : Desk (Vec (Fin n)) (QVec n) K where
  toRules := ρ
  φ := toSpace
  quot h := (quotientText B (h.held true)).bind fun p => .pure p.1
  side := sideBasis Θ
  ofFull := basisFrom
  lift h ς := liftQ (sideL Θ ς) (1 - projL (h.held ς))
  shorten h ς v := (nearestText (h.held ς) (projL (h.held ς) *ᵥ v)).bind fun u => .pure (v - u)
  gen h y := liftQ Θ (rowsOf (y :: h.held false)) fun i => if i.1 = 0 then 1 else 0
  reduce A := (sizeRedText (gramL A)).bind fun U => .pure (combine A U)

end

/-! ### Appendix B.3: numbers; `W = 4^w` and `T = 4^(t₊)` are rational -/

/-- The first `k + 1` binary digits of `x > 0`. -/
@[expose] noncomputable def leading (x : ℝ) (k : ℕ) : ℚ :=
  let u : ℚ := 2 ^ (k + 1 - Int.clog 2 x)
  ⌊x * u⌋ / u

/-- `(det M)²` -/
@[expose] noncomputable def detSq (C : List (QVec n)) : ℚ := (gramL C).det

/-- `lg nd(M)` -/
noncomputable abbrev lgNd (C : List (QVec n)) : ℝ := logb 2 (detSq C) / (2 * C.length : ℕ)

/-- `U₀ = t₊ - w'` -/
noncomputable abbrev uZero (rs : ℕ) (W T : ℚ) : ℝ := logb 2 T / 2 - logb 2 W / 2 * (1 + 1 / (rs - 1 : ℕ))

/-- Methods that approximate `ω²`, `U₀` and `lg nd(M)`. -/
class PeelReals where
  omegaSq (nb : ℕ) : HasApp (log (2 * nb + 4 : ℕ) / π)
  uZero (rs : ℕ) (W T : ℚ) : HasApp (uZero rs W T)
  lgNd {n : ℕ} (C : List (QVec n)) : HasApp (lgNd C)

section
variable [PeelReals]

/-- `ω²`, rounded up. -/
@[expose] noncomputable def omegaAbove (nb k : ℕ) : ℚ := @appUp _ (PeelReals.omegaSq nb) (k + 1)

/-- An approximation of `U₀ + lg nd(X)`. -/
@[expose] noncomputable def uBase (rs : ℕ) (W T : ℚ) (Θ : List (QVec n)) : ℚ :=
  app _ (h := PeelReals.uZero rs W T) (6 * n + 2) + app _ (h := PeelReals.lgNd Θ) (6 * n + 2)

/-- The multiple of `2^(-6n)` that replaces `U₀ - U`, for the block with the basis `C`. -/
@[expose] noncomputable def uGap (rs : ℕ) (W T : ℚ) (Θ C : List (QVec n)) : ℚ :=
  ⌊(uBase rs W T Θ - app _ (h := PeelReals.lgNd C) (6 * n + 2) - 2⁻¹ ^ (6 * n)) * 2 ^ (6 * n)⌋ / 2 ^ (6 * n)

/-- P03 Appendix B.3, third and fifth rule: the numbers of Peel. -/
@[expose] noncomputable def ratRules (nb : ℕ) (W T : ℚ) (Θ : List (QVec n)) : Rules (QVec n) ℚ where
  val := (↑)
  om2 := omegaAbove nb (5 * n)
  first h := leading (T * normalizedDet (latL Θ) ^ 2 / (n - h.length : ℕ)) (5 * n)
  width h _ C := leading (W * normalizedDet (latL C) ^ 2 / (n - h.length : ℕ)) (5 * n)
  prob _ C := min 1 (2 ^ n * max (uGap (rstar nb) W T Θ C) 0)
  last _ C := leading (W * normalizedDet (latL C) ^ 2) (5 * n)

variable [∀ h k, (smithTask h k).Method]

/-- The computations of Peel in round `i` of Descent, in which `t₊ = w + i`. -/
@[expose]
noncomputable def roundDesk (P : PeelPar n) (W : ℚ) (Θ B : List (QVec n)) (i : ℕ) : Desk (Vec (Fin n)) (QVec n) ℚ :=
  .rat (ratRules P.nb W (W * 4 ^ i) Θ) Θ B

end

/-! ### Appendix B.3: the subroutines -/

/-- `⌈w⌉`, up to rounding. -/
noncomputable abbrev wAbove (W : ℚ) : ℕ := Nat.clog 4 ⌈W⌉₊

/-- Sixth and second rule: `𝒜` receives the matrix of Lemma B.1; its output is read up to the size of a solution of SIVP
within `2^w`, and each vector is replaced by the one with the same coefficients in `C`. -/
@[expose] noncomputable def sivpVia (𝒜 : ∀ r, QMat r → Alg S (Option (Fin r → QVec r))) (W : ℚ) (C : List (QVec n)) :
    Alg S (Option (List (QVec n))) := do
  let M ← cholText (gramL C) (5 * n)
  let o ← 𝒜 C.length M
  let o ← .step [23, 3, 2, 1] (Common.clip (Common.solBd (wAbove W) M) o)
  .step [23, 3, 6, 1] (o.map fun v => List.ofFn fun i => back C M (v i))

/-- The subroutines of Peel with random bits. -/
@[expose]
noncomputable def ratSubs [Common.Coins S] [Draw.Reals] (𝒜 : ∀ r, QMat r → Alg S (Option (Fin r → QVec r))) (W : ℚ) :
    Subs S (QVec n) ℚ where
  draw C s := (Draw.klein C s 0 (5 * n)).coined
  flip p := (Draw.bern p (5 * n)).coined.bind fun b => pure !b
  sivp := sivpVia 𝒜 W

end

/-! ## SIVP

Section 18: Algorithm 18.2, and the algorithm in the proof of Theorem 18.6 under the rules of Appendix B.3. -/

open QL.Common (Ask SIVP)

variable {n : ℕ} {S : Interface}

/-! ### Algorithm 18.2 -/

/-- The number `a_* = (h + h' + 1)/2`. -/
@[expose] noncomputable def astar (g g' : ℝ) : ℝ := 1 / 2 * (logb 2 g + logb 2 g' + 1)

/-- The number `a - a_*` of rounds. -/
@[expose] noncomputable def rounds (n : ℕ) (g g' : ℝ) : ℕ := ⌈max (n - astar g g') 0⌉₊

/-- P03 Algorithm 18.2. The norms of the outputs of `R` are compared with `ĝ T i` and `ĝ'/T i`. -/
@[expose] noncomputable def hermite (R : List (QVec n) → ℚ → Alg S (Option (TransOut n))) (g g' ĝ ĝ' : ℚ) (j : ℕ)
    (P : List (QVec n) → ℕ → Alg S (Option (List (QVec n)))) (T : ℕ → ℚ) (Θ : List (QVec n)) :
    Alg S (Option (DescOut n)) := do
  let K ← .step [18, 2, 1] (rounds n g g')
  let B ← Alg.compute (lllList Θ)
  let B ← .step [18, 2, 2] B
  let long ← .step [18, 2, 3] (decide (2 ^ (astar g g' + K) * normalizedDet (latL Θ) < maxGramSchmidtNorm (fam B)))
  if long then pure none else if K = 0 then pure (some (.inl (B.take 1))) else descent R ĝ ĝ' j P T Θ B K

/-- P03 Appendix B.3, fourth rule: the number `2^t nd(X)` of the round `i`, rounded down. -/
@[expose] noncomputable def levelT (g g' : ℚ) (Θ : List (QVec n)) (i : ℕ) : ℚ :=
  leading (2 ^ (astar g g' + i - logb 2 g - 1.001) * normalizedDet (latL Θ)) 8

/-- The factor in `[2^0.0005, 2^0.001]` with which `g` is multiplied. -/
@[expose] def slack : ℚ := 1.0005

/-! ### Corollary 4.4, with an algorithm in the place of the oracle -/

/-- The size of a solution of `HSVP^±` within `g`. -/
@[expose] noncomputable def haarBd (g : ℚ) : RatMatrix n n → ℕ := Rand.ansBd ⌈g⌉₊.size

/-- P03 Corollary 4.4, applied to the algorithm `𝒜` for `HSVP^±`. -/
@[expose] noncomputable def viaHaar [Common.Coins S] [Draw.Reals] [Rand.Logs] (g δ : ℚ) (B : RatMatrix n n)
    (𝒜 : RatMatrix n n → Alg S (Option (RatVector n × Bool))) : Alg S (Option (Fin n → RatVector n)) :=
  (Rand.haarText g δ B).via (haarBd g) 𝒜

/-! ### The proof of Theorem 18.6 -/

/-- `(b, v)` solves `HSVP^±` within `c` on `X`; `b = true` names `X`, `b = false` its dual. -/
@[expose] def IsHsvpPm (c : ℝ) (X : Submodule ℤ (Vec (Fin n))) (p : Bool × QVec n) : Prop :=
  toSpace p.2 ∈ side X p.1 ∧ p.2 ≠ 0 ∧ ‖toSpace p.2‖ ≤ bif p.1 then c * normalizedDet X else c / normalizedDet X

/-- The vectors of an output, each with the bit that names its lattice. -/
@[expose] def DescOut.vectors : DescOut n → List (Bool × QVec n) :=
  Sum.elim (·.map (true, ·)) fun o => o.2.1.map (true, ·) ++ [(false, o.2.2)]

/-- A rational number `g₀ ∈ [1.01, 1.02] · 2^(a_*)`. -/
@[expose] noncomputable def gZero (g g' : ℚ) : ℚ := 1.02 * leading (2 ^ astar g g') 8

open Classical in
/-- The oracle that runs Algorithm 18.2 and answers with a solution of `HSVP^±` within `g₀`, if the output contains
one. The bit is `true` for the dual. -/
@[expose] noncomputable def hsvpOracle (R : List (QVec n) → ℚ → Alg S (Option (TransOut n))) (g g' g₀ : ℚ)
    (P : List (QVec n) → List (QVec n) → ℕ → Alg S (Option (List (QVec n)))) (Θ : QMat n) :
    Alg S (Option (QVec n × Bool)) := do
  let o ← hermite R g g' (slack * g) g' (2 * n) (P (cols Θ)) (levelT g g' (cols Θ)) (cols Θ)
  .step [18, 6, 3]
    ((o.bind fun a => a.vectors.find? fun p => IsHsvpPm g₀ (latL (cols Θ)) p).map fun p => (p.2, !p.1))

/-- The solution `x > 0` of `ξ (x + e^(-x)/2) = 1`. -/
@[expose] noncomputable def xSol (ξ : ℝ) : ℝ := sInf {x | 0 < x ∧ ξ * (x + 1 / 2 * exp (-x)) = 1}

/-- The numbers `ξ_i` of P03 Lemma 18.5. -/
@[expose] noncomputable def xi : ℕ → ℝ
  | 0 => 1
  | i + 1 => xi i * (1 + xSol (xi i))

/-- `i` is the least number with `ξ_i ≥ ξ`. -/
@[expose] def IsLevel (ξ : ℝ) (i : ℕ) : Prop := IsLeast {j | ξ ≤ xi j} i

/-- Methods that approximate `H₀ = h + G + 1.01` and `ξ_i`. -/
class SivpReals where
  height (g G₂ : ℚ) : HasApp (logb 2 g + logb 2 G₂ / 2 + 1.01)
  xi (i : ℕ) : HasApp (xi i)

/-- What the algorithm is given besides the basis: `nb`, `g`, `g'` and `⌊A⌋` (`none` is `∞`). -/
structure SivpPar : Type where
  nb : ℕ
  (g g' : ℚ)
  A : Option ℕ

/-- The constant `C₁`. -/
@[expose] def cOne : ℕ := 2200

/-- Coins and the algorithm `ℛ`. -/
abbrev TransAsk : Interface := Ask TransQ TransA

variable [PeelReals] [SivpReals] (p : SivpPar)

namespace SivpPar

/-- The approximation factor `γ = C₁ √nb 2^(a_*)`. -/
@[expose] noncomputable def γ : ℝ := cOne * √p.nb * 2 ^ astar p.g p.g'

/-- The rational number that replaces `4^G`: the formula for `G`, with `ω²` rounded up. -/
@[expose] noncomputable def G₂ : ℚ := (8.3 * cOne) ^ 2 * p.nb ^ 3 * omegaAbove p.nb (5 * p.nb)

/-- `4^w = 4^(a_*) 4^G` -/
@[expose] noncomputable def W : ℚ := 2 * p.g * p.g' * p.G₂

/-- The number `w`. -/
@[expose] noncomputable def w : ℝ := logb 2 p.W / 2

/-- The rational number in `[y₀ - 2, y₀]` that replaces `y₀`; for `A = ∞` only `min(nb, y₀)` matters. -/
@[expose] noncomputable def y₀ : ℚ := p.A.elim p.nb fun a => a / @appUp _ (SivpReals.height p.g p.G₂) (a.size + 2)

/-- `y₁ = y₀ - 4 r_*` -/
@[expose] noncomputable def y₁ : ℚ := p.y₀ - 4 * rstar p.nb

/-- The numbers `r̄_i`, with integers in `[ξ_i y₁ - 2, ξ_i y₁]`. -/
@[expose] noncomputable def rbar (i : ℕ) : ℕ := min p.nb ⌊app _ (h := SivpReals.xi i) (⌈p.y₁⌉₊.size + 1) * p.y₁ - 2⁻¹⌋₊

/-- The ranks up to which the algorithm of the step `i` solves SIVP. -/
@[expose] noncomputable def top (i : ℕ) : ℕ := max (p.rbar i) (min p.nb ⌊p.y₀⌋₊)

/-- These ranks and the numbers `r̄_i` for the steps `i < k`, the latest first. -/
@[expose] noncomputable def levels : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => (p.top k, p.rbar k) :: levels k

end SivpPar

variable [Draw.Reals] [Rand.Logs] [∀ h k, (smithTask h k).Method] [∀ n, (SIVP n 1).Method]

/-- The ranks below `C₁` and up to `a_*` are treated directly; otherwise `t` is run. -/
@[expose] noncomputable def orDirect (B : RatMatrix n n) (t : Alg S (Option (Fin n → QVec n))) :
    Alg S (Option (Fin n → QVec n)) :=
  if n < cOne then .step [18, 6, 1] (some ((SIVP n 1).run B))
  else if n ≤ astar p.g p.g' then (Alg.compute (lllList (cols B))).bind fun C => .step [18, 6, 2] (some (toFn C))
  else t

/-- The procedure of the induction step: Peel, with `r₁ = r`, `4^w = W` and the algorithm `𝒜` of the step before. -/
@[expose] noncomputable def peelWith (r : ℕ) (W : ℚ) (𝒜 : ∀ r, RatMatrix r r → Alg TransAsk (Option (Fin r → QVec r)))
    (Θ B : List (QVec n)) (i : ℕ) : Alg TransAsk (Option (List (QVec n))) :=
  let P : PeelPar n := ⟨p.nb, r, p.γ, p.w⟩
  (roundDesk P W Θ B i).peel (ratSubs 𝒜 W) P

/-- Corollary 4.4 applied to the oracle for `HSVP^±`, if Descent calls the procedure `P`. -/
@[expose] noncomputable def solveWith (g₀ : ℚ) (B : RatMatrix n n)
    (P : List (QVec n) → List (QVec n) → ℕ → Alg TransAsk (Option (List (QVec n)))) :
    Alg TransAsk (Option (Fin n → QVec n)) :=
  viaHaar g₀ 0.99 B (hsvpOracle (transVia (5 * n)) p.g p.g' g₀ P)

/-- A step of the induction, given the ranks of the steps before it. -/
@[expose] noncomputable def sivpLevel (W g₀ : ℚ) :
    List (ℕ × ℕ) → ∀ n, RatMatrix n n → Alg TransAsk (Option (Fin n → QVec n))
  | [], _, B => do
    let B ← .step [18, 6, 0] B
    orDirect p B (solveWith p g₀ B fun _ => trivialP)
  | (top, r) :: below, n, B => do
    let B ← .step [18, 6, 5] B
    if n ≤ top then sivpLevel W g₀ below n B else
      orDirect p B (solveWith p g₀ B (peelWith p r W (sivpLevel W g₀ below)))

/-- P03 Theorem 18.6, the algorithm for `ξ ≤ ξ_k`: the numbers are computed, and the step `k` of the induction is
carried out. -/
@[expose] noncomputable def sivpText (k n : ℕ) (B : RatMatrix n n) : Alg TransAsk (Option (Fin n → QVec n)) := do
  let (ranks, W, g₀) ← .step [18, 6, 4] (p.levels k, p.W, gZero p.g p.g')
  sivpLevel p W g₀ ranks n B

/-- Methods for all that the proof leaves open: approximations of real numbers, Smith normal forms, exact SIVP. -/
class SivpMethods where
  peel : PeelReals
  sivp : SivpReals
  draw : Draw.Reals
  logs : Rand.Logs
  smith : ∀ h k, (smithTask h k).Method
  exact : ∀ n, (SIVP n 1).Method

attribute [instance_reducible, instance] SivpMethods.peel SivpMethods.sivp SivpMethods.draw SivpMethods.logs
  SivpMethods.smith SivpMethods.exact

end QL.P03
