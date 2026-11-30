/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P02.DilateReduce
public import QLStatement.Base.Routines.Lists
public import Mathlib.Data.Int.Log
public import QLStatement.Base.Math.Approx

/-! TRUSTED; no machine here. Paper 2, Part 1: the numbers, and the algorithms that call a subroutine or an oracle. -/

public section

namespace QL.P02

open Real

/-! ## Part 1: the numbers that the algorithms choose or compute from their parameters -/

variable {n q : ℕ}

/-! ### Sections 4, 6 and 8 -/

/-- A value that suffices for the constant `C` of Proposition 6.3. -/
@[expose] def phaseC : ℕ := 14400

/-- A value that suffices for the constant `C` of Lemma 8.2. -/
@[expose] def stepC : ℕ := 200

/-- The integer `l` in the proofs of Theorems 6.6 and 8.3. -/
@[expose] def trialL (n : ℕ) : ℕ := n + 2 + Nat.clog 2 (9 * n ^ 5)

/-- The least `J` that satisfies the hypothesis of Proposition 6.3 for this `l`. -/
@[expose] def trialJ (n : ℕ) (κ K : ℚ) : ℕ := ⌈(phaseC * n ^ 5 * (n + trialL n) * K ^ 2 / κ ^ 2 : ℚ)⌉₊

/-- The parameter `J` in the proof of Theorem 8.3. -/
@[expose] def closestJ (n : ℕ) (b P κ K η : ℚ) : ℕ := max (trialJ n κ K) ⌈(stepC * (4 * b * P * η + trialL n) / κ : ℚ)⌉₊

/-! ### Rational approximations (Fact A.1 (b)) -/

/-- Methods that approximate the real numbers of the trials; `ρ = (s⁺ / s)²`, so that `Υ = ln ρ / 2`. -/
class Reals where
  eta (ε : ℚ) : HasApp √(log (2.001 / ε) / π)
  root (x : ℚ) : HasApp √x
  width (ρ t : ℚ) : HasApp (exp (t * (log ρ / 2)))
  cutoff (n m : ℕ) (δ ρ : ℚ) : HasApp (log (n * m * (log ρ / 2 + 1) / δ))
  wide (ρ : ℚ) : HasApp (π * log ρ)
  narrow : HasApp (2 * π)

/-- A value that suffices for the constant `C` in the definition of `T`. -/
@[expose] def cT : ℕ := 20

/-- A rational matrix within `2^(-p)` of `x A` in Frobenius norm. -/
@[expose] noncomputable def smulApx (x : ℝ) [h : HasApp x] (A : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) :
    Matrix (Fin n) (Fin n) ℚ :=
  QL.app x (p + Nat.clog 2 ⌈∑ i, ∑ j, |A i j|⌉₊) • A

section
variable [R : Reals]

/-- A rational number `η̂` with `η_ε(ℤ) ≤ η̂ ≤ 2 η_ε(ℤ)`. -/
@[expose] noncomputable def etaApx (ε : ℚ) : ℚ := app _ (h := R.eta ε) 3 + 1 / 8

/-- A rational number in `[√x, 1.01 √x]`, for `x ≥ 1`. -/
@[expose] noncomputable def rootApx (x : ℚ) : ℚ := app _ (h := R.root x) 8 + 1 / 256

/-- A rational number `σ'` with `σ' / (s e^(t' Υ)) ∈ [1, 1 + 2^(-p)]`. -/
@[expose] noncomputable def widthApx (ρ s t : ℚ) (p : ℕ) : ℚ := s * (app _ (h := R.width ρ t) (p + 2) + 2⁻¹ ^ (p + 2))

/-- A rational approximation of `T`. -/
@[expose] noncomputable def cutoffApx (n m : ℕ) (δ ρ : ℚ) (p : ℕ) : ℚ := cT * (m * n + app _ (h := R.cutoff n m δ ρ) p)

end

/-! ### Theorems A and 10.2, Propositions 11.5 and A.4 -/

/-- A value that suffices for the constant of Theorem A. -/
@[expose] def cA : ℕ := 256

/-- A value that suffices for the exponent in the choice of `ε` in the proof of Theorem A (b). -/
@[expose] def cClosest : ℕ := 20

/-- A value that suffices for the constant of Theorem 10.2. -/
@[expose] def cMod : ℕ := 256

/-- A value that suffices for the constants in the number of draws of `g` and in the bound for `ε`. -/
@[expose] def cM : ℕ := 24

/-- `ε = δ / (10⁵ n³ m²)` -/
@[expose] def epsOf (n m : ℕ) (δ : ℚ) : ℚ := δ / (10 ^ 5 * n ^ 3 * m ^ 2)

/-- `ε = (δ / (n m))^e` -/
@[expose] def epsPow (n m : ℕ) (δ : ℚ) (e : ℕ) : ℚ := (δ / (n * m)) ^ e

/-- The number `δ₀ = δ / (2 m ⌊β⌋)` of Lemma 8.5. -/
@[expose] def unitDelta (m bsq : ℕ) (δ : ℚ) : ℚ := δ / (2 * m * bsq.sqrt)

/-- A bound `K`, independent of `(B, s)`, for the parameter `13 N (Υ + 1) T`. -/
@[expose] def trialK (N n m : ℕ) (δ b η rs : ℚ) : ℕ :=
  let Y := Nat.clog 2 ⌈2 * b * η / rs⌉₊
  N * (13 * (Y + 1) * (cT * (m * n + Nat.clog 2 ⌈n * m * (Y + 1) / δ⌉₊)))

/-- The number `p` of Proposition A.4, for at most `l` draws. -/
@[expose] def coinP (n m K l : ℕ) (δ : ℚ) : ℕ := Nat.clog 2 ⌈10 ^ 8 * n ^ 5 * m * K ^ 3 * (l + 1) / δ⌉₊ + 8

/-- A bound for the size, in the encoding of the machine, of the integer vectors with `m` entries and squared norm at
most `β²`; the printed count of bits is `bits_sis_le`. -/
@[expose] def sisBd (m bsq : ℕ) : ℕ := m * (3 * m + 2 * bsq.size + 8) + 1

/-- The same for solutions of Module-SIS; the printed count of bits is `bits_msis_le`. -/
@[expose] def msisBd (N m bsq : ℕ) : ℕ := m * (3 * m + (N * (3 * N + (2 * bsq.size + 5)) + 1)) + 1

/-- The `c`-th nonzero integer in `[-s, s]`, counted from `0`, for `0 ≤ c < 2 s`. -/
@[expose] def nonzeroInt (s c : ℕ) : ℤ := if c < s then c - s else c - s + 1

/-- The `w`-th solution of `j ξ = h a` in `ℤ_q`, counted from `0`, for `h = gcd (j, q)` and `0 ≤ w < h`. -/
@[expose]
def unitRoot (j : ℤ) (a : ZMod q) (w : ℕ) : ZMod q := (Int.gcdA j q : ZMod q) * a + (w * (q / Int.gcd j q) : ℕ)

/-- `q^(1/e)` for the largest integer `e ≤ lg q` such that `q` is an `e`-th power. -/
@[expose] def primeOf (q : ℕ) : ℕ := ((Nat.log 2 q).findGreatest fun e => e.nthRoot q ^ e = q).nthRoot q

/-- The number of draws of `g` (`frameTries`, by `frameTries_eq`). -/
@[expose] def triesOf (n m : ℕ) (δ : ℚ) : ℕ := cM * (n + Nat.log 2 ⌊m / δ⌋₊)

/-- A bound for the number of draws. -/
@[expose] def msisDraws (n m R : ℕ) : ℕ := R * (n * n) + (m * n + 2 * m + 2)

end QL.P02

/-! ## Sections 4, 6, 8 and 10.1: the algorithms that call a subroutine or trials

The mark `[4, 4, 2]` is step 2 of Algorithm 4.4, and `[4, 4, 0]` its state at the beginning of a round; further
entries number the values that one step forms; the lines of a proof are numbered in their order. -/

namespace QL

namespace P02

open Matrix Alg

variable {n k : ℕ}

/-! ### Section 4 -/

section
variable {K : Type} [Field K]

/-- The `𝒪`-linear dilation (Section 10.1); `X` is the matrix of `x`. -/
@[expose] def dilO (N : ℕ) (X : Matrix (Fin n) (Fin n) K) (a : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  1 + (N * (a ⬝ᵥ a))⁻¹ • ∑ j ∈ Finset.range N, vecMulVec ((X ^ j) *ᵥ a) ((X ^ j) *ᵥ a)

end

/-- A rule that gives a nearest integer to `x`; in a tie it may look at the vector `a` and the position `i`. -/
class Ties where
  near {n : ℕ} (a : QVec n) (i : Fin n) (x : ℚ) : ℤ
  nearest {n : ℕ} (a : QVec n) (i : Fin n) (x : ℚ) (z : ℤ) : |x - near a i x| ≤ |x - z|

/-- The rule of the programs: ties upward. -/
@[expose, reducible] def Ties.upward : Ties := ⟨fun _ _ => round, fun _ _ => round_le⟩

/-- P02 Definition 4.1: the rounded vector. -/
@[expose] def rounded [Ties] (a : QVec n) : QVec n := fun i =>
  (Ties.near a i (a i / supNorm a * 2 ^ roundBits n) : ℚ) / 2 ^ roundBits n

/-- The subroutine Sub. -/
@[expose, reducible] def subSig (n : ℕ) : Interface := ⟨List (QVec n) × ℚ, fun _ => Answer n⟩

/-- Fact 2.1 (a): the algorithm of [LLL82] is run on the basis `B`. -/
@[expose] noncomputable def lllList (B : List (QVec n)) : Alg noInterface (List (QVec n)) := do
  let U ← lllText (gramL B)
  Alg.step [2, 1, 1] (combine B U)

/-- Fact 2.1 (d): the nearest plane algorithm is run on the basis `B` and the target `t`. -/
@[expose] noncomputable def nearestText (B : List (QVec n)) (t : QVec n) : Alg noInterface (QVec n) := do
  let z ← planeText (gramL B) (-coords B t)
  Alg.step [2, 1, 4] ((fun i => (-z i : ℤ) : Fin B.length → ℚ) ᵥ* rowsOf B)

/-- The computation in the proof of Lemma 2.2: a basis of `X / X₁` and lifts of its members to `X`. -/
@[expose] noncomputable def quotientText [∀ h k, (smithTask h k).Method] (B B₁ : List (QVec n)) :
    Alg noInterface (List (QVec n) × List (QVec n)) := do
  let Pr ← Alg.step [2, 2, 1] (1 - projL B₁)
  let U ← Alg.step [2, 2, 2] (pickBasis (B.map (Pr *ᵥ ·)))
  let A ← Alg.step [2, 2, 3] (adapted B B₁)
  let C ← Alg.step [2, 2, 4] ((A.drop B₁.length).map (Pr *ᵥ ·))
  let Q ← Alg.step [2, 2, 5] (basisFrom C U)
  Alg.step [2, 2, 6] (Q, Q.map (zSolve (listSpan ℤ B) (Pr.mulVecLin.restrictScalars ℤ)))

open Classical in
/-- The greedy algorithm (before Lemma 3.9). -/
@[expose] noncomputable def greedyText (S : List (QVec n)) : Alg noInterface (List (QVec n)) := do
  let S ← Alg.step [3, 9, 1] (S.insertionSort fun u v => normSq u ≤ normSq v)
  forEach S [] fun u T => Alg.step [3, 9, 2] (if u ∈ listSpan ℚ T then T else T ++ [u])

/-- The matrix `A`, the basis `B` and the number of dilations. -/
abbrev CutState (n : ℕ) : Type := QMat n × List (QVec n) × ℕ

/-- The list that a run returns. -/
@[expose] def CutOut.list (o : CutOut n) : List (QVec n) := o.elim [] (·.2.2)

/-- A change of step 1, given the bases before and after the removals. -/
abbrev Change (n : ℕ) : Type 1 := List (QVec n) → List (QVec n) → Alg noInterface (List (QVec n))

/-- If `r ≥ 1` and `‖b̃_r‖ > t`, remove `b_r`; `g` lists the numbers `‖b̃_i‖²`, which a removal does not change. -/
@[expose] def removal (t : ℚ) (g : List ℚ) (B : List (QVec n)) : Alg noInterface (List (QVec n) ⊕ List (QVec n)) :=
  .step [4, 4, 1, 1] (if B ≠ [] ∧ t ^ 2 < g.getD (B.length - 1) 0 then .inl B.dropLast else .inr B)

/-- While `r ≥ 1` and `‖b̃_r‖ > t`, remove `b_r`. -/
@[expose] def removals (t : ℚ) (B : List (QVec n)) : Alg noInterface (List (QVec n)) :=
  (Alg.step [4, 4, 1, 0] (List.ofFn (gsSq (gramL B)))).bind fun g => .loop (removal t g) B

section
variable [τ : Ties] (D : QVec n → QMat n) (fix : Change n)

/-- P02 Algorithm 4.4, step 1. -/
@[expose] noncomputable def stepOne (d : ℚ) (B : List (QVec n)) : Alg noInterface (List (QVec n)) := do
  let B' ← lllList B
  let B ← removals (2 * d) B'
  fix B' B

/-- P02 Algorithm 4.4, step 2: the rounded vector `a'`, in the second case. -/
@[expose] noncomputable def roundedDir (J : ℕ) : Answer n → Option (QVec n)
  | some (.inr a) => if a ≠ 0 ∧ J < 3 * n ^ 2 then some (rounded a) else none
  | _ => none

/-- P02 Algorithm 4.4, step 2: the dilation along `a'`; else the output for a list, or failure. -/
@[expose] noncomputable def cutAct (A : QMat n) (B : List (QVec n)) (J : ℕ) (o : Answer n) :
    Option (QVec n) → CutState n ⊕ CutOut n
  | some a' => .inl (D a' * A, B.map (D a' *ᵥ ·), J + 1)
  | none => .inr ((o.bind Sum.getLeft?).map fun S => (A, B.map (A⁻¹ *ᵥ ·), S.map (A⁻¹ *ᵥ ·)))

/-- P02 Algorithm 4.4, steps 1 and 2. -/
@[expose] noncomputable def cutRound (d : ℚ) (s : CutState n) : Alg (subSig n) (CutState n ⊕ CutOut n) := do
  let s ← Alg.step [4, 4, 0] s
  let B ← compute (stepOne fix d s.2.1)
  if B = [] then Alg.step [4, 4, 1, 2] (.inr (some (s.1, [], []))) else
    let o ← ask (S := subSig n) (B, 2 * d)
    let a' ← Alg.step [4, 4, 2, 1] (roundedDir s.2.2 o)
    Alg.step [4, 4, 2, 2] (cutAct D s.1 B s.2.2 o a')

/-- Algorithm 4.4 with the dilations `D` and the change `fix` of step 1. -/
@[expose]
noncomputable def cutWith (B : List (QVec n)) (d : ℚ) : Alg (subSig n) (CutOut n) := .loop (cutRound D fix d) (1, B, 0)

/-- The set `𝒟` of Lemma 3.10 (`mem_scaleList`). -/
@[expose] def scaleList (B : List (QVec n)) : List ℚ :=
  (((List.ofFn (gsSq (gramL B))).flatMap fun g => ((List.range (2 * B.length + 1)).map fun j : ℕ =>
    (2 : ℚ) ^ (Int.clog 4 (g / 4 ^ B.length) + j)).filter fun d => d ^ 2 ≤ 4 ^ B.length * g)).dedup

open Classical in
/-- The algorithm of Corollary 4.6, with the algorithm `cut` for each number of `𝒟`. -/
@[expose] noncomputable def scalesWith (cut : List (QVec n) → ℚ → Alg (subSig n) (CutOut n)) (B : List (QVec n)) :
    Alg (subSig n) (List (QVec n)) := do
  let B ← compute (lllList B)
  let 𝒟 ← Alg.step [4, 6, 1] (scaleList B)
  let o ← mapA 𝒟 (cut B)
  let S ← Alg.step [4, 6, 2] (B ++ (o.flatMap CutOut.list).filter (· ∈ listSpan ℤ B))
  compute (greedyText S)

end

/-- No change. -/
@[expose] def unchanged : Change n := fun _ B => .pure B

/-- P02 Algorithm 4.4: DilateReduce. Its executions are runs in the sense of `PaperDetails/P02/DilateReduce`, where the
LLL algorithm is a relation (`DilateReduce.returns_of_logged`). -/
noncomputable abbrev cut [τ : Ties] : List (QVec n) → ℚ → Alg (subSig n) (CutOut n) := cutWith dil unchanged

/-- The algorithm of Corollary 4.6. -/
noncomputable abbrev scales [τ : Ties] : List (QVec n) → Alg (subSig n) (List (QVec n)) := scalesWith cut

/-! ### Section 10.1 -/

/-- The sequence `b_1, x b_1, …, x^(N-1) b_1, b_2, …` -/
@[expose] def orbit (N : ℕ) (X : QMat n) (B : List (QVec n)) : List (QVec n) :=
  B.flatMap fun b => (List.range N).map fun j => (X ^ j) *ᵥ b

section
variable [∀ h k, (smithTask h k).Method]

/-- The basis of `M⁻ ∩ S` from Fact 2.1 (c), for a basis `G ⊆ M⁻` of the space `S`. -/
@[expose] noncomputable def meetBasis (B' G : List (QVec n)) : List (QVec n) := (adapted B' G).take G.length

/-- The change of step 1 in Algorithm 10.6. -/
@[expose] noncomputable def fixO (N : ℕ) (X : QMat n) : Change n := fun B' B => do
  let removed ← Alg.step [10, 6, 0] (decide (B.length < B'.length ∧ B ≠ []))
  if removed then
    let G ← Alg.step [10, 6, 1] (pickBasis (orbit N X B))
    let M ← Alg.step [10, 6, 2] (meetBasis B' G)
    let C ← Alg.step [10, 6, 3] (basisFrom M G)
    lllList C
  else .pure B

/-- P02 Algorithm 10.6. -/
noncomputable abbrev cutO [Ties] (N : ℕ) (X : QMat n) : List (QVec n) → ℚ → Alg (subSig n) (CutOut n) :=
  cutWith (dilO N X) (fixO N X)

/-- The algorithm of Corollary 4.6 for module lattices (Proposition 10.7). -/
noncomputable abbrev scalesO [τ : Ties] (N : ℕ) (X : QMat n) : List (QVec n) → Alg (subSig n) (List (QVec n)) :=
  scalesWith (cutO N X)

end

/-! ### Section 6 -/

/-- The output of a trial with a rational matrix. -/
abbrev QOut (n : ℕ) : Type := QMat n × Option (QVec n)

/-- Access to trials with rational matrices. -/
@[expose, reducible] def trialSig (n : ℕ) : Interface := ⟨List (QVec n) × ℚ, fun _ => QOut n⟩

/-- `R̂` for rational matrices. -/
@[expose] def meanQ (o : List (QOut n)) : QMat n := (o.length : ℚ)⁻¹ • (o.map (·.1)).sum

/-- `𝒮` -/
@[expose] def listQ (o : List (QOut n)) : List (QVec n) := o.filterMap (·.2)

/-- `J` runs of the trial for `(B, s)`. -/
@[expose] def runTrials (J : ℕ) (B : List (QVec n)) (s : ℚ) : Alg (trialSig n) (List (QOut n)) :=
  .collect J fun _ => .ask (S := trialSig n) (B, s)

/-- A column whose diagonal entry is maximal. -/
@[expose] def maxCol (R : QMat n) : QVec n := ((List.finRange n).argmax fun j => R j j).elim 0 R.col

/-- The least integer `i ≥ 0` with `2^(i+1) r ≥ ‖B̃‖`. -/
@[expose] def startIdx (B : List (QVec n)) (r : ℚ) : ℕ := Nat.clog 4 ⌈gsMaxSq B / r ^ 2⌉₊ - 1

/-- The new basis in the last case of step 2. -/
@[expose] noncomputable def newBasis (B 𝒮 : List (QVec n)) : Alg noInterface (List (QVec n)) := do
  let C ← Alg.step [6, 4, 2, 4] (basisFrom B (pickBasis 𝒮))
  lllList C

open Classical in
/-- P02 Algorithm 6.4, step 2: what is done with the outputs of the runs. -/
@[expose] noncomputable def passNext (κ : ℚ) (B : List (QVec n)) (i : ℕ) (o : List (QOut n)) :
    Alg noInterface ((List (QVec n) × ℕ) ⊕ Answer n) := do
  let R ← Alg.step [6, 4, 2, 0, 1] (meanQ o)
  let 𝒮 ← Alg.step [6, 4, 2, 0, 2] (listQ o)
  if κ / 4 ≤ R.trace then Alg.step [6, 4, 2, 1] (.inr (some (.inr (maxCol R)))) else
    match B.find? (· ∉ listSpan ℚ 𝒮) with
    | some u => Alg.step [6, 4, 2, 2] (.inr (some (.inr (u - projL 𝒮 *ᵥ u))))
    | none => if i = 0 then Alg.step [6, 4, 2, 3] (.inr (some (.inl 𝒮))) else
        let B ← newBasis B 𝒮
        .pure (.inl (B, i - 1))

/-- P02 Algorithm 6.4, step 2. -/
@[expose] noncomputable def passRound (J : ℕ) (κ s₀ : ℚ) (x : List (QVec n) × ℕ) :
    Alg (trialSig n) ((List (QVec n) × ℕ) ⊕ Answer n) := do
  let x ← Alg.step [6, 4, 0] x
  let o ← runTrials J x.1 (2 ^ x.2 * s₀)
  compute (passNext κ x.1 x.2 o)

/-- P02 Algorithm 6.4: IterateTrials; `η` is the number `η̂`. -/
@[expose] noncomputable def pass (J : ℕ) (b P κ η : ℚ) (B : List (QVec n)) (d : ℚ) : Alg (trialSig n) (Answer n) := do
  let s₀ ← Alg.step [6, 4, 1, 1] (P * η * d)
  let i ← Alg.step [6, 4, 1, 2] (startIdx B (b * s₀))
  .loop (passRound J κ s₀) (B, i)

/-- The text `t`, with Algorithm 6.4 for the parameter `J` as the subroutine Sub. -/
@[expose]
noncomputable def viaTrials {α : Type} (J : ℕ) (b P κ η : ℚ) (t : Alg (subSig n) α) : Alg (trialSig n) α := do
  let ⟨J⟩ ← Alg.step [6, 6, 1] (UnaryNumber.mk J)
  t.subst (S := subSig n) fun q => pass J b P κ η q.1 q.2

/-- The algorithm of Theorem 6.6, from an algorithm `t` as in Corollary 4.6. -/
@[expose] noncomputable def fromTrialsWith (t : List (QVec n) → Alg (subSig n) (List (QVec n)))
    (b P κ K η : ℚ) (B : List (QVec n)) : Alg (trialSig n) (List (QVec n)) :=
  viaTrials (trialJ n κ K) b P κ η (t B)

/-- The algorithm of Theorem 6.6. -/
noncomputable abbrev fromTrials : (b P κ K η : ℚ) → List (QVec n) → Alg (trialSig n) (List (QVec n)) :=
  fromTrialsWith (scales (τ := .upward))

/-- The same for module lattices (proof of Theorem 10.2). -/
noncomputable abbrev fromTrialsO [∀ h k, (smithTask h k).Method] (N : ℕ) (X : QMat n) :
    (b P κ K η : ℚ) → List (QVec n) → Alg (trialSig n) (List (QVec n)) :=
  fromTrialsWith (scalesO (τ := .upward) N X)

/-! ### Section 8 -/

/-- The basis of `L_d = (L₀ × {0}) + ℤ (t, d/2)`. -/
@[expose] def embed (B : List (QVec k)) (t : QVec k) (d : ℚ) : List (QVec (k + 1)) :=
  B.map (fun x => Fin.snoc x 0) ++ [Fin.snoc t (d / 2)]

open Classical in
/-- The candidates: the `x ∈ L₀` such that `(t - x, d/2)` is the difference of two members of `S`. -/
@[expose]
noncomputable def candidates (B : List (QVec k)) (t : QVec k) (d : ℚ) (S : List (QVec (k + 1))) : List (QVec k) :=
  (S.flatMap fun u => S.map fun u' => u - u').filterMap fun w =>
    if w (.last k) = d / 2 ∧ t - Fin.init w ∈ listSpan ℤ B then some (t - Fin.init w) else none

/-- The run for the number `d = 2^(2 - j) r̂`. -/
@[expose]
noncomputable def embedRun (B : List (QVec k)) (t : QVec k) (r : ℚ) (j : ℕ) : Alg (subSig (k + 1)) (List (QVec k)) := do
  let d ← Alg.step [8, 3, 4] (4 * r / 2 ^ j)
  let o ← cut (τ := .upward) (embed B t d) d
  Alg.step [8, 3, 5] (candidates B t d o.list)

open Classical in
/-- The algorithm in the proof of Theorem 8.3, over the subroutine Sub. -/
@[expose] noncomputable def closestSub (B : List (QVec k)) (t : QVec k) : Alg (subSig (k + 1)) (QVec k) := do
  let inside ← Alg.step [8, 3, 1] (decide (t ∈ listSpan ℤ B))
  if inside then Alg.step [8, 3, 2] t else
    let B₀ ← compute (lllList B)
    let v₀ ← compute (nearestText B₀ t)
    let r ← Alg.step [8, 3, 3] ((2 : ℚ) ^ Int.clog 4 (normSq (v₀ - t)))
    let S ← mapA (List.range (k + 4)) (embedRun B t r)
    Alg.step [8, 3, 6] ((Common.closest t (v₀ :: S.flatten)).getD t)

/-- The algorithm of Theorem 8.3. -/
@[expose]
noncomputable def closest (b P κ K η : ℚ) (B : List (QVec k)) (t : QVec k) : Alg (trialSig (k + 1)) (QVec k) :=
  viaTrials (closestJ (k + 1) b P κ K η) b P κ η (closestSub B t)

end P02

end QL
