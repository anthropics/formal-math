/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import QLStatement.Base.Routines.Draw
public import QLStatement.P02.Text.One
public import QLStatement.Base.Routines.Perturbed
public import QLStatement.Base.Tasks.Hermite

/-! TRUSTED; no machine here. Paper 2, Part 2: random lattices; Algorithms 14.1, 15.2, 16.2 and 17.3. -/

public section

namespace QL.P02.End

open Common Real MeasureTheory
open Euclid (dual)
open scoped ENNReal Matrix.Norms.L2Operator

/-! ## Random integer lattices and perturbed Haar-random lattices

The problems are those of `PaperDefs`: `HermiteSVPOrDual` for P02 Definition 12.1 and P03 Definition 4.1, and
`PrimalDualPair` for P02 Definition 17.1. -/

variable (n : ℕ)

/-- P02 Definition 12.2: the distribution `𝒲_n`, on the Hermite normal forms (Section 13.2), which stand for the
sublattices of `ℤ^n` of finite index; the index is the determinant. On rational matrices it is `randomLattice`. -/
@[expose] noncomputable def WnZ : PMF (Matrix (Fin n) (Fin n) ℤ) := .weighted (latticeWeight n) 1

/-- A lattice of rank `n` in `ℝ^n` is given by its determinant `τ > 0` and a lattice of determinant `1`. -/
abbrev Lats : Type := ℝ × Haar.LatticeSpace n

/-- The lattice `τ^(1/n) Z`. -/
@[expose] noncomputable def Lats.lat {n : ℕ} (Y : Lats n) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (Haar.lattice Y.2).map ((LinearMap.lsmul ℝ _ (Y.1 ^ (n : ℝ)⁻¹)).restrictScalars ℤ)

/-- P02 Definition 13.3, in `ℝ^n`: Haar-random up to scaling, a mixture over `τ > 0` of the distributions of `τ^(1/n) Z`
with a Haar-random `Z`. It agrees with `Haar.UpToScaling` (`upToScaling_iff`). -/
@[expose] def HaarScaled {n : ℕ} (P : Measure (Lats n)) : Prop :=
  ∃ (ν : Measure ℝ) (μ : Measure (Haar.LatticeSpace n)), IsProbabilityMeasure ν ∧ ν (Set.Iic 0) = 0 ∧
    Haar.IsHaarRandom μ ∧ P = ν.prod μ

/-- P02 Definition 16.5; P03 Definition 4.3: `ν` is the distribution of `Θ` for random variables `Y`, `T`, `Θ`, of joint
distribution `P`, that satisfy (Perturbed Haar). -/
@[expose] def Perturbed {n : ℕ} (ν : PMF (RatMatrix n n)) : Prop :=
  ∃ P : Measure (Lats n × Matrix (Fin n) (Fin n) ℝ × RatMatrix n n), IsProbabilityMeasure P ∧ HaarScaled P.fst ∧
    (∀ᵐ z ∂P, z.1.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ‖z.2.1 - 1‖ ≤ 2⁻¹ ^ (5 * n) ∧ HasIndependentColumns z.2.2 ∧
      latticeOf z.2.2 = z.1.lat.map ((Matrix.toEuclideanLin z.2.1).restrictScalars ℤ)) ∧ P.snd.snd = ν.toMeasure

end QL.P02.End

namespace QL.P02.Rand

open Matrix End Real
open scoped ENNReal

universe v

/-- `ℤ^(n × n)` -/
abbrev IMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℤ

/-- The constant `C` in the assumption `n ≥ C` of Part 2. -/
@[expose] def nZero : ℕ := 1000

/-- The instructions of the algorithms of Part 2: marks, two procedures on bases, and the random choices. -/
structure Draws (m : Type → Type v) (n : ℕ) : Type (max 1 v) where
  /-- `step l a`: the printed line `l` gives the value `a`; the line `0` is that of the parameters and the input,
  the section `101` is Appendix A -/
  step : ∀ {α : Type} [Enc α], List ℕ → α → m α
  /-- the LLL-reduced basis that the algorithm of Fact 2.1 (a) computes -/
  reduce : QMat n → m (QMat n)
  /-- `orth G L`: the Gram-Schmidt orthogonalization, which has found `G` so far, goes on with the members of `L` -/
  orth : List (QVec n) → List (QVec n) → m (List (QVec n))
  /-- a uniform bit -/
  bit : m Bool
  /-- `p` uniform binary digits, as a number below `2^p` -/
  bits : ℕ → m ℕ
  /-- `cols B s² C`: columns from the discrete Gaussians of width `s` on `B ℤ^n` with the columns of `C` as centers -/
  cols : QMat n → ℚ → QMat n → m (QMat n)
  /-- `d_2, …, d_n` -/
  zetas : m (Fin n → ℕ)
  /-- uniform on `{0, …, a - 1}` -/
  unif : ℕ → m ℕ
  /-- `true` with probability `θ` -/
  bern : ℚ → m Bool
  /-- `true` with probability `ω(τ)` -/
  bernW : ℚ → m Bool
  /-- uniform among the matrices in Hermite normal form with a given diagonal -/
  hnf : (Fin n → ℕ) → m (IMat n)

variable {n : ℕ} {m : Type → Type v} [Monad m] (D : Draws m n) {α β : Type}

/-- The LLL algorithm (Fact 2.1 (a)) for the columns of a matrix. -/
@[expose] noncomputable def reduceText {S : Interface} (B : QMat n) : Alg S (QMat n) :=
  (Alg.compute (lllList (cols B))).bind fun l => .pure (ofCols l)

/-- The Gram-Schmidt vector of `v` after the Gram-Schmidt vectors `G`; those that are zero contribute nothing. -/
@[expose] def gsNext (G : List (QVec n)) (v : QVec n) : QVec n := v - (G.map fun u => (v ⬝ᵥ u / normSq u) • u).sum

/-- Algorithm 17.3, step 1: the Gram-Schmidt vectors `G`, followed by those of the members of `L`. -/
@[expose] def orthText {S : Interface} (G L : List (QVec n)) : Alg S (List (QVec n)) :=
  Alg.forEach L G fun v G => do
    let w ← Alg.step [17, 3, 1, 1] (gsNext G v)
    pure (G ++ [w])

/-- The result of `orthText`. -/
@[expose] def gsFrom (G L : List (QVec n)) : List (QVec n) := L.foldl (fun G v => G ++ [gsNext G v]) G

/-- `∑ u uᵀ / ‖u‖²`, the orthogonal projection onto the span of pairwise orthogonal vectors `u`. -/
@[expose] def projSum (G : List (QVec n)) : QMat n := (G.map fun u => (normSq u)⁻¹ • vecMulVec u u).sum

/-- Go on with `k` unless the run has failed. -/
abbrev orFail (k : α → m (Option β)) (o : Option α) : m (Option β) := o.elim (pure none) k

/-- The printed line `l` draws a sample by `t`. -/
@[expose] def Draws.draw [Enc α] (l : List ℕ) (t : m α) : m α := t >>= D.step l

/-- The printed line `l` says "fail if `p`"; `k` follows. -/
@[expose] def Draws.failIf (l : List ℕ) (p : Prop) [Decidable p] (k : m (Option α)) : m (Option α) := do
  let failed ← D.step l (decide p)
  if failed then pure none else k

/-! ## Exact samples -/

/-- The LLL-reduced basis that is computed from `B`. -/
@[expose] noncomputable def redOf (B : QMat n) : QMat n := ofCols (combine (cols B) (lllRat (gramL (cols B))))

/-- The last `n` vectors of the Gram-Schmidt orthogonalization of the members of `B` and `e_1, …, e_n`. -/
@[expose] noncomputable def gsTail (B : List (QVec n)) : List (QVec n) := (List.finRange n).map fun j : Fin n =>
  Pi.single j 1 - projL (B ++ ((List.finRange n).take j).map (Pi.single · 1)) *ᵥ Pi.single j 1

/-- The distribution with `Pr[d] = d^(-j) / ζ(j)` for `d ≥ 1` (`j ≥ 2`). -/
@[expose] noncomputable def zetaLaw (j : ℕ) : PMF ℕ := .weighted (fun d => if d = 0 then 0 else (d : ℝ≥0∞)⁻¹ ^ j) 1

/-- The independent variables `d_2, …, d_n`, at the indices `1, …, n - 1`; the entry at `0` is `1`, so that `d_* = ∏ i,
d i`. -/
@[expose] noncomputable def zetasLaw (n : ℕ) : PMF (Fin n → ℕ) :=
  PMF.pi fun i => if i.1 = 0 then .pure 1 else zetaLaw (i + 1)

/-- The uniform distribution on the matrices in Hermite normal form with diagonal `d`. -/
@[expose] noncomputable def hnfLaw (d : Fin n → ℕ) : PMF (IMat n) :=
  (PMF.pi fun p : Fin n × Fin n => if p.1 < p.2 then uniformBelow (d p.1) else
    .pure (if p.1 = p.2 then d p.1 else 0)).map fun f => of fun i j => f (i, j)

/-- The discrete Gaussian of width `s` with center `c` on the lattice with the basis `B`. -/
@[expose] noncomputable def ptLaw (B : QMat n) (s : ℝ) (c : Vec (Fin n)) : PMF (QVec n) :=
  (gaussianLaw fun x : listSpan ℤ (cols B) => ‖toSpace x.1 - c‖ ^ 2 / s ^ 2).map (↑)

/-- A matrix with independent columns, the `j`-th from the discrete Gaussian whose center is the `j`-th column of
`C`. -/
@[expose] noncomputable def colsLaw (B : QMat n) (s : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) : PMF (QMat n) :=
  (PMF.pi fun j => ptLaw B s (WithLp.toLp 2 (C.col j))).map fun f => of fun i j => f j i

/-- Exact samples. -/
@[expose] noncomputable def exact (n : ℕ) : Draws PMF n where
  step _ := pure
  reduce B := pure (redOf B)
  orth G L := pure (gsFrom G L)
  bit := .uniformOfFintype Bool
  bits p := uniformBelow (2 ^ p)
  cols B s C := colsLaw B √s (C.map (↑))
  zetas := zetasLaw n
  unif := uniformBelow
  bern θ := PMF.bernoulliReal θ
  bernW τ := PMF.bernoulliReal (tent τ)
  hnf := hnfLaw

/-! ## The query procedure -/

/-- `h₀ = 2^(-12 n) s` -/
@[expose] def hZero (n : ℕ) (s : ℚ) : ℚ := 2⁻¹ ^ (12 * n) * s

/-- `s₀ = 2^(-9 n) s` -/
@[expose] def sZero (n : ℕ) (s : ℚ) : ℚ := 2⁻¹ ^ (9 * n) * s

/-- Step 1: the matrix `U₁`, for a rational `σ`. -/
@[expose] def noise (s σ : ℚ) : m (QMat n) := D.cols (hZero n s • 1) (σ ^ 2 / (100 * n)) (σ • 1)

/-- Step 2: the number `d_1` for `x = m₀ / d_*`, or failure. The set `I` consists of `lo, …, lo + c - 1`. -/
@[expose] def firstEntry (x : ℚ) : m (Option ℕ) := do
  let lo ← D.step [14, 1, 2, 3, 1] (⌊49 / 100 * x⌋₊ + 1)
  let c ← D.step [14, 1, 2, 3, 2] (⌈205 / 100 * x⌉₊ - lo)
  D.failIf [14, 1, 2, 4] (c = 0) do
    let j ← D.unif c
    let d ← D.step [14, 1, 2, 5] (lo + j)
    let keep ← D.draw [14, 1, 2, 6] (D.bern (c / (4 * d)))
    pure (if keep then some d else none)

/-- The tuple `(d, z_2, …, z_n)`. -/
@[expose] def withFirst (d : ℕ) (z : Fin n → ℕ) : Fin n → ℕ := fun i => if i.1 = 0 then d else z i

/-- Step 2, sparsification: the matrix `H`, or failure. -/
@[expose] def sparsify (m₀ : ℚ) : m (Option (IMat n)) := do
  let z ← D.draw [14, 1, 2, 1] D.zetas
  let dStar ← D.step [14, 1, 2, 2] (∏ i, z i)
  firstEntry D (m₀ / dStar) >>= orFail fun d => do
    let H ← D.draw [14, 1, 2, 7] (D.hnf (withFirst d z))
    pure (some H)

/-- P02 Remark 14.3: step 2 for `B = Id` and `m₀ = S^n`, followed by a rejection step. -/
@[expose] def sampleWn : m (Option (IMat n)) :=
  sparsify D (dilation n ^ n) >>= orFail fun H => do
    let keep ← D.draw [14, 3] (D.bernW (H.det / dilation n ^ n))
    pure (if keep then some H else none)

/-- Step 3, randomized rounding: the basis `S⁻¹ B'` and the matrix `Ũ`, or failure. -/
@[expose] def rounding (B : QMat n) (s : ℚ) (U₁ : QMat n) (H : IMat n) : m (Option (QMat n × QMat n)) := do
  let BH ← D.step [14, 1, 3, 1] (B * ratM H)
  let B' ← D.reduce BH
  D.failIf [14, 1, 3, 2] ((sZero n s * dilation n) ^ 2 < (4 * n) ^ 2 * gsMaxSq (cols B')) do
    let C ← D.step [14, 1, 3, 3] ((dilation n : ℚ)⁻¹ • B')
    let U ← D.draw [14, 1, 3, 4] (D.cols C (sZero n s ^ 2) U₁)
    D.failIf [14, 1, 3, 5] (U.det = 0) (pure (some (C, U)))

/-- The rest of step 1 and steps 2 and 3, given `U₁`. -/
@[expose] def toRound (B : QMat n) (s : ℚ) (U₁ : QMat n) : m (Option (QMat n × QMat n)) := do
  let m₀ ← D.step [14, 1, 1, 2] (|U₁.det| / |B.det|)
  D.failIf [14, 1, 1, 3] (U₁.det = 0) (sparsify D m₀ >>= orFail (rounding D B s U₁))

/-- The integer matrix `N` with `U = C N`. -/
@[expose] noncomputable def coords (C U : QMat n) : IMat n := (C⁻¹ * U).map Rat.num

/-- The test of Definition 13.6 for a matrix in Hermite normal form of determinant `d`. -/
@[expose] noncomputable def testEligible (H : IMat n) (d : ℤ) : m Bool := do
  let R ← D.reduce (ratM H)
  let R' ← D.reduce (ratM H)⁻¹ᵀ
  D.step [13, 6] (decide (((dilation n ^ n : ℤ) < 2 * d ∧ d < 2 * dilation n ^ n) ∧
    gsMaxSq (cols R) ≤ (2 ^ n * dilation n) ^ 2 ∧ gsMaxSq (cols R') ≤ (2 ^ n / dilation n) ^ 2))

/-- Step 4, given `S⁻¹ B'` and `Ũ`: the query `HNF(ℒ)` and `Ũ`, or failure. -/
@[expose] noncomputable def stepFour (x : QMat n × QMat n) : m (Option (IMat n × QMat n)) := do
  let N ← D.step [14, 1, 4, 1] (coords x.1 x.2)
  let d ← D.step [14, 1, 4, 2] |N.det|
  let keep ← D.draw [14, 1, 4, 3] (D.bernW (d / dilation n ^ n))
  if keep then do
    let H ← D.step [14, 1, 4, 4] (hnfCols Nᵀ)
    let eligible ← testEligible D H d
    pure (if eligible then some (H, x.2) else none)
  else pure none

/-- Steps 2 to 4, given `U₁`. -/
@[expose] noncomputable def toQuery (B : QMat n) (s : ℚ) (U₁ : QMat n) : m (Option (IMat n × QMat n)) :=
  toRound D B s U₁ >>= orFail (stepFour D)

/-- Step 5: `valid H` queries the oracle on `H`, tests the answer and returns the vector `u` of a valid answer. -/
@[expose] def answer (valid : IMat n → m (Option (QVec n))) (q : IMat n × QMat n) :
    m (Option (IMat n × QMat n × Option (QVec n))) := do
  let u ← valid q.1
  pure (some (q.1, q.2, u))

/-- The course of a run of the query procedure: `U₁` and, if step 5 is reached, the query, `Ũ`, and the vector `u` of
a valid answer. -/
abbrev Run (n : ℕ) : Type := QMat n × Option (IMat n × QMat n × Option (QVec n))

/-- The vector `w̄ = S Ũ u`, which is returned if `ψ = 1`. -/
@[expose] def Run.vec (r : Run n) : Option (QVec n) :=
  r.2.bind fun q => q.2.2.map fun u => (dilation n : ℚ) • q.2.1 *ᵥ u

/-- The output of the query procedure: `U₁` and, if `ψ = 1`, the vector `w̄`. -/
abbrev Output (n : ℕ) : Type := QMat n × Option (QVec n)

/-- The steps of Algorithm 14.1 up to the test of the answer; `first` draws `U₁`. -/
@[expose] noncomputable def course (first : m (QMat n)) (valid : IMat n → m (Option (QVec n))) (B : QMat n) (s : ℚ) :
    m (Run n) := do
  let U₁ ← D.draw [14, 1, 1, 1] first
  let o ← toQuery D B s U₁ >>= orFail (answer valid)
  pure (U₁, o)

/-- P02 Algorithm 14.1. -/
@[expose] noncomputable def probe (first : m (QMat n)) (valid : IMat n → m (Option (QVec n))) (B : QMat n) (s : ℚ) :
    m (Output n) := do
  let r ← course D first valid B s
  let w ← D.step [14, 1, 5] r.vec
  pure (r.1, w)

/-! ## The dual oracle -/

/-- `t₀ = 2^(-5 n)` -/
@[expose] def tZero (n : ℕ) : ℚ := 2⁻¹ ^ (5 * n)

/-- `s₁ = 2^(8 n) S` -/
@[expose] def sOne (n : ℕ) : ℚ := 2 ^ (8 * n) * dilation n

/-- A matrix `A` from `𝒟_ℒ`, drawn with the LLL-reduced basis of `ℒ`. -/
@[expose] def drawRows (H : IMat n) : m (IMat n) := do
  let R ← D.reduce (ratM H)
  let A ← D.cols R (sOne n ^ 2) ((dilation n ^ 2 : ℚ) • 1)
  D.step [15, 2, 1] (Aᵀ.map Rat.num)

/-- `χ(A) = 1`: `‖A - S² Id‖_F ≤ t₀ S²`. -/
@[expose] def NearS (A : IMat n) : Prop := ∑ i, ∑ j, (ratM A - (dilation n ^ 2 : ℚ) • (1 : QMat n)) i j ^ 2 ≤
  (tZero n * dilation n ^ 2) ^ 2

instance (A : IMat n) : Decidable (NearS A) := by unfold NearS; infer_instance

/-- The Hermite normal form of `Nᵀ ℤ^n`, where `U = C N`. -/
@[expose] noncomputable def dualHnf (C U : QMat n) : IMat n := hnfCols (coords C U)ᵀ

/-- The Hermite normal form of `A ℒ^* = A H⁻ᵀ ℤ^n`, which is `Nᵀ ℤ^n` for `Aᵀ = H N`. -/
@[expose] noncomputable def flip (H A : IMat n) : IMat n := dualHnf (ratM H) (ratM Aᵀ)

/-- P02 Algorithm 15.2: the dual oracle `𝒜^∨` of `ask`. With the matrix `A` it hands on the basis `HNF(A ℒ^*)`, which
the tests of validity read. -/
@[expose] noncomputable def mirror (ask : IMat n → m α) (H : IMat n) : m (Option (IMat n × IMat n × α)) := do
  let A ← drawRows D H
  D.failIf [15, 2, 2] (¬NearS A) do
    let H' ← D.step [15, 2, 3] (flip H A)
    let a ← ask H'
    pure (some (A, H', a))

/-! ## Hermite-SVP -/

open Classical in
/-- The vector of a solution in the dual lattice. -/
@[expose] noncomputable def dualSol (g : ℚ) (H : IMat n) (a : Option (QVec n × Bool)) : Option (QVec n) :=
  a.bind fun a => if a.2 = true ∧ (HermiteSVPOrDual n g).IsSolution (ratM H) a then some a.1 else none

open Classical in
/-- The vector `A⁻¹ u'` for an answer that consists of `A` and a solution in `A ℒ^*` with vector `u'`. -/
@[expose]
noncomputable def primalSol (g : ℚ) (a : Option (IMat n × IMat n × Option (QVec n × Bool))) : Option (QVec n) :=
  a.bind fun a => a.2.2.bind fun u =>
    if u.2 = false ∧ (HermiteSVPOrDual n g).IsSolution (ratM a.2.1) u then some ((ratM a.1)⁻¹ *ᵥ u.1) else none

/-- The oracle and the test of Algorithm 16.2 for the bit `𝔟`. -/
@[expose] noncomputable def validPm (ask : IMat n → m (Option (QVec n × Bool))) (g : ℚ) (b : Bool) (H : IMat n) :
    m (Option (QVec n)) :=
  if b then do
    let a ← mirror D ask H
    D.step [16, 2, 3] (primalSol g a)
  else do
    let a ← ask H
    D.step [16, 2, 2] (dualSol g H a)

/-- P02 Algorithm 16.2. -/
@[expose] noncomputable def probePm (ask : IMat n → m (Option (QVec n × Bool))) (g : ℚ) (B : QMat n) (σ : ℚ) :
    m (Output n) := do
  let b ← D.draw [16, 2, 1] D.bit
  probe D (noise D σ σ) (validPm D ask g b) B σ

/-! ## Primal-dual pairs -/

open Classical in
/-- The vector `A⁻¹ u` for an answer that consists of `A` and a bounded pair `(u; w)` for `A ℒ^*`. -/
@[expose] noncomputable def pairSol (g g' : ℚ) (a : Option (IMat n × IMat n × Option (QVec n × (Fin n → QVec n)))) :
    Option (QVec n) :=
  a.bind fun a => a.2.2.bind fun u =>
    if (PrimalDualPair n g g').IsSolution (ratM a.2.1) u then some ((ratM a.1)⁻¹ *ᵥ u.1) else none

/-- The oracle `𝒜^∨` and the valid answers of Algorithm 17.3. -/
@[expose] noncomputable def validPair (ask : IMat n → m (Option (QVec n × (Fin n → QVec n)))) (g g' : ℚ) (H : IMat n) :
    m (Option (QVec n)) := do
  let a ← mirror D ask H
  D.step [17, 3, 0] (pairSol g g' a)

/-- The nonzero members of `T`, scaled by powers of two to norms in `(a/2, a]`, for `a² = q`. -/
@[expose] def scaled (T : List (QVec n)) (q : ℚ) : List (QVec n) :=
  (T.filter (· ≠ 0)).map fun v => (2 : ℚ) ^ Int.log 4 (q / normSq v) • v

/-- Step 1: the basis `B̂`, for the number `a² = q`. -/
@[expose] noncomputable def complete (B : List (QVec n)) (q : ℚ) : List (QVec n) := B ++ scaled (gsTail B) q

/-- The matrix `B̂` for `a = ‖B̃‖ / (4 b P η̂)`. -/
@[expose] noncomputable def hatB (b P η : ℚ) (B : List (QVec n)) : QMat n :=
  ofCols (complete B (gsMaxSq B / (4 * b * P * η) ^ 2))

/-- The vector that is returned in step 2, for `πV = π_V`. -/
@[expose] def headVec (b : ℚ) (πV : QMat n) (s : ℚ) (o : Option (QVec n)) : Option (QVec n) :=
  (o.filter fun w => normSq w ≤ (b * s) ^ 2).map (πV *ᵥ ·)

/-- Methods that approximate `ln ρ` and `ω(τ)` (Fact A.1 (b)). -/
class Logs where
  ln (ρ : ℚ) : HasApp (log ρ)
  omega (τ : ℚ) : HasApp (max 0 (1 - |logb 2 τ|) : ℝ)

/-- `(s⁺ / s)²` for `s⁺ = max {s, c ‖B̃‖}` and `x = ‖B̃‖²` -/
@[expose] def ratioQ (c x s : ℚ) : ℚ := max 1 (c ^ 2 * x / s ^ 2)

variable [Reals] [Logs]

/-- A rational matrix within `2^(-p)` of `π ln ρ · X - ln ρ · Y`. -/
@[expose] noncomputable def mixQ (ρ : ℚ) (X Y : QMat n) (p : ℕ) : QMat n :=
  app _ (h := Reals.wide ρ) (p + Nat.clog 2 ⌈absSum X + absSum Y⌉₊) • X -
    app _ (h := Logs.ln ρ) (p + Nat.clog 2 ⌈absSum X + absSum Y⌉₊) • Y

/-- A rational matrix `R''` with `‖R'' - R‖_F ≤ 2^(-p)` for `R = Υ π_V Ξ(U₁/σ')`, where `ρ = e^(2Υ)` and
`Z = U₁/σ' - Id`. -/
@[expose] noncomputable def scoreQ (ρ : ℚ) (πV Z : QMat n) (p : ℕ) : QMat n :=
  mixQ ρ ((100 * n : ℚ) • (πV * (Z * (Z + 1)ᵀ))) ((n / 2 : ℚ) • πV) p

open Classical in
/-- The test in step 3: `ψ = 1` and `‖Z‖ ≤ 0.4` for `Z = U₁/σ' - Id`. -/
@[expose] noncomputable def scores (ψ : Bool) (Z : QMat n) : Bool :=
  decide (ψ ∧ ((16 / 100 : ℚ) • (1 : QMat n) - Zᵀ * Z).PosSemidef)

/-- P02 Algorithm 17.3, with rational numbers as in Appendix A.3; `ρ = (s⁺/s)² = e^(2Υ)`, and `σ'` satisfies
`1 ≤ σ'/σ ≤ 1 + 2^(-p)` for `σ = s e^(t' Υ)`, `t' = t / 2^p`. The Gram-Schmidt vectors `G` of `B` give `‖B̃‖²` and
`π_V`, and step 1 goes on from them. -/
@[expose] noncomputable def pairTrialQ (ask : IMat n → m (Option (QVec n × (Fin n → QVec n)))) (g g' P η : ℚ) (p : ℕ)
    (B : List (QVec n)) (s : ℚ) : m (QMat n × Option (QVec n)) := do
  let G ← D.orth [] B
  let x ← D.step [17, 3, 0, 1] (maxNormSq G)
  let ρ ← D.step [17, 3, 0, 2] (ratioQ (P * η) x s)
  let aSq ← D.step [17, 3, 0, 3] (x / (4 * (2 * g) * P * η) ^ 2)
  let πV ← D.step [17, 3, 0, 4] (projSum G)
  let G' ← D.orth G ((List.finRange n).map (Pi.single · 1))
  let Bhat ← D.step [17, 3, 1, 2] (ofCols (B ++ scaled (G'.drop B.length) aSq))
  let tails ← D.draw [17, 3, 2, 1] D.bit
  if tails then do
    let t ← D.draw [17, 3, 3, 1] (D.bits p)
    let σ' ← D.step [17, 3, 3, 2] (widthApx ρ s (t / 2 ^ p) p)
    let centered := probe D (noise D s σ') (validPair D ask g g') Bhat s >>= fun r =>
      D.step [17, 3, 3, 3] (σ'⁻¹ • r.1 - 1) >>= fun Z => pure (r.2.isSome, Z)
    let tested := centered >>= fun x => D.step [17, 3, 3, 4] (scores x.1 x.2) >>= fun ok => pure (ok, x.2)
    let R ← tested >>= fun x => D.step [17, 3, 3, 5] (if x.1 then scoreQ ρ πV x.2 p else 0)
    D.step [17, 3, 3, 6] (πV * R, none)
  else do
    let r ← probe D (noise D s s) (validPair D ask g g') Bhat s
    D.step [17, 3, 2, 2] (0, headVec (2 * g) πV s r.2)

end QL.P02.Rand
