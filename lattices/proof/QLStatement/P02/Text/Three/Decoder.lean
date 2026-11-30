/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.One
public import QLStatement.P02.Text.Three.Rounding

/-! TRUSTED; no machine here. Paper 2, Sections 20 and 21: experiments, medians of means, the decoder, TestDecoder and
NearOrthogonal, for numbers in a field `K` and procedures `D` for the random choices. With `K = ℚ`, rounded numbers and
random bits they are the finite-precision versions of Appendix B.2. At the end: the tests of Lemmas 20.3 and 23.3. -/

public section

namespace QL.P02

open Matrix Alg

/-- A query to the test. -/
abbrev Query (k m q p : ℕ) : Type := Common.Samples (ZMod q) (ZMod (2 ^ p)) m k

/-- Runs of the test; the answer says whether it accepts. -/
@[expose, reducible] def testSig (k m q p : ℕ) : Interface := ⟨Query k m q p, fun _ => Bool⟩

/-- The procedures for the random choices, and for the runs of the test. -/
structure Draws (S : Interface) (K : Type) (k m q p : ℕ) : Type 1 where
  /-- `e^μ` for a uniform `μ ∈ [0, h]` -/
  factor : K → Alg S K
  /-- a sample from `ν_χ` -/
  noise : K → Alg S K
  bit : Alg S Bool
  rerand : Alg S (Rerand k m q)
  run : Query k m q p → Alg S Bool

variable {K : Type} [Field K] {S : Interface} {n k k' m q p : ℕ}

/-- `N` runs of `t`. -/
@[expose] def rep {α : Type} (N : ℕ) (t : Alg S α) : Alg S (List α) := mapA (List.replicate N ()) fun _ => t

/-- A rational vector over `K`. -/
@[expose] def toK {ι : Type} (x : ι → ℚ) : ι → K := fun i => x i

/-- The square of the Frobenius norm. -/
@[expose] def frobSq {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b K) : K := ∑ i, ∑ j, M i j ^ 2

section
variable {K : Type} [CommRing K]

/-- The matrix of `J w = (w, -⟨ū, w⟩)`. -/
@[expose] def matJ (u : Fin n → K) : Matrix (Fin (n + 1)) (Fin n) K :=
  of (Fin.snoc (α := fun _ => Fin n → K) (fun i => Pi.single i 1) (-u))

/-- The matrix of `K w = (w, 0)`. -/
@[expose] def matK (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) K := matJ 0

/-- The score matrix `τ ∑ (gᵢ gᵢᵀ - gᵢ' gᵢ'ᵀ)` for `τ = 2π` or an approximation. -/
@[expose] def scoreOf (τ : K) (g g' : Fin m → Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  τ • ∑ i, (vecMulVec (g i) (g i) - vecMulVec (g' i) (g' i))

end

open Classical in
/-- The first member that is near to more than half of the members, or `0`. -/
@[expose] noncomputable def median {W : Type} [Zero W] (near : W → W → Prop) (l : List W) : W :=
  (l.find? fun x => l.length < 2 * l.countP fun y => near x y).getD 0

/-- Square matrices on `K^n ⊕ K`. -/
abbrev KMat (K : Type) (n : ℕ) : Type := Matrix (Fin (n + 1)) (Fin (n + 1)) K

/-- The `(zᵢ, eᵢ)` and the `(zᵢ', eᵢ')` of an experiment. -/
abbrev Points (K : Type) (n m : ℕ) : Type := (Fin m → QVec n × K) × (Fin m → QVec n × K)

/-- The random choices of an experiment: the points, the bit and the uniform vectors. -/
abbrev Exp (K : Type) (n k m q : ℕ) : Type := Points K n m × Bool × Rerand k m q

/-- The random choices for one copy of `Z`: the factor, and for each score matrix the experiments. -/
abbrev Copy (K : Type) (n k m q : ℕ) : Type := K × List (List (Exp K n k m q))

/-- The random choices of a median of means: for each batch its copies. -/
abbrev Mom (K : Type) (n k m q : ℕ) : Type := List (List (Copy K n k m q))

/-- The random choices `ω` of the decoder: for each stage those of its median of means. -/
abbrev Omega (K : Type) (n k m q : ℕ) : Type := List (Mom K n k m q)

/-- The parameter triples of a median of means, as functions of the factor `φ = e^t`, `t ∈ [0, h]`: the width is
`φ σ₀`. -/
structure Fam (K : Type) (n : ℕ) : Type where
  (h σ₀ : K)
  χ : K → K
  offset : K → Fin n → K

/-- The triples of a stage or a segment: the factor multiplies both widths, the offset is fixed. -/
@[expose] def Fam.ray (h σ₀ χ₀ : K) (u : Fin n → K) : Fam K n := ⟨h, σ₀, (· * χ₀), fun _ => u⟩

/-- The triples `(φ σ₀, ū, χ)`. -/
@[expose] def Fam.path (h σ₀ χ : K) (u : Fin n → K) : Fam K n := ⟨h, σ₀, fun _ => χ, fun φ => (χ / (φ * σ₀)) • u⟩

/-- The point `(z/σ, e/χ)`. -/
@[expose] def expPoint (σ χ : K) (y : QVec n × K) : Fin (n + 1) → K := Fin.snoc (σ⁻¹ • toK y.1) (y.2 / χ)

/-- The score matrix of an experiment. -/
@[expose] def expScore (τ σ χ : K) (y : Points K n m) : KMat K n :=
  scoreOf τ (fun i => expPoint σ χ (y.1 i)) fun i => expPoint σ χ (y.2 i)

/-- The vector `tr(Ξ) Ξ' ê`, as a matrix with one column. -/
@[expose] def statCol (l : List (KMat K n)) : Matrix (Fin (n + 1)) Unit K :=
  of fun i _ => (l.getD 0 0).trace * l.getD 1 0 i (.last n)

/-- The matrix `tr(Ξ) Ξ'`. -/
@[expose] def statMat (l : List (KMat K n)) : KMat K n := (l.getD 0 0).trace • l.getD 1 0

/-- The matrix `h Jᵀ Ξ K`. -/
@[expose] def statPath (h : K) (u : Fin n → K) (l : List (KMat K n)) : Matrix (Fin n) (Fin n) K :=
  h • ((matJ u)ᵀ * l.getD 0 0 * matK n)

/-- The mean of the vectors `stat` of the copies of a batch. -/
@[expose] def meanOf {a b : Type} (stat : List (KMat K n) → Matrix a b K) (l : List (List (KMat K n))) : Matrix a b K :=
  (l.length : K)⁻¹ • (l.map stat).sum

variable [LinearOrder K]

/-- The first mean that is within distance `2ε` of more than half of the means. -/
@[expose]
noncomputable def medianOf {a b : Type} [Fintype a] [Fintype b] (e : K) (l : List (Matrix a b K)) : Matrix a b K :=
  median (fun x y => frobSq (x - y) ≤ (2 * e) ^ 2) l

/-- The first column `j` at which `f` is largest. -/
@[expose] def bestCol {c : ℕ} (M : Matrix (Fin n) (Fin c) K) (f : Fin c → K) : Fin n → K :=
  ((List.finRange c).argmax f).elim 0 M.col

variable [FloorRing K]

/-- The re-randomized pairs of an experiment at the offset `u`, truncated to `p` digits. -/
@[expose]
def expQuery (lab : QVec n → Fin k' → ZMod q) (p : ℕ) (u : Fin n → K) (y : Fin m → QVec n × K) (r : Rerand k m q) :
    Query k m q p :=
  let a i := extend (lab (y i).1) (r.1 i)
  (of a, fun i => (⌊2 ^ p * (u ⬝ᵥ toK (y i).1 + (y i).2 + ((a i ⬝ᵥ r.2).val : K) / q)⌋ : ℤ))

variable [Enc K] {a b : Type} [Fintype a] [Fintype b] [Enumeration a] [Enumeration b] [Enc a] [Enc b]

/-- The coefficients of `NP^*(t)` in the dual basis: the nearest plane algorithm for the reversed dual basis. -/
@[expose] noncomputable def planeDual (B : List (QVec n)) (t : Fin n → K) : Alg noInterface (Coefficients B.length) :=
  (planeText (((gramL B)⁻¹.map (↑) : Matrix _ _ K).submatrix Fin.rev Fin.rev) fun i => -(toK B[i.rev] ⬝ᵥ t)).bind
    fun v => .pure fun j => -v j.rev

/-! ## Medians of means with choices made in advance -/

section
variable (lab : QVec n → Fin k' → ZMod q) (τ : K) (p : ℕ)

/-- Rejection sampling: the score matrix of the first experiment that accepts, or `0`. -/
@[expose] def firstAccepting (σ χ : K) (u : Fin n → K) (xs : List (Exp K n k m q)) : Alg (testSig k m q p) (KMat K n) :=
  (forEachUntil xs () fun x _ => (ask (S := testSig k m q p) (expQuery lab p u x.1.1 x.2.2)).bind fun b =>
    .pure (if b || x.2.1 then .inr (expScore τ σ χ x.1) else .inl ())).bind fun r => .step [20, 8, 1] (r.elim 0 id)

variable (F : Fam K n) (stat : List (KMat K n) → Matrix a b K)

/-- The score matrices of a batch. -/
@[expose] def batchScores (ω : List (Copy K n k m q)) : Alg (testSig k m q p) (List (List (KMat K n))) :=
  mapA ω fun x => mapA x.2 (firstAccepting lab τ p (x.1 * F.σ₀) (F.χ x.1) (F.offset x.1))

/-- The mean of a batch. -/
@[expose] def batchMean (ω : List (Copy K n k m q)) : Alg (testSig k m q p) (Matrix a b K) :=
  (batchScores lab τ p F ω).bind fun l => .step [21, 4, 1] (meanOf stat l)

/-- P02 Definition 21.4, with the choices `ω`. -/
@[expose] noncomputable def estimate (e : K) (ω : Mom K n k m q) : Alg (testSig k m q p) (Matrix a b K) :=
  (mapA ω (batchMean lab τ p F stat)).bind fun l => .step [21, 4, 2] (medianOf e l)

end

variable (A : Arith K) (D : Draws S K k m q p) (samp : K → Alg S (QVec n))

/-- The points of an experiment: the vectors come from the sampler. -/
@[expose] def drawPoints (σ χ : K) : Alg S (Points K n m) :=
  let point := (samp σ).bind fun z => (D.noise χ).bind fun e => .pure (z, e)
  (tab fun _ => point).bind fun g => (tab fun _ => point).bind fun g' => .pure (g, g')

/-- The random choices of an experiment. -/
@[expose] def drawExp (σ χ : K) : Alg S (Exp K n k m q) :=
  (drawPoints D samp σ χ).bind fun y => D.bit.bind fun b => D.rerand.bind fun r => .pure (y, b, r)

/-- The random choices for a batch of `N` copies with `c` score matrices each and `t` experiments for a matrix. -/
@[expose] def drawBatch (N c t : ℕ) (h σ₀ : K) (χ : K → K) : Alg S (List (Copy K n k m q)) :=
  (rep N (D.factor h)).bind fun factors => mapA factors fun φ =>
    (rep c (rep t (drawExp D samp (φ * σ₀) (χ φ)))).bind fun x => .pure (φ, x)

/-- The random choices of a median of means for `v`, `ε` and `p₀`. -/
@[expose] def drawMom (v e p₀ : K) (c : ℕ) (h σ₀ : K) (χ : K → K) : Alg S (Mom K n k m q) :=
  rep (A.batches p₀) (drawBatch D samp (A.size v e) c (A.tries (A.size v e * c)) h σ₀ χ)

/-! ## Experiments that are run one after the other -/

section
variable (lab : QVec n → Fin k' → ZMod q) (τ : K)

/-- P02 Definition 20.8: an experiment is run; the score matrix is returned if it accepts. -/
@[expose] def experiment (σ χ : K) (u : Fin n → K) : Alg S (Option (KMat K n)) :=
  (drawPoints D samp σ χ).bind fun y => D.rerand.bind fun r => (D.run (expQuery lab p u y.1 r)).bind fun accepts =>
    D.bit.bind fun b => .pure (if accepts || b then some (expScore τ σ χ y) else none)

/-- «Conditioning on acceptance»: up to `t` experiments are run. -/
@[expose] def acceptedScore (t : ℕ) (σ χ : K) (u : Fin n → K) : Alg S (KMat K n) :=
  (tries t (experiment D samp lab τ σ χ u)).bind fun o => .step [20, 8, 1] (o.getD 0)

/-- The score matrices of a batch; the parameter triple is drawn once for each copy. -/
@[expose] def runBatch (N c t : ℕ) (F : Fam K n) : Alg S (List (List (KMat K n))) :=
  (rep N (D.factor F.h)).bind fun factors => mapA factors fun φ =>
    rep c (acceptedScore D samp lab τ t (φ * F.σ₀) (F.χ φ) (F.offset φ))

end

/-! ## Algorithms 21.7, 21.9 and 21.11 -/

/-- The numbers and the lattice on which the algorithms of this section depend. -/
structure Setup (K : Type) (n k' q : ℕ) : Type where
  A : Arith K
  (α δ : K)
  B : List (QVec n)
  /-- the homomorphism `𝖺`, on rational vectors -/
  lab : QVec n → Fin k' → ZMod q

namespace Setup

variable (P : Setup K n k' q)

/-- `χ₀` -/
abbrev χ₀ : K := P.A.χ₀
/-- `h` -/
abbrev h : K := P.A.h
/-- `θ₀` -/
noncomputable abbrev θ₀ : K := theta0 P.δ P.h
/-- `2π` -/
abbrev τ : K := P.A.τ
/-- `s(ϱ)` -/
abbrev s (ϱ : K) : K := P.A.s ϱ

/-- `dᵢ` -/
@[expose] def d (ϱ : K) (i : ℕ) : K := 4⁻¹ ^ i * (P.χ₀ / ϱ)

/-- `I = max {0, ⌈log₄ (2.1 ‖B̃‖ d₀)⌉}` -/
@[expose] def stages (ϱ : K) : ℕ := Nat.clog 16 ⌈2.1 ^ 2 * (gsMaxSq P.B : K) * P.d ϱ 0 ^ 2⌉₊

/-- The random choices `ω` of Algorithm 21.7. -/
@[expose] noncomputable def drawOmega (ϱ p₀ : K) : Alg S (Omega K n k m q) :=
  mapA (List.range (P.stages ϱ)) fun i => drawMom P.A D samp (K0 m n ^ 2) (P.θ₀ / 240) p₀ 2 P.h (4 ^ i * ϱ) (· * P.χ₀)

/-- Stage `i` (2): the next point `ξ`. -/
@[expose] noncomputable def stage (p : ℕ) (ϱ : K) (x₁ : Fin n → K) (i : ℕ) (ω : Mom K n k m q) (ξ : Fin n → K) :
    Alg (testSig k m q p) (Fin n → K) :=
  (estimate P.lab P.τ p (.ray P.h (4 ^ i * ϱ) P.χ₀ (x₁ - ξ)) statCol (P.θ₀ / 240) ω).bind fun y =>
    .step [21, 7, 2] (if 0 < y (.last n) () then ξ + fun j => P.d ϱ i * y j.castSucc () / y (.last n) () else ξ)

/-- P02 Algorithm 21.7: the output, and the points `ξ₀, …, ξ_I`. -/
@[expose] noncomputable def decode (p l : ℕ) (ϱ : K) (ω : Omega K n k m q) (c : Coset P.B.length l) :
    Alg (testSig k m q p) (Coefficients P.B.length × List (Fin n → K)) :=
  (Alg.step [21, 7, 0] (toK (gptQ P.B l fun j => (c j).val))).bind fun x₁ : Fin n → K =>
  (forEach ω.zipIdx [0] fun x ξ => (P.stage p ϱ x₁ x.2 x.1 (ξ.getLastD 0)).bind fun ξ' => .pure (ξ ++ [ξ'])).bind
    fun ξ => (compute (planeDual P.B (x₁ - ξ.getLastD 0))).bind fun w =>
      .step [21, 7, 3] (fun j => (c j).val - 2 ^ l * w j, ξ)

/-- The indices `i` with `‖e - ξ_(i+1)‖ > d_(i+1)`. -/
@[expose] def Far (ϱ : K) (e : Fin n → K) (ξ : List (Fin n → K)) (i : ℕ) : Prop :=
  P.d ϱ (i + 1) ^ 2 < (e - ξ.getD (i + 1) 0) ⬝ᵥ (e - ξ.getD (i + 1) 0)

open Classical in
/-- The segment `(4^i ϱ, (e - ξᵢ) / dᵢ)` for the least such `i < I`. -/
@[expose] noncomputable def segment (ϱ : K) (e : Fin n → K) (ξ : List (Fin n → K)) : K × (Fin n → K) :=
  let i := ((List.range (P.stages ϱ)).find? fun i => P.Far ϱ e ξ i).getD 0
  (4 ^ i * ϱ, (P.d ϱ i)⁻¹ • (e - ξ.getD i 0))

/-- One repetition of step 2 of TestDecoder, for the error vector `x` with the coefficients `e`. -/
@[expose] noncomputable def trial (l : ℕ) (ϱ : K) (ω : Omega K n k m q) (e : Coefficients P.B.length) :
    Alg S (Unit ⊕ K × (Fin n → K)) :=
  (Alg.step [21, 9, 2, 0] (gptQ P.B l e)).bind fun x =>
  whether [21, 9, 2, 1] ((normSq x : K) ≤ P.d ϱ 0 ^ 2)
    (((P.decode p l ϱ ω (Ket.residueOf (2 ^ l) e)).subst D.run).bind fun r =>
      .step [21, 9, 2, 2] (if r.1 = e then .inl () else .inr (P.segment ϱ (toK x) r.2)))
    (.pure (.inl ()))

/-- P02 Algorithm 21.9, TestDecoder; `err` draws the error vectors. -/
@[expose] noncomputable def round (err : Alg S (Coefficients P.B.length)) (l : ℕ) (ϱ ε₀ : K) (N₁ : ℕ) :
    Alg S (Omega K n k m q ⊕ K × (Fin n → K)) :=
  (P.drawOmega D samp ϱ (ε₀ / (5 * (P.stages ϱ + 1) * N₁))).bind fun ω =>
  (forEachUntil (List.replicate N₁ ()) () fun _ _ => err.bind (P.trial D l ϱ ω)).bind fun r =>
    .step [21, 9, 3] (r.map (fun _ => ω) id)

/-- A median of means whose experiments are run one after the other. -/
@[expose] noncomputable def estimateNow (F : Fam K n) (c : ℕ) (stat : List (KMat K n) → Matrix a b K) (v e p₀ : K) :
    Alg S (Matrix a b K) :=
  (rep (P.A.batches p₀) ((runBatch D samp P.lab P.τ (P.A.size v e) c (P.A.tries (P.A.size v e * c)) F).bind fun l =>
    .step [21, 4, 1] (meanOf stat l))).bind fun means => .step [21, 4, 2] (medianOf e means)

/-- The matrix `G_μ'` of step 2 of NearOrthogonal, for the factor `φ = e^μ`. -/
@[expose] noncomputable def pathEstimate (σ₀ : K) (u : Fin n → K) (σ' ε₀ φ : K) : Alg S (Matrix (Fin n) (Fin n) K) :=
  if σ' / (φ * σ₀) ≤ 1 then .pure 0 else
    let H := P.A.path (σ' / (φ * σ₀))
    P.estimateNow D samp (.path H (φ * σ₀) (φ * P.χ₀) u) 1 (statPath H u) (2 * H ^ 2 * K0 m n)
      (varpi P.δ / (300 * n ^ 2)) (ε₀ / 3)

/-- P02 Algorithm 21.11, NearOrthogonal, with step 1 written out; `σ'` is `σ⁺`. -/
@[expose] noncomputable def direction (σ₀ : K) (u : Fin n → K) (σ' ε₀ : K) : Alg S (Fin n → K) :=
  (P.estimateNow D samp (.ray P.h σ₀ P.χ₀ ((P.χ₀ / σ₀) • u)) 2 statMat (K0 m n ^ 2) (P.θ₀ / (24000 * n ^ 2))
    (ε₀ / 3)).bind fun Q =>
  (Alg.step [21, 11, 1, 0] ((matJ u)ᵀ * Q)).bind fun M =>
  whether [21, 11, 1, 1] (P.θ₀ / 2 ≤ Q.trace ∧ Q.trace ^ 2 ≤ 2500 * n * frobSq M)
    (.step [21, 11, 1, 2] (bestCol M fun j => M.col j ⬝ᵥ M.col j)) <|
    (P.pathEstimate D samp σ₀ u σ' ε₀ (P.A.start (u ⬝ᵥ u))).bind fun G₁ =>
    (P.pathEstimate D samp σ₀ u σ' ε₀ P.A.top).bind fun G₂ =>
    let G := if |G₂.trace| ≤ |G₁.trace| then G₁ else G₂
    .step [21, 11, 2] (bestCol G fun j => |G j j|)

end Setup

/-! ## Tests that run the given circuit once -/

section
open Common Enc Real
variable {I γ : Type} {p' N : ℕ}

/-- The constant of Lemma 20.3. -/
@[expose] def solverC : ℕ := 20000

/-- A number of binary digits that is at least `p` and at least `lg (c m / α)`. -/
@[expose] def digitsOf (c m : ℕ) (α : ℚ) (p : ℕ) : ℕ := max p (Nat.clog 2 ⌈c * m / α⌉₊)

/-- The circuit, which has `a` input bits, is run on `x`, and `rd` reads its output; nothing if `x` is too long. -/
@[expose] def runCircuit [Enc I] (a : ℕ) (rd : List Bool → Option γ) (x : I) : Alg runsSig (Option γ) :=
  (ask (S := runsSig) (.ofFn fun i : Fin a => (bitsOf x).getD i false)).bind fun l =>
    .pure (if (bitsOf x).length ≤ a then rd l else none)

/-- The circuit as a test. -/
@[expose] def runTest [Enc I] (a : ℕ) (x : I) : Alg runsSig Bool :=
  (runCircuit a List.head? x).bind fun b => .pure (b == some true)

/-- Lemma 20.3: the solver is run on the first `m` samples; `test` compares its output with the last `N` samples. -/
@[expose]
noncomputable def runSolver (a p : ℕ) (test : Query k N q p' → (Fin k → ZMod q) → Bool) (y : Query k (m + N) q p') :
    Alg runsSig Bool :=
  (runCircuit a reading
    ((.of fun i => y.1 (.castAdd N i), fun i => dropTo p (y.2 (.castAdd N i))) : Query k m q p)).bind
    fun b => .pure (b.any (test (.of fun i => y.1 (.natAdd m i), fun i => y.2 (.natAdd m i))))

/-- P02 Appendix B.2, (v): the cosines and `κ/2` are replaced by rational approximations with error at most `10⁻⁴`; the
samples have `p'` digits. -/
@[expose] def ChangeCos (α : ℝ) (test : Samples (ZMod q) (ZMod (2 ^ p')) N k → (Fin k → ZMod q) → Bool) : Prop :=
  ∀ y s, let l := ⌈1 / (2 * α)⌉₊
    ∃ (c : Fin N → ℚ) (κ : ℚ), |κ - exp (-π * l ^ 2 * α ^ 2) / 2| ≤ 1 / 10 ^ 4 ∧ (∀ i, |c i - cos (2 * π * l *
      ((y.2 i).val / 2 ^ p' - (y.1 i ⬝ᵥ s).val / q))| ≤ 1 / 10 ^ 4) ∧ (test y s ↔ κ ≤ 1 / N * ∑ i, c i)

/-- Generators of the lattice `Λ'` of Lemma 23.3. -/
@[expose] def gapGens (γ : ℚ) (y : Samples (ZMod q) (ZMod (2 ^ p)) m n) : List (QVec (m + 1)) :=
  List.ofFn (fun i : Fin m => Fin.snoc (Pi.single i 1) 0) ++
    List.ofFn (fun j : Fin n => Fin.snoc (fun i => ((y.1 i j).val / q : ℚ)) 0) ++
    [Fin.snoc (fun i => ((y.2 i).val / 2 ^ p : ℚ)) (0.7 / γ)]

/-- A basis of `Λ'`. -/
@[expose] noncomputable def gapBasis (γ : ℚ) (y : Samples (ZMod q) (ZMod (2 ^ p)) m n) : RatMatrix (m + 1) (m + 1) :=
  of fun i j => (interBasis (gapGens γ y) (gapGens γ y)).getD j 0 i

end

end QL.P02
