/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.GINX16
public import QLStatement.P02.Text.Three.Decoder
public import QLStatement.P03.Text.Two.Transfer

/-! TRUSTED. Paper 3, Section 16, Appendix B.2 and Remark 18.7: the classical parts of the algorithms. The marks that
begin with 23, 2 belong to Appendix B.2. -/

public section

namespace QL.P03

open P02 Draw Matrix Real

variable {n : ℕ} {S : Interface}

/-! ## Grids and embedding lattices -/

/-- The constant `N₀`. -/
@[expose] def nZero : ℕ := 1000

/-- The least value of `n̄` in Theorem 16.3. In the proof of Theorem B, SIVP is solved exactly in the ranks below it. -/
@[expose] def nLv : ℕ := 1000

/-- `lg R` for the least power of two `R ≥ 2` that satisfies (Discretization) for `r = √2/s`. -/
@[expose] noncomputable def lgGrid (b : List (QVec n)) (nb : ℕ) (s2 : ℚ) : ℕ :=
  max 1 (Nat.clog 4 ⌈16 * nb * (2 / s2) * maxNormSq (dualL b)⌉₊)

/-- The basis of `Λ(x)` that consists of the vectors `(b_j/σ, -⟨x, b_j⟩/χ)` and `(0, 1/χ)`. -/
@[expose] def lamBasis (B : QMat n) (σ χ : ℚ) (x : QVec n) : QMat (n + 1) := of fun i j =>
  if h : i.1 < n then (if h' : j.1 < n then B ⟨i, h⟩ ⟨j, h'⟩ / σ else 0)
  else if h' : j.1 < n then -(x ⬝ᵥ B.col ⟨j, h'⟩) / χ else χ⁻¹

/-- The vector `w` and the integer `l` with `v = (σ (w + l x), χ l)`. -/
@[expose] def embParts (σ χ : ℚ) (x : QVec n) (v : QVec (n + 1)) : QVec n × ℤ :=
  let l := (v (.last n) / χ).num
  (σ⁻¹ • Fin.init v - (l : ℚ) • x, l)

/-- `v ∈ Emb(x)` -/
@[expose] def InEmb (b : List (QVec n)) (σ χ : ℚ) (x : QVec n) (v : QVec (n + 1)) : Prop :=
  (v (.last n) / χ).den = 1 ∧ (embParts σ χ x v).1 ∈ listSpan ℤ (dualL b)

/-- The test `l ≠ 0` and `w/l ∈ X^*` of the decoding algorithms. -/
@[expose] def Stops (b : List (QVec n)) (y : QVec n × ℤ) : Prop := y.2 ≠ 0 ∧ (y.2 : ℚ)⁻¹ • y.1 ∈ listSpan ℤ (dualL b)

/-- The vector `w' = w + l (x - u)`. -/
@[expose] def far (x u : QVec n) (y : QVec n × ℤ) : QVec n := y.1 + (y.2 : ℚ) • (x - u)

/-- The procedure of Corollary 2.7: `N` runs of `qs`, which is QSample for a decoder; `⊥` if fewer than `j` vectors are
kept. -/
@[expose] noncomputable def collect (b : List (QVec n)) (nb : ℕ) (s2 : ℚ) (j N : ℕ)
    (qs : Alg S (Coefficients b.length)) :
    Alg S (Option (List (QVec n))) :=
  (keepShort (qs.bind fun y => .pure (xptQ b y)) (2 * nb / s2) j N).bind fun U =>
    .pure (if U.length < j then none else some U)

/-! ## Proposition 16.1 -/

/-- Runs of the solver for `SVP` in rank `n + 1`. -/
abbrev SvpRun (n : ℕ) : Interface := Common.askSig (QMat (n + 1)) fun _ => QVec (n + 1)

/-- Coins and the solver for `SVP` in rank `n + 1`. -/
abbrev SvpAsk (n : ℕ) : Interface := Common.Ask (QMat (n + 1)) fun _ => QVec (n + 1)

namespace Svp

/-- A number in `[1, 1.01] · √n`. -/
@[expose] def root (n : ℕ) : ℚ := ((10 ^ 4 * n).sqrt + 1 : ℕ) / 100

/-- `s`, for `T = 2^t` -/
@[expose] def s (n : ℕ) (γ T : ℚ) : ℚ := 1 / (2.1 * γ * root n * T)

/-- `χ` -/
@[expose] def χ (n : ℕ) (γ T : ℚ) : ℚ := s n γ T * root n

variable (γ T : ℚ) (B : QMat n)

/-- `lg R` -/
noncomputable abbrev lgR : ℕ := lgGrid (cols B) n (s n γ T ^ 2)

/-- The representative of a coset. -/
noncomputable abbrev rep : Coset (cols B).length (lgR γ T B) → QVec n := cosetRep (cols B) _

/-- A basis of `Emb(x)`: the dual basis of the basis of `Λ(x)`. -/
@[expose] noncomputable def basis (x : QVec n) : QMat (n + 1) := (lamBasis B 1 (χ n γ T) x)⁻¹ᵀ

attribute [local instance low] Classical.propDecidable in
/-- The vector `v(x)`. -/
@[expose] noncomputable def short (x : QVec n) : Alg (SvpRun n) (QVec (n + 1)) := do
  let M ← .step [16, 1, 2] (basis γ T B x)
  let o ← Alg.best 7 (fun v => v ≠ 0 ∧ v ∈ listSpan ℤ (cols M)) P02.normSq (.ask (S := SvpRun n) M)
  .step [16, 1, 3] (o.getD (Fin.snoc x (χ n γ T)))

attribute [local instance low] Classical.propDecidable in
/-- The output of the decoding algorithm. -/
@[expose] noncomputable def decoded (x : QVec n) (v : QVec (n + 1)) : QVec n :=
  let y := embParts 1 (χ n γ T) x v
  if Stops (cols B) y then x + (y.2 : ℚ)⁻¹ • y.1 else x

/-- The decoding algorithm. -/
@[expose] noncomputable def decode (c : Coset (cols B).length (lgR γ T B)) :
    Alg (SvpRun n) (Coefficients (cols B).length) := do
  let x ← .step [16, 1, 5] (rep γ T B c)
  let v ← short γ T B x
  .step [16, 1, 4] (gridCoef _ (lgR γ T B) (decoded γ T B x v))

/-- The output of the test. -/
@[expose] def tested (x e : QVec n) (v : QVec (n + 1)) : Option (QVec n) :=
  let w := far x e (embParts 1 (χ n γ T) x v)
  if w ≠ 0 ∧ P02.normSq w ≤ T⁻¹ ^ 2 then some w else none

/-- The numbers `s_i²` and `μ_ji` of the sampler for `D_(𝔾,s)`, as in `drawG`. -/
noncomputable abbrev numbers : Klein.Ortho (cols B).length := Klein.ortho (fineGram (cols B) (lgR γ T B)) (s n γ T ^ 2)

/-- The test; the sampler reads the numbers `g`. -/
@[expose] noncomputable def test [Draw.Reals] (g : Klein.Ortho (cols B).length) :
    Alg (SvpAsk n) (Option (QVec n)) := do
  let e ← (kleinFrom 0 16 g).coined
  let x ← .step [16, 1, 8] (rep γ T B (Ket.residueOf _ e))
  let v ← (short γ T B x).inr
  .step [16, 1, 6] (tested γ T x (gptQ _ (lgR γ T B) e) v)

/-- `N₀` runs of the test, which read one record of these numbers. -/
@[expose] noncomputable def allTests [Draw.Reals] : Alg (SvpAsk n) (Option (QVec n)) := do
  let g ← .step [16, 1, 9] (numbers γ T B)
  .best nZero (fun _ => true) (fun _ => 0) (test γ T B g)

/-- The dual basis, which gives `𝔾`, and the numbers `s`, `χ` and `lg R`. -/
@[expose]
noncomputable def params : List (QVec n) × ℚ × ℚ × ℕ := (dualL (cols B), s n γ T, χ n γ T, lgR γ T B)

/-- The algorithm, after the computation of these values: `N₀` runs of the test; then the decoder is written down as
`v`, and the procedure of Corollary 2.7 is carried out. -/
@[expose] noncomputable def search [Draw.Reals] (j : ℕ) (v : BinaryTree) :
    Alg (SvpAsk n ⊞ onceSig (cols B).length) (Option ((Fin j → QVec n) ⊕ QVec n)) := do
  let r ← (allTests γ T B).inl
  if r.isSome then pure (r.map .inr) else
    let o ← (Alg.step [16, 1, 7] v).bind fun _ =>
      collect (cols B) n (s n γ T ^ 2) j (54 * (j + 2)) (.ask (S := SvpAsk n ⊞ onceSig _) (.inr ()))
    pure (o.map fun U => .inl fun i => U.getD i 0)

omit γ in
/-- A bound for the size of a solution. -/
@[expose] def bound (γ : ℚ) : QMat (n + 1) → ℕ := Common.solBd (leafCount γ)

end Svp

/-! ## Lemma 16.2 and Appendix B.2: the inputs of `𝒯` in the two distinguishers -/

section
variable {k k' m q : ℕ}

/-- Pairs whose second entry is held as a rational number. -/
abbrev PairQ (k q : ℕ) : Type := (Fin k → ZMod q) × ℚ

/-- The first `p₀` binary digits of `b mod 1`. -/
@[expose] def truncQ (p₀ : ℕ) (b : ℚ) : ZMod (2 ^ p₀) := (⌊2 ^ p₀ * b⌋ : ℤ)

/-- A uniform element of `ℤ_q^k`. -/
@[expose] def unifVec (k q p : ℕ) : Alg coinSig (Fin k → ZMod q) := .tab fun _ => unifMod q p

/-- A uniform element of `ℤ_q^k × ℝ/ℤ`. -/
@[expose] def unifPairQ (k q p : ℕ) : Alg coinSig (PairQ k q) := do
  let a ← unifVec k q p
  let b ← Draw.bits p
  .step [23, 2, 1] (a, (b : ℚ) / 2 ^ p)

variable [Draw.Reals] [∀ x : ℚ, HasApp (cdf x)]

/-- The pair `(a, s + e)` with `e ∼ ν_ς`. -/
@[expose] noncomputable def noisyQ (p : ℕ) (ς : ℚ) (a : Fin k → ZMod q) (s : ℚ) : Alg coinSig (PairQ k q) := do
  let e ← cont p
  .step [23, 2, 2] (a, s + ς * e)

/-- An LWE sample with secret `0` and noise rate `ς`. -/
@[expose] noncomputable def sampleQ (k q p : ℕ) (ς : ℚ) : Alg coinSig (PairQ k q) := do
  let a ← unifVec k q p
  noisyQ p ς a 0

/-- The uniform vectors of a re-randomization. -/
@[expose] def rerandCoins (k k' m q p : ℕ) : Alg coinSig (Rerand k m q) := do
  let a'' ← .tab fun _ => unifVec (k - k') q p
  let z ← unifVec k q p
  .step [23, 2, 3] (.of k' a'' z)

/-- The re-randomization by the vectors `r`, truncated to `p₀` digits. -/
@[expose] def rerandQ (p₀ : ℕ) (r : Rerand k m q) (y : Fin m → PairQ k' q) : Query k m q p₀ :=
  (.of fun i => P02.extend (y i).1 (r.1 i), fun i => truncQ p₀ ((y i).2 + (P02.extend (y i).1 (r.1 i) ⬝ᵥ r.2).val / q))

/-- A uniform place `i`; pairs by `t₁` before it, by `t₂` at it, by `t₃` after it; the re-randomization. -/
@[expose] def hybQ (k m p₀ p : ℕ) (t₁ t₂ t₃ : Alg coinSig (PairQ k' q)) : Alg coinSig (Query k m q p₀) := do
  let i ← (Draw.unif m p).bind (.step [23, 2, 4])
  let y ← Alg.tab fun j : Fin m => if j.1 < i then t₁ else if j.1 = i then t₂ else t₃
  let r ← rerandCoins k k' m q p
  .step [23, 2, 5] (rerandQ p₀ r y)

/-- The point `P̂` for the grid point `y`. -/
@[expose] def cellPt (B : QMat n) (p : ℕ) (y : Coset n p) : Alg coinSig (QVec n) := do
  let u ← Alg.tab fun _ : Fin n => Draw.bits p
  .step [23, 2, 6] (B *ᵥ fun i => ((y i).val + (u i : ℚ) / 2 ^ p - 1 / 2) / 2 ^ p)

/-- The matrix of `Σ'`. -/
@[expose] def sigmaQ (ub : QVec n) : QMat (n + 1) :=
  1 - diagonal (fun i => if i.1 < n then 1 / 2 else 0) - (1 / 4 : ℚ) • (matJ ub * (matJ ub)ᵀ)

section
variable (Y : List (QVec n)) (lab : QVec n → Fin k' → ZMod q) (σ χ : ℚ) (p : ℕ)

/-- The inverse of the Gram matrix of `B_Y`, and the numbers `s_i²` and `μ_ji` of the sampler for the width `σ`. -/
abbrev DrawData : Type := QMat Y.length × Klein.Ortho Y.length

/-- These data are computed and handed to `rest`. -/
@[expose] noncomputable def withDrawData {α : Type} (rest : DrawData Y → Alg coinSig α) : Alg coinSig α := do
  let G ← .step [23, 2, 13] (gramL Y)
  rest (← .step [23, 2, 14] (G⁻¹, Klein.ortho G (σ ^ 2)))

variable (d : DrawData Y)

/-- The pair associated with `x`, `z ∼ D_(Y,σ)` and `e ∼ ν_χ`. -/
@[expose] noncomputable def pairQ (x : QVec n) : Alg coinSig (PairQ k' q) := do
  let z ← kleinOn Y 0 p d.2 0
  noisyQ p χ (lab z) (x ⬝ᵥ z)

/-- `Pair_x(G)`; the point `z = σ z̄` is drawn at the width `σ/√2`. -/
@[expose] noncomputable def pairAtQ (x : QVec n) (G : QVec (n + 1)) : Alg coinSig (PairQ k' q) := do
  let t ← .step [23, 2, 15] (d.1 *ᵥ (rowsOf Y *ᵥ -(σ • Fin.init G)))
  let y ← kleinOn Y t p (fun i => d.2.1 i / 2, d.2.2) (-(σ • Fin.init G))
  let z ← .step [23, 2, 12] (y + σ • Fin.init G)
  .step [23, 2, 7] (lab z, x ⬝ᵥ z + χ * G (.last n))

/-- `Pair_x(G)` for the challenge `P` in Lemma 16.2 (a). -/
@[expose] noncomputable def chEmbQ (x : QVec n) (P : QVec (n + 1)) : Alg coinSig (PairQ k' q) := do
  let r ← cont p
  let G ← .step [23, 2, 8] (P + Pi.single (.last n) (sqrtBelow p (1 / 2) * r))
  pairAtQ Y lab σ χ p d x G

/-- `Pair_u(G)` for the challenge `c` in Lemma 16.2 (b). -/
@[expose] noncomputable def chTorusQ (ub u c : QVec n) : Alg coinSig (PairQ k' q) := do
  let M ← cholText (sigmaQ ub) p
  let x ← Alg.tab fun _ : Fin (n + 1) => cont (p + Nat.clog 2 (n + 1))
  let G ← .step [23, 2, 9] (σ⁻¹ • matJ ub *ᵥ c + Mᵀ *ᵥ x)
  pairAtQ Y lab σ χ p d u G

variable (k m p₀ : ℕ) (B : QMat n)

/-- The input on which `𝒟_(x,χ)` runs `𝒯`. -/
@[expose] noncomputable def inEmb (x : QVec n) (y : Coset (n + 1) p) : Alg coinSig (Query k m q p₀) :=
  withDrawData Y σ fun d => hybQ k m p₀ p (pairQ Y lab χ p d x)
    ((cellPt (lamBasis B σ χ x) p y).bind (chEmbQ Y lab σ χ p d x)) (unifPairQ k' q p)

/-- The input on which `𝒟'_(ū,χ)` runs `𝒯`. -/
@[expose] noncomputable def inTorus (ub : QVec n) (y : Coset n p) : Alg coinSig (Query k m q p₀) := do
  let u ← .step [23, 2, 10] ((χ / σ) • ub)
  let ς ← .step [23, 2, 11] (sqrtBelow p (χ ^ 2 * (1 + P02.normSq ub)))
  withDrawData Y σ fun d => hybQ k m p₀ p (pairQ Y lab χ p d u)
    ((cellPt B p y).bind (chTorusQ Y lab σ χ p d ub u)) (sampleQ k' q p ς)

end

end

/-- The number `p`, a polynomial in `p₀`, `lg k`, `lg m` and the sizes of `B`, `σ`, `α` and `ε₁`. -/
@[expose] def gridPrec (B : QMat n) (σ α ε₁ : ℚ) (k m p₀ : ℕ) : ℕ :=
  8 * (p₀ + k.size + m.size + leafCount (B, σ, α, ε₁) + 10)

/-! ## Theorem 16.3 -/

/-- The numbers `m`, `α`, `δ`, `n̄`. -/
structure Lv : Type where
  (m nb : ℕ)
  (α δ : ℚ)

/-- The subroutine `Find(x, χ)`. -/
@[expose, reducible] def embSig (n : ℕ) : Interface := ⟨QVec n × ℚ, fun _ => Option (QVec (n + 1))⟩

/-- The runs of the algorithm of Theorem A for `B` and `𝒟'_(ū,χ)` in case (ii). -/
@[expose, reducible] def torSig (n : ℕ) : Interface := ⟨QVec n × ℚ, fun _ => Option (QVec n)⟩

/-- The procedure of Corollary 2.7 for the decoder that is constructed from the decoding algorithm. -/
@[expose, reducible] def shortSig (n : ℕ) : Interface := ⟨Unit, fun _ => Option (List (QVec n))⟩

/-- Coins and the three kinds of calls. -/
abbrev lvSig (n : ℕ) : Interface := coinSig ⊞ (embSig n ⊞ (torSig n ⊞ shortSig n))

namespace Lv

variable (P : Lv)

/-- `ε₁` -/
@[expose] def eps : ℚ := P.δ / (100 * P.m)

/-- The advantage `δ/(4m)`. -/
@[expose] def gain : ℚ := P.δ / (4 * P.m)

/-- Procedures that approximate the real numbers among the parameters. -/
class Apx where
  root (P : Lv) : HasApp √(log ((P.nb * P.m / P.δ : ℚ) : ℝ))
  root' (P : Lv) : HasApp √(P.nb * log ((P.nb * P.m / P.δ : ℚ) : ℝ))
  width (P : Lv) : HasApp (2 * √(log ((P.nb * P.m / P.δ : ℚ) : ℝ)))
  ratio (P : Lv) (j : ℕ) : HasApp (exp ((j * P.δ / 16 : ℚ) * √((1 / P.m : ℚ) : ℝ)) * √((1 / 2 : ℚ) : ℝ))
  bound (P : Lv) :
    HasApp ((10 ^ 16 : ℕ) * √((2 * (P.nb + 1) : ℕ) : ℝ) * log ((8 * (P.nb + 1) * P.m / P.δ : ℚ) : ℝ))

/-- The last index `j` that is used. -/
@[expose] noncomputable def steps : ℕ := ⌈6 * √P.m / P.δ⌉₊

variable [A : Apx]

/-- A rational number in `[g, 2 g]`, for the constant `C` in the factor `g`. -/
@[expose] noncomputable def factor (C : ℕ) : ℚ := C * P.nb * (app _ (h := A.root P) 2 + 1 / 4) / P.α

/-- A rational number in `[g', 2 g']`. -/
@[expose] noncomputable def factor' (C : ℕ) : ℚ := C * (app _ (h := A.root' P) 2 + 1 / 4)

/-- `σ ∈ [1, 2] · 2 √ℓ_δ · 2^t` -/
@[expose] noncomputable def σ (T : ℚ) : ℚ := (app _ (h := A.width P) 0 + 1) * T

/-- `s²` -/
@[expose] noncomputable def s2 (T : ℚ) : ℚ := 9 * (P.α ^ 2 / (2 * P.σ T ^ 2)) / (4 * P.nb)

/-- The number `2^(-1/2) exp (j δ₁)`, rounded up; `p` is the precision of Appendix B.2. -/
@[expose] noncomputable def ratio (p j : ℕ) : ℚ := app _ (h := A.ratio P j) (p + 2) + 2⁻¹ ^ (p + 2)

/-- The set `ℬ`; the numbers are rounded up, but not above `α`. -/
@[expose] noncomputable def chis (p : ℕ) : List ℚ :=
  ((List.range (P.steps + 1)).map fun j => min P.α (P.α * P.ratio p j)).dedup

/-- `ϱ₀` -/
@[expose] noncomputable def ϱ : ℚ := app _ (h := A.bound P) 0 + 1

variable (B : QMat n) (T : ℚ) (p : ℕ)

/-- `lg R` -/
noncomputable abbrev lgR : ℕ := lgGrid (cols B) P.nb (P.s2 T)

/-- The representative of a coset. -/
noncomputable abbrev rep : Coset (cols B).length (P.lgR B T) → QVec n := cosetRep (cols B) _

/-- `v` is a nonzero vector of `Emb(x)` of norm at most `ϱ₀`. -/
@[expose] def IsFound (x : QVec n) (χ : ℚ) (v : QVec (n + 1)) : Prop :=
  v ≠ 0 ∧ P02.normSq v ≤ P.ϱ ^ 2 ∧ InEmb (cols B) (P.σ T) χ x v

/-- `d` is a nonzero vector of `X^*` of norm at most `√2 ϱ₀/σ`. -/
@[expose] def IsShort (d : QVec n) : Prop :=
  d ≠ 0 ∧ d ∈ listSpan ℤ (dualL (cols B)) ∧ P02.normSq d ≤ 2 * P.ϱ ^ 2 / P.σ T ^ 2

open Classical in
/-- The runs in `Find(x, χ)`; `t` is one run of the algorithm of Theorem A. -/
@[expose] noncomputable def find (x : QVec n) (χ : ℚ) (t : Alg S (Option (QVec (n + 1)))) :
    Alg S (Option (QVec (n + 1))) := .firstGood nZero (fun v => P.IsFound B T x χ v) t

open Classical in
/-- The runs in case (ii). -/
@[expose] noncomputable def findShort (t : Alg S (Option (QVec n))) : Alg S (Option (QVec n)) :=
  .firstGood nZero (fun d => P.IsShort B T d) t

omit A in
open Classical in
/-- The decoding algorithm has found the pair `y = (w, l)`; it stops with `x + w/l`, or it goes on. -/
@[expose] noncomputable def record (x : QVec n) (found : List (QVec n × ℤ)) (y : QVec n × ℤ) :
    List (QVec n × ℤ) ⊕ QVec n × List (QVec n × ℤ) :=
  if Stops (cols B) y then .inr (x + (y.2 : ℚ)⁻¹ • y.1, found ++ [y]) else .inl (found ++ [y])

/-- The decoding algorithm: its output, the representative `x`, and the pairs `(w, l)` of the outputs of `Find`. -/
@[expose] noncomputable def decode (c : Coset (cols B).length (P.lgR B T)) :
    Alg (embSig n) (Coefficients (cols B).length × QVec n × List (QVec n × ℤ)) := do
  let x ← .step [16, 3, 3] (P.rep B T c)
  let r ← .forEachUntil (P.chis p) [] fun χ found => do
    let o ← .ask (S := embSig n) (x, χ)
    .step [16, 3, 4] (o.elim (.inl found) fun v => record B x found (embParts (P.σ T) χ x v))
  pure (r.elim (fun found => (gridCoef _ (P.lgR B T) x, x, found)) fun r => (gridCoef _ (P.lgR B T) r.1, x, r.2))

/-- The largest `χ ∈ ℬ` with `χ² + σ² ‖u‖² ≤ α²`. -/
@[expose] noncomputable def largest (u : QVec n) : Option ℚ :=
  ((P.chis p).filter fun χ => χ ^ 2 + P.σ T ^ 2 * P02.normSq u ≤ P.α ^ 2).max?

/-- The cases (i) and (ii). -/
@[expose] noncomputable def fallback (u x : QVec n) (found : List (QVec n × ℤ)) : Alg (torSig n) (Option (QVec n)) := do
  match ← .step [16, 3, 6] ((found.map (far x u)).find? (· ≠ 0)) with
  | some w => pure (some w)
  | none =>
    match ← .step [16, 3, 7] (P.largest T p u) with
    | none => pure none
    | some χ =>
      let ub ← .step [16, 3, 9] ((P.σ T / χ) • u)
      .ask (S := torSig n) (ub, χ)

/-- The numbers `s_i²` and `μ_ji` of the sampler for `D_(𝔾,s)`, as in `drawG`. -/
noncomputable abbrev numbers : Klein.Ortho (cols B).length := Klein.ortho (fineGram (cols B) (P.lgR B T)) (P.s2 T)

variable [Draw.Reals]

/-- The decoding algorithm runs on the coset of `u ∼ D_(𝔾,s)`; if it does not return `u`: `u`, `x` and the pairs
found. The sampler reads the numbers `g`. -/
@[expose] noncomputable def trial (g : Klein.Ortho (cols B).length) :
    Alg (lvSig n) (Unit ⊕ QVec n × QVec n × List (QVec n × ℤ)) := do
  let e ← (Draw.kleinFrom 0 p g).inl
  let r ← (P.decode B T p (Ket.residueOf _ e)).inl.inr
  .step [16, 3, 5] (if r.1 = e then .inl () else .inr (gptQ _ (P.lgR B T) e, r.2))

/-- The algorithm `ℛ`, after the computation of the parameters. The numbers of the sampler are computed
once. -/
@[expose] noncomputable def levels : Alg (lvSig n) (Option (TransA ⟨n, B, T⟩)) := do
  let g ← .step [16, 3, 13] (P.numbers B T)
  let r ← .forEachUntil (List.replicate nZero ()) () fun _ _ => P.trial B T p g
  r.elim (fun _ => (Alg.ask (S := shortSig n) ()).inr.inr.inr.bind fun o => pure (o.map fun v => .inl (toFn v)))
    fun r => (P.fallback T p r.1 r.2.1 r.2.2).inl.inr.inr.bind fun o => pure (o.map .inr)

omit [Draw.Reals]

/-- The integer `p` of Appendix B.2; the test reads `p₀` binary digits. -/
@[expose] noncomputable def prec (k p₀ : ℕ) : ℕ := gridPrec B (P.σ T) P.α P.eps k P.m p₀

/-- The dual basis, which gives `𝔾`, the numbers `σ`, `s²`, `lg R`, `ϱ₀`, `p` and the set `ℬ`. -/
abbrev Params (n : ℕ) : Type := List (QVec n) × ℚ × ℚ × ℕ × ℚ × ℕ × List ℚ

@[expose, inherit_doc Params]
noncomputable def params : Params n := (dualL (cols B), P.σ T, P.s2 T, P.lgR B T, P.ϱ, p, P.chis p)

omit A in
open Classical in
/-- The bounds are tested; the overlattice and the parameters are computed and handed to the call. -/
@[expose] noncomputable def opening {α β : Type} (ok : Prop) (over : Alg noInterface α) (params : Params n) :
    Alg (Common.askSig (α × Params n) fun _ => β) (Option β) := do
  if ← .step [16, 3, 1] (decide ok) then
    let o ← Alg.compute over
    let y ← .step [16, 3, 2] params
    .ask (S := Common.askSig (α × Params n) fun _ => β) (o, y)
  else pure none

end Lv

/-! ## Remark 18.7 -/

/-- A common denominator of `T` and the entries of `B`. -/
@[expose] def denOf (B : List (QVec n)) (T : ℚ) : ℕ := T.den * (B.map fun b => ∏ i, (b i).den).prod

/-- The overlattice for an arbitrary modulus (P03 Remark 18.7), with `k' = min k n`: `Y = q⁻¹ X` if `n ≤ k`, and
otherwise the output of [GINX16, Algorithm 4] for `ℤ_q^k`; the map `𝖺` reads the first coefficients modulo `q`. -/
@[expose] noncomputable def modText (k k' q : ℕ) (B : List (QVec n)) (T : ℚ) : Alg S (OverData n k' q) :=
  if B.length ≤ k then .step [18, 7, 1] (GINX16.divide (.replicate k' q) B, List.ofFn fun i => Pi.single i 1)
  else do
    let d : ℚ ← .step [18, 7, 2] (denOf B T)
    let Y ← GINX16.structuralText (B.map (d • ·)) (d * T) (.replicate k' q)
    .step [18, 7, 3] (Y.map (d⁻¹ • ·), List.ofFn fun i => Pi.single i 1)

end QL.P03
