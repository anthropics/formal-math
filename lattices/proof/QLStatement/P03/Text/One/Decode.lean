/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Chain
public import QLStatement.P03.Text.One.Estimation

/-! TRUSTED; no machine here. Paper 3: Algorithm 10.2, advice strings, Lemma 11.6, the decoder of Proposition
11.7, the two algorithms of Theorem 5.1, and the choice among three samples in the proof of Theorem A. -/

public section

namespace QL.P03

open QL.Common P02 Matrix Alg

variable {n p : ℕ}

/-! ## Algorithm 10.2

`T` holds the points, `Y` the estimates, `P` is `Ĝ⁺`, and `rd` rounds the numbers `⟪c_j, ·⟫`. The estimates are calls:
`(none, x)` asks for `Y^g(x)`, and `(some i, x)`, in the iteration `i`, for `Y^w(x)`. -/

/-- The estimates of Algorithm 10.2. -/
@[expose, reducible] def decSig (T Y : Type) : Interface := ⟨Option ℕ × T, fun _ => Y⟩

section
variable (K : Type) {T Y : Type} [Field K] [AddCommGroup T] [Module K T] [Enc T] (P : Y → T) (N : ℕ) (t : T)

/-- Steps 1 and 2: the point `z_N`. -/
@[expose] def refine : Alg (decSig T Y) T := do
  let y ← ask (S := decSig T Y) (none, t)
  let z₀ ← .step [10, 2, 1] (P y)
  forEach (List.range N) z₀ fun i z => do
    let target ← .step [10, 2, 2, 1] ((2 ^ i : K) • (t - z))
    let y ← ask (S := decSig T Y) (some i, target)
    .step [10, 2, 2] (z + ((2 ^ i)⁻¹ : K) • P y)

/-- P03 Algorithm 10.2. Step 3. -/
@[expose] def decode {k : ℕ} (rd : T → Fin k → ℤ) : Alg (decSig T Y) (Fin k → ℤ) := do
  let z ← refine K P N t
  .step [10, 2, 3] (rd (t - z))

end

/-! ## Definition 11.5, Lemma 11.6 and the decoder of Proposition 11.7 -/

/-- P03 Definition 11.5: the objects that an advice string encodes, for `p` bits of precision. -/
structure Str (n p : ℕ) : Type where
  B : Matrix (Fin n) (Fin n) ℚ
  (τ2 δ : ℚ)
  ψ : Rep ℚ n
  rows : Rows ψ

namespace Str

variable (s : Str n p)

/-- `h_ψ` -/
noncomputable abbrev hψ : ℕ := hRep s.B s.τ2 s.δ

noncomputable instance encStr : Enc (Str n p) :=
  ⟨fun s => enc ((s.B, s.τ2, s.δ, UnaryNumber.mk p), s.ψ, UnaryNumber.mk s.hψ, s.rows)⟩

/-- `θ` -/
abbrev θ : ℚ := theta n s.δ

/-- `Γ` -/
noncomputable abbrev Γ : Matrix (Fin s.ψ.k) (Fin s.ψ.k) ℚ := s.ψ.gram s.B s.τ2

/-- The vectors `𝐰_i`. -/
@[expose] def w (i : Fin s.rows.length) : Fin s.ψ.k → ℚ := s.rows[i].1

/-- The vectors `ǧ_i`. -/
@[expose] def g (i : Fin s.rows.length) : Fin s.ψ.k → ℚ := s.rows[i].2

/-- The objects are as in Definition 11.5: `(B, τ², δ)` is an input of Theorem A, and `ψ` is a representation. -/
structure Formed : Prop where
  data : Data s.B s.τ2
  range : Range n s.δ
  valid : s.ψ.Valid

/-- What the algorithms of Lemma 11.6 check first. -/
structure Check : Prop extends s.Formed where
  bounded : Bounded s.B s.τ2 s.ψ s.hψ
  midQ : ∀ i, 0.45 ≤ s.τ2 * quad s.Γ⁻¹ (s.w i) ∧ s.τ2 * quad s.Γ⁻¹ (s.w i) ≤ 0.5
  lt : s.rows.length < mbar n s.δ
  psd : (checkS (List.ofFn s.g) - (3 / 4 * s.θ) ^ 2 • s.Γ⁻¹).PosSemidef

/-- `N' = ⌈k/2⌉ + 1` -/
@[expose] def rounds : ℕ := (s.ψ.k + 1) / 2 + 1

/-- `ε' = 10^(-5) / (N' + 1)` -/
@[expose] def ε' : ℚ := 1e-5 / (s.rounds + 1)

/-- The matrix of `Ĝ⁺`, which maps `Y` to `Š⁻¹ ∑ Y_i ǧ_i`. -/
@[expose]
noncomputable def plus : Matrix (Fin s.ψ.k) (Fin s.rows.length) ℚ := (checkS (List.ofFn s.g))⁻¹ * (of s.g)ᵀ

/-- `max {n, 8}` -/
abbrev n₈ (_ : Str n p) : ℕ := max n 8

/-- The point `∑ x_j d_j` of `L'`. -/
@[expose] noncomputable def pointOf (x : Coefficients s.ψ.k) : Fin n → ℚ := s.ψ.D s.B *ᵥ fun j => x j

/-- The basis `(D; W)` of the lattice `X`. -/
@[expose] noncomputable def basis : List (QVec (n + s.ψ.W.length)) :=
  List.ofFn fun j => Fin.append ((s.ψ.D s.B).col j) (s.ψ.Wm.col j)

variable [Reals]

/-- `J` -/
noncomputable abbrev J : ℕ := bigJ n s.δ

/-- `κ` -/
noncomputable abbrev κ : ℕ := kappa n s.δ

/-- `r² = 1 / (2J)²` -/
@[expose] noncomputable def rSq : ℚ := 1 / (2 * s.J) ^ 2

/-- `ε = θ r / 9` -/
@[expose] noncomputable def ε : ℚ := s.θ * (1 / (2 * s.J)) / 9

/-- `h₂ = h₁ + n + 3` -/
@[expose] noncomputable def hTwo : ℕ := hTarget n p (mbar n s.δ) s.J s.hψ s.ε + n + 3

/-- The estimates of Algorithm 10.2 are those of Proposition 11.4 (b). -/
@[expose] noncomputable def estimate (q : (decSig (Fin s.ψ.k → ℚ) (Fin s.rows.length → ℚ)).Query) :
    Alg (meanSig n) (Fin s.rows.length → ℚ) := tiltEst s.B s.τ2 s.J s.hψ s.ψ s.w q.1.isNone q.2 s.ε s.ε'

open _root_.Classical in
/-- P03 Lemma 11.6: the algorithm of the proof, given the approximations `t` of the coordinates of the target. -/
@[expose] noncomputable def decodeFin (t : Fin s.ψ.k → ℚ) : Alg (meanSig n) (Fin s.ψ.k → ℤ) := do
  let passes ← .step [11, 6, 1] (decide s.Check)
  if passes then
    let P ← .step [11, 6, 2] s.plus
    (decode ℚ P.mulVec s.rounds t fun x j => round (x j)).subst s.estimate
  else .pure 0

/-- `lg R` for the least power of two `R ≥ 2` with `R ≥ 4 κ² max{n,8}^(1/2) max ‖𝐞_j‖`. -/
@[expose] noncomputable def lgR : ℕ := max 1 (Nat.clog 4 (Finset.univ.sup fun j => ⌈16 * s.κ ^ 4 * s.n₈ * s.Γ⁻¹ j j⌉₊))

/-- `r₀² = r² - 1/κ²` -/
@[expose] noncomputable def r₀Sq : ℚ := s.rSq - 1 / s.κ ^ 2

/-- The approximations of the coordinates of `e₀`. -/
@[expose] noncomputable def noise₀ : CoinMap (Fin s.ψ.k → ℚ) := s.ψ.noise s.B s.τ2 s.r₀Sq s.r₀Sq s.hTwo s.hψ

/-- The decoder, given the random bits `ω`; `t = x̄ / R + e₀`. -/
@[expose]
noncomputable def decodeGiven (x : Coset s.ψ.k s.lgR) (ω : Fin s.noise₀.len → Bool) :
    Alg (meanSig n) (Coefficients s.ψ.k) := do
  let e₀ ← s.ψ.noiseText s.B s.τ2 s.r₀Sq s.r₀Sq s.hTwo s.hψ [11, 7, 3] ω
  let t ← .step [11, 7, 4] ((fun j => ((x j).val : ℚ) / 2 ^ s.lgR) + e₀)
  let l ← s.decodeFin t
  .step [11, 7, 5] fun j => (x j).val - 2 ^ s.lgR * l j

/-! ## Theorem 5.1 -/

/-- The least integer `h ≥ h₂ + 1` such that an error of `2^(-h)` changes the inner products with the `d_j` by at most
`2^(-h₂-1)`. -/
@[expose] noncomputable def hIn : ℕ :=
  s.hTwo + 1 + Nat.clog 2 (Finset.univ.sup fun j => ⌈∑ i, |s.ψ.D s.B i j|⌉₊)

/-- The noise that is added to the target. -/
@[expose] noncomputable def noise (σ2 : ℚ) : CoinMap (Fin s.ψ.k → ℚ) :=
  s.ψ.noise s.B s.τ2 (s.rSq - σ2 / s.τ2) s.rSq (s.hTwo + 1) s.hψ

/-- P03 Theorem 5.1: the second algorithm, given `τ'²` and the approximations `x`. -/
@[expose] noncomputable def decodeAt (σ2 : ℚ) (x : Fin n → ℚ) : Alg (RunSig (Grid p n)) (Fin s.ψ.k → ℤ) := do
  let ω ← Common.toss (s.noise σ2).len
  let e ← s.ψ.noiseText s.B s.τ2 (s.rSq - σ2 / s.τ2) s.rSq (s.hTwo + 1) s.hψ [5, 1, 4] ω
  let t ← .step [5, 1, 5] ((s.ψ.D s.B)ᵀ *ᵥ x + e)
  (s.decodeFin t).subst (meanC p)

/-- The bit string, and what is returned with it. -/
@[expose]
noncomputable def written (s : Str n p) : Σ k, RatMatrix n k × RatMatrix k k × List Bool :=
  ⟨s.ψ.k, s.ψ.D s.B, s.Γ, (enc s).prefixCode⟩

end Str

/-- The error bound of the estimates, a rational number between `θ / (800 √m̄)` and `θ / (400 √m̄)`. -/
@[expose] noncomputable def prepErr (n : ℕ) (δ : ℚ) : ℚ := theta n δ / (400 * sqrtUp (mbar n δ))

/-- Their error probability. -/
@[expose] noncomputable def prepProb (n : ℕ) (δ ε : ℚ) : ℚ := ε / ((bigN n + 1) * mbar n δ)

/-- `⊥`, a vector, or an advice string. -/
abbrev PrepOut (n p : ℕ) : Type := Option ((Fin n → ℚ) ⊕ Str n p)

/-- The output of the first algorithm: a vector, or `k`, the matrix `D` with the columns `d₁, …, d_k`, `Γ` and a bit
string. -/
abbrev Prepared (n : ℕ) : Type := RatVector n ⊕ Σ k, RatMatrix n k × RatMatrix k k × List Bool

/-- A nonzero member of least Euclidean norm. -/
@[expose] def leastNonzero (l : List (Fin n → ℚ)) : Option (Fin n → ℚ) := (l.filter (· ≠ 0)).argmin P02.normSq

/-- Proof of Theorem A: three samples, and a nonzero one of least norm among them. -/
@[expose] def thrice {S : Interface} (t : Alg S (Fin n → ℚ)) : Alg S (Option (Fin n → ℚ)) := do
  let d₁ ← t
  let d₂ ← t
  let d₃ ← t
  .step [11, 0, 1] (leastNonzero [d₁, d₂, d₃])

variable [Reals] (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ ε : ℚ)

/-- The calls of Algorithm 8.7: the algorithm of [LLL82], the choice of `ζ`, Proposition 11.4 (a). The choice of `ζ` may
end without a loop; `tick` counts it as one step. -/
@[expose] noncomputable def prepAnswer : ∀ q : (redSig ℚ n).Query, Alg (meanSig n) ((redSig ℚ n).Answer q)
  | .inl (.inl ψ) => (lllText (ψ.gram B τ2)).bind fun U => .pure Uᵀ
  | .inl (.inr q) => tick.bind fun _ => choose n τ2 δ q.2.1 q.2.2
  | .inr q => rowEst B τ2 (bigJ n δ) (hRep B τ2 δ) q.1 q.2 (prepErr n δ) (prepProb n δ ε)

/-- The first algorithm of Theorem 5.1 and its quantum variant. -/
@[expose] noncomputable def prep (p : ℕ) (hn : 0 < n) : Alg (meanSig n) (PrepOut n p) := do
  let o ← (reduce B τ2 δ (hSq n δ) hn).subst (prepAnswer B τ2 δ ε)
  .step [5, 1, 2] (o.map (Sum.map id fun x => ⟨B, τ2, δ, x.1, x.2⟩))

/-- P03 Theorem 5.1: the first algorithm. -/
@[expose] noncomputable def first (hn : 0 < n) (B : RatMatrix n n) (τ2 δ ε : ℚ) (p : ℕ) :
    Alg (RunSig (Grid p n)) (Option (Prepared n)) :=
  ((prep B τ2 δ ε p hn).subst (meanC p)).bind fun o => .step [5, 1, 3] (o.map (Sum.map id Str.written))

end QL.P03
