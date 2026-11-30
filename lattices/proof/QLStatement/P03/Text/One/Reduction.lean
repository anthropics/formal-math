/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Draw

/-! TRUSTED; no machine here. Paper 3, Sections 8 to 11: parameters, representations, Algorithm 8.7. The data lie in an
ordered field `K`, `ℝ` in Section 8 and `ℚ` in Section 11. -/

public section

namespace QL.P03

open Matrix Real Alg
open scoped Nat

variable {k n J : ℕ}

/-! ## Parameters -/

/-- `N = 3 n²`, (8.2) -/
@[expose] def bigN (n : ℕ) : ℕ := 3 * n ^ 2

/-- `θ = δ / (9 n²)`, (8.2) -/
@[expose] def theta {K : Type} [Field K] (n : ℕ) (δ : K) : K := δ / (9 * n ^ 2)

/-- `m̄ = 4 n ⌈lg (1 / (2 θ))⌉`, (8.2) -/
@[expose] noncomputable def mbar {K : Type} [Field K] [LinearOrder K] [FloorRing K] (n : ℕ) (δ : K) : ℕ :=
  4 * n * ceilLog (1 / (2 * theta n δ))

/-- `n ≥ 1` and `0 < δ ≤ 1`. -/
structure Range {K : Type} [Field K] [LinearOrder K] (n : ℕ) (δ : K) : Prop where
  one_le : 0 < n
  pos : 0 < δ
  le_one : δ ≤ 1

/-- The weight `α_j` for the nodes `w`. -/
@[expose] def weight {K : Type} [Field K] (w : Fin J → K) (j : Fin J) : K :=
  (1 - w j ^ 2) * ∏ i ∈ Finset.univ.erase j, w i * (1 - w i * w j) / (w i - w j)

/-- The weight `α_(j+1)` for `w_j = (j / 2J)²` (Definition 9.3; indices from 0). -/
@[expose] def alpha (J : ℕ) (j : Fin J) : ℚ := weight (fun i : Fin J => (((i : ℕ) + 1 : ℚ) / (2 * J)) ^ 2) j

/-- `ϑ_(j+1) = 1 - (j+1)² / 4J²` -/
@[expose] def vartheta (J : ℕ) (j : Fin J) : ℚ := 1 - ((j : ℕ) + 1 : ℚ) ^ 2 / (4 * J ^ 2)

/-- `ϑ_j` for Gaussian vectors (`g = true`), `1` for the worst case. -/
@[expose] def vth (g : Bool) (J : ℕ) (j : Fin J) : ℚ := bif g then vartheta J j else 1

/-- `ε_J = (J!)² / (2J)^(2J)` -/
@[expose] def epsJ (J : ℕ) : ℚ := (J ! : ℚ) ^ 2 / (2 * J) ^ (2 * J)

/-- `C_J = ∑ |α_j| / j` -/
@[expose] def cJ (J : ℕ) : ℚ := ∑ j : Fin J, |alpha J j| / ((j : ℕ) + 1)

/-- Methods that approximate the real numbers of Part 1. -/
class Reals where
  cdf (x : ℚ) : HasApp (Draw.cdf x)
  height (x : ℚ) : HasApp (log x / π)
  rootMul (q r : ℚ) : HasApp ((q : ℝ) * √(r : ℝ))
  pi : HasApp π
  root (q : ℚ) : HasApp √(q : ℝ)
  overTwoPi (q : ℚ) : HasApp ((q : ℝ) * (2 * π)⁻¹)
  reps (x : ℚ) : HasApp (5.2 * log x)
  sinSq (t : ℚ) : HasApp (sin (π * t) ^ 2)

attribute [instance_reducible] Reals.cdf

section
variable [Reals]

/-- The rational number `H²`. -/
@[expose] noncomputable def hSq (n : ℕ) (δ : ℚ) : ℚ := app _ (h := Reals.height (8 * n / δ)) 3 + 1 / 8

/-- P03 Equation 11.1: the least positive integer with `ε_J ≤ θ / (70 √m̄)` and `J ≥ H²`. -/
@[expose] noncomputable def bigJ (n : ℕ) (δ : ℚ) : ℕ :=
  sInf {J | 1 ≤ J ∧ 4900 * mbar n δ * epsJ J ^ 2 ≤ theta n δ ^ 2 ∧ hSq n δ ≤ J}

/-- `κ = 2 J + 1` -/
@[expose] noncomputable def kappa (n : ℕ) (δ : ℚ) : ℕ := 2 * bigJ n δ + 1

end

/-- The least integer `h_τ ≥ 0` with `4^(h_τ) ≥ τ²`. -/
@[expose] def hTau (τ2 : ℚ) : ℕ := Nat.clog 4 ⌈τ2⌉₊

/-- The least integer `h₀` with `2^(h₀) ≥ 2^(2n + h_τ + 4) (n m̄)^(1/2) / θ`. -/
@[expose] noncomputable def hZero (n : ℕ) (τ2 δ : ℚ) : ℕ :=
  Nat.clog 4 ⌈(4 : ℚ) ^ (2 * n + hTau τ2 + 4) * (n * mbar n δ) / theta n δ ^ 2⌉₊

/-- The integer `h_ψ` of Lemma 11.1, for the size `s` of `(B, τ², δ)`. -/
@[expose] def hPsi (n h₀ s : ℕ) : ℕ := 2 ^ 10 * (n + h₀ + s + 1) ^ 5

/-- The integer `h_ψ` of Section 11.3. -/
@[expose] noncomputable def hRep {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ) : ℕ :=
  hPsi n (hZero n τ2 δ) (leafCount (B, τ2, δ))

/-- The grid `(2^(-p) ℤ / ℤ)^n`; the point `y` is held as `2^p y`. -/
abbrev Grid (p n : ℕ) : Type := Fin n → ZMod (2 ^ p)

/-- `⌊x⌉_p`: each coordinate is rounded to the nearest multiple of `2^(-p)` (ties upward) and reduced modulo 1. -/
@[expose] def roundP {K : Type} [Field K] [LinearOrder K] [FloorRing K] (p : ℕ) (x : Fin n → K) : Grid p n :=
  fun i => (round (2 ^ p * x i) : ℤ)

/-! ## Representations -/

/-- P03 Definition 8.2: a pair `ψ = (U, W)` of rank `k`; `W` is the list of its rows. -/
structure Rep (K : Type) (n : ℕ) : Type where
  k : ℕ
  pos : 0 < k
  le : k ≤ n
  U : Matrix (Fin n) (Fin n) ℤ
  W : List (Fin k → K)

/-- The rank is written in unary. -/
instance encRep {K : Type} [Enc K] : Enc (Rep K n) := ⟨fun ψ => enc (UnaryNumber.mk ψ.k, ψ.U, ψ.W)⟩

/-- The vector `(x, z')`. -/
@[expose] def glue {α : Type} (k : ℕ) (x : Fin k → α) (z : Fin (n - k) → α) : Fin n → α :=
  fun i => if h : i < k then x ⟨i, h⟩ else z ⟨i - k, by omega⟩

/-- The matrix with the blocks `U'` and `Id`. -/
@[expose] def extend (n : ℕ) (U' : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => if h : i < k ∧ j < k then U' ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

/-- The matrix `Š = ∑ ǧ_i ǧ_iᵀ`. -/
@[expose] def checkS {K : Type} [Field K] (g : List (Fin k → K)) : Matrix (Fin k) (Fin k) K :=
  (g.map fun x => vecMulVec x x).sum

namespace Rep

variable {K : Type} [Field K] (B : Matrix (Fin n) (Fin n) K) (τ2 : K) (ψ : Rep K n)

/-- `U ∈ GL_n(ℤ)` -/
@[expose] def Valid : Prop := IsUnit ψ.U.det

/-- The matrix `B^(-T) U` with the columns `d_1, …, d_n`. -/
@[expose] noncomputable def dAll : Matrix (Fin n) (Fin n) K := B⁻¹ᵀ * ψ.U.map (↑)

/-- The matrix `D = (d_1, …, d_k)`. -/
@[expose] noncomputable def D : Matrix (Fin n) (Fin ψ.k) K := (ψ.dAll B).submatrix id (Fin.castLE ψ.le)

/-- The matrix `W`. -/
@[expose] def Wm : Matrix (Fin ψ.W.length) (Fin ψ.k) K := of fun i => ψ.W[i]

/-- `Γ = τ² (Dᵀ D + Wᵀ W)` -/
@[expose] noncomputable def gram : Matrix (Fin ψ.k) (Fin ψ.k) K := τ2 • ((ψ.D B)ᵀ * ψ.D B + ψ.Wmᵀ * ψ.Wm)

/-- The numbers `‖c̃_1‖², …, ‖c̃_k‖²`. -/
@[expose] noncomputable def norms : List K := .ofFn (gsSq (ψ.gram B τ2))

/-- The first index. -/
@[expose] def first : Fin ψ.k := ⟨0, ψ.pos⟩

/-- The last index. -/
@[expose] def last : Fin ψ.k := ⟨ψ.k - 1, Nat.sub_lt ψ.pos one_pos⟩

/-- The representation of rank `n` with `U = Id` and the empty matrix `W`. -/
@[expose] def start (K : Type) (hn : 0 < n) : Rep K n := ⟨n, hn, le_rfl, 1, []⟩

/-- P03 (Change of basis, before Lemma 8.4). -/
@[expose] def change (U' : Matrix (Fin ψ.k) (Fin ψ.k) ℤ) : Rep K n :=
  ⟨ψ.k, ψ.pos, ψ.le, ψ.U * extend n U', ψ.W.map (· ᵥ* U'.map (↑))⟩

/-- P03 (Rank-one update, before Lemma 8.4), for `ζ = τ 𝐰`. -/
@[expose] def widen (w : Fin ψ.k → K) : Rep K n := ⟨ψ.k, ψ.pos, ψ.le, ψ.U, ψ.W ++ [w]⟩

omit [Field K] in
theorem drop_le : max 1 (ψ.k - 1) ≤ ψ.k := max_le ψ.pos (Nat.sub_le ..)

/-- P03 (Removal, before Lemma 8.4), for `k ≥ 2`. -/
@[expose] def drop : Rep K n :=
  ⟨max 1 (ψ.k - 1), by omega, ψ.drop_le.trans ψ.le, ψ.U, ψ.W.map (· ∘ Fin.castLE ψ.drop_le)⟩

end Rep

/-- `U^(-T)` -/
@[expose] noncomputable def Rep.invT {n : ℕ} (ψ : Rep ℚ n) : Matrix (Fin n) (Fin n) ℚ := (ψ.U.map (↑) : Matrix _ _ ℚ)⁻¹ᵀ

/-- The standing hypotheses of Section 8: `B` is invertible, `τ > 0`. -/
structure Data {K : Type} [Field K] [LinearOrder K] (B : Matrix (Fin n) (Fin n) K) (τ2 : K) : Prop where
  unit : IsUnit B.det
  pos : 0 < τ2

/-- The eigenvalues of `Γ` lie between `x` and `y`. -/
@[expose]
def EigenIn {K : Type} [Field K] [PartialOrder K] [StarRing K] (Γ : Matrix (Fin k) (Fin k) K) (x y : K) : Prop :=
  (Γ - x • (1 : Matrix _ _ K)).PosSemidef ∧ (y • (1 : Matrix _ _ K) - Γ).PosSemidef

/-- P03 (Bounded bit length). -/
structure Bounded (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℚ) (ψ : Rep ℚ n) (h : ℕ) : Prop where
  valid : ψ.Valid
  rows : ψ.W.length ≤ bigN n
  eigenQ : EigenIn (ψ.gram B τ2) (2 ^ h)⁻¹ (2 ^ h)
  sizeB : leafCount B ≤ h
  sizeU : leafCount ψ.U ≤ h
  sizeW : leafCount ψ.W ≤ h
  sizeτ : leafCount τ2 ≤ h
  inv : ∀ i, ∑ j, |(ψ.U.map (↑) : Matrix _ _ ℚ)⁻¹ᵀ i j| ≤ 2 ^ h

/-! ## Algorithm 8.7

The LLL algorithm, the alternative in step 5 and the estimate are calls (answered in `prepAnswer`). A vector
`ζ = τ 𝐰` is given by `𝐰`, a row `g` of `Ĝ` by `ǧ`. -/

variable {K : Type}

/-- Step 2: a change of basis. -/
@[expose, reducible] def lllSig (K : Type) (n : ℕ) : Interface := ⟨Rep K n, fun ψ => Matrix (Fin ψ.k) (Fin ψ.k) ℤ⟩

/-- Step 5, given `Γ⁻¹` and the rows `ǧ_i`: «verified», or a vector `𝐰`. -/
@[expose, reducible] def chooseSig (K : Type) (n : ℕ) : Interface :=
  ⟨Σ ψ : Rep K n, Matrix (Fin ψ.k) (Fin ψ.k) K × List (Fin ψ.k → K), fun q => Option (Fin q.1.k → K)⟩

/-- Step 5, given `𝐰`: an estimate `ǧ`. -/
@[expose, reducible] def estSig (K : Type) (n : ℕ) : Interface := ⟨Σ ψ : Rep K n, Fin ψ.k → K, fun q => Fin q.1.k → K⟩

/-- The calls of Algorithm 8.7. -/
abbrev redSig (K : Type) (n : ℕ) : Interface := (lllSig K n ⊞ chooseSig K n) ⊞ estSig K n

/-- The call in step 2. -/
@[expose] def askLLL (ψ : Rep K n) : Alg (redSig K n) (Matrix (Fin ψ.k) (Fin ψ.k) ℤ) :=
  (ask (S := lllSig K n) ψ).inl.inl

/-- The first call in step 5. -/
@[expose] def askChoose (ψ : Rep K n) (G : Matrix (Fin ψ.k) (Fin ψ.k) K) (g : List (Fin ψ.k → K)) :
    Alg (redSig K n) (Option (Fin ψ.k → K)) := (ask (S := chooseSig K n) ⟨ψ, G, g⟩).inr.inl

/-- The second call in step 5. -/
@[expose] def askEst (ψ : Rep K n) (w : Fin ψ.k → K) : Alg (redSig K n) (Fin ψ.k → K) :=
  (ask (S := estSig K n) ⟨ψ, w⟩).inr

/-- The recorded pairs `(𝐰_i, ǧ_i)`. -/
abbrev Rows (ψ : Rep K n) : Type := List ((Fin ψ.k → K) × (Fin ψ.k → K))

/-- A representation with vectors `ζ_i` and a map `Ĝ`. -/
abbrev Pre (K : Type) (n : ℕ) : Type := Σ ψ : Rep K n, Rows ψ

/-- The output: `⊥`, a vector of `L*`, or a representation with vectors and a map. -/
abbrev RedOut (K : Type) (n : ℕ) : Type := Option ((Fin n → K) ⊕ Pre K n)

variable [Field K] [LinearOrder K] [Enc K] (B : Matrix (Fin n) (Fin n) K) (τ2 δ H2 : K)

/-- One round of step 3; `s` lists the numbers `‖c̃_j‖²`, which a removal does not change. -/
@[expose] def projectStep (s : List K) (ψ : Rep K n) : Alg (redSig K n) (Rep K n ⊕ Option (Rep K n)) :=
  .step [8, 7, 3] (if H2 ≤ s.getD (ψ.k - 1) 0 then if ψ.k = 1 then .inr none else .inl ψ.drop else .inr (some ψ))

/-- Steps 5 and 6, once, given `Γ` and `G = Γ⁻¹`: more rows, a rank-one update, or an output. Steps 5, 6. -/
@[expose] def gatherStep (ψ : Rep K n) (Γ G : Matrix (Fin ψ.k) (Fin ψ.k) K) (R : Rows ψ) :
    Alg (redSig K n) (Rows ψ ⊕ (Rep K n ⊕ RedOut K n)) := do
  let R ← .step [8, 7, 5] R
  match ← askChoose ψ G (R.map (·.2)) with
  | none => return .inr (.inr (some (.inr ⟨ψ, R⟩)))
  | some w =>
    let g ← askEst ψ w
    let long ← .step [8, 7, 5, 1] (decide (1 / 4 < quad Γ g))
    if long then return .inr (.inr none) else
    .step [8, 7, 6] (if τ2 * (g ⬝ᵥ w) ^ 2 < theta n δ ^ 2 then .inr (.inl (ψ.widen w)) else .inl (R ++ [(w, g)]))

/-- Steps 4 to 6, until step 2 is reached again or the algorithm stops. Step 4. -/
@[expose] noncomputable def gather (ψ : Rep K n) : Alg (redSig K n) (Rep K n ⊕ RedOut K n) := do
  let Γ ← .step [8, 7, 4, 1] (ψ.gram B τ2)
  let G ← .step [8, 7, 4, 2] Γ⁻¹
  loop (gatherStep τ2 δ ψ Γ G) []

/-- Steps 2 and 3: an output, or the representation with which step 4 is reached. Steps 2, 3. -/
@[expose] noncomputable def shape (ψ : Rep K n) : Alg (redSig K n) (RedOut K n ⊕ Rep K n) := do
  let ψ ← .step [8, 7, 2, 1] (ψ.change (← askLLL ψ))
  let s ← .step [8, 7, 2, 2] (ψ.norms B τ2)
  let short ← .step [8, 7, 2, 3] (decide (s.getD 0 0 < H2))
  if short then .step [8, 7, 2, 4] (.inl (some (.inl ((ψ.D B).col ψ.first)))) else
  match ← loop (projectStep H2 s) ψ with
  | none => return .inl none
  | some ψ => return .inr ψ

/-- From step 2 to step 2. -/
@[expose] noncomputable def reduceRound (ψ : Rep K n) : Alg (redSig K n) (Rep K n ⊕ RedOut K n) := do
  let ψ ← .step [8, 7, 2] ψ
  match ← shape B τ2 H2 ψ with
  | .inl o => return .inr o
  | .inr ψ => gather B τ2 δ ψ

/-- P03 Algorithm 8.7. Step 1. -/
@[expose] noncomputable def reduce (hn : 0 < n) : Alg (redSig K n) (RedOut K n) :=
  loop (reduceRound B τ2 δ H2) (.start K hn)

end QL.P03
