/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.TheoremD
public import QLStatement.P02.Text.Ends
public import QLStatement.P02.Text.Tower

/-! TRUSTED. Paper 2, Part 1: reductions to SIS and to Module-SIS, and the claims of the running text. -/

public section

namespace QL.P02.End

open Common Real Matrix Crypto
open Euclid (successiveMinimum)

/-! The norm bound `β` is given by the integer `β²`. A program runs in time polynomial in a number `u`, which it is not
told (`Bounded.Untold`), and the size of its input, for every oracle (`PolyOracleProgram.Runs`). Apart from Remark 10.3,
a statement on programs ends by saying that they execute the printed algorithms. -/

section
variable {α I : Type} {O : I → Type} [Enc α] [Enc I] [∀ x, Enc (O x)]

/-- Given `a`, the oracle `𝒪` and a basis of rank `n` that satisfies `inst`, `P` finds with probability at least `1 - e`
vectors that approximate the filtration by minima within `γ` and satisfy `Φ`. Its time is polynomial in the
length of the input and in `u`, which it is not told. -/
@[expose] def FindsMinima (P : PolyOracleProgram) (u : ℕ) (a : α) (𝒪 : RandomFunction I O) (n : ℕ) (γ e : ℝ)
    (Φ : RatMatrix n n → (Fin n → QVec n) → Prop := fun _ _ => True) (inst : RatMatrix n n → Prop := fun _ => True) :
    Prop :=
  P.Untold ∧ ∀ B : RatMatrix n n, HasIndependentColumns B → inst B →
    P.Runs u (a, B) 𝒪.spec ⊤ ⊤ fun μ => 1 - e ≤ μ.prob {o | ∃ v ∈ o, (MinimaFiltration n γ).IsSolution B v ∧ Φ B v}

/-- Given `a` and the oracle `𝒪`, `P` solves `CVP_γ` in dimension `k` with probability at least `1 - e`, in the same
time. -/
@[expose] def FindsClosest (P : PolyOracleProgram) (u : ℕ) (a : α) (𝒪 : RandomFunction I O) (k : ℕ) (γ e : ℝ) : Prop :=
  P.Untold ∧ ∀ x, (CVP k γ).IsInstance x → P.Runs u (a, x) 𝒪.spec ⊤ ⊤ fun μ => 1 - e ≤ (CVP k γ).wins x μ

end

/-- Theorem A: parts (a) and (b), and the time bounds. -/
@[expose] def ReducesToSis (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop :=
  ∀ (n m q bsq : ℕ) [NeZero q] (δ : ℚ) (𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ),
    2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ bsq → 0 < δ → δ ≤ 1 → C * √bsq * √(n * logb 2 n) ≤ q →
    (δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _) →
      FindsMinima P₁ (m + ⌈1 / δ⌉₊) (n, m, q, bsq, δ) 𝒪 n (C * √bsq * √(n * logb 2 (n * m / δ))) (2⁻¹ ^ n)
        (fun B v => Covers B (C * √bsq * √n) ((δ / (n * m)) ^ C) v) ∧
      FindsClosest P₂ (m + ⌈1 / δ⌉₊ + ⌈√bsq⌉₊) (n, m, q, bsq, δ) 𝒪 (n - 1)
        (C * √bsq * √(n * logb 2 (n * m * √bsq / δ))) (2⁻¹ ^ n)) ∧
    -- the time bounds hold for every oracle
    (∀ B : RatMatrix n n, HasIndependentColumns B →
      P₁.Runs (m + ⌈1 / δ⌉₊) ((n, m, q, bsq, δ), B) 𝒪.spec ⊤ ⊤ fun _ : PMF (Option (Fin n → QVec n)) => True) ∧
    ∀ x : RatMatrix (n - 1) (n - 1) × QVec (n - 1), HasIndependentColumns x.1 →
      P₂.Runs (m + ⌈1 / δ⌉₊ + ⌈√bsq⌉₊) ((n, m, q, bsq, δ), x) 𝒪.spec ⊤ ⊤ fun _ : PMF (Option (QVec (n - 1))) => True

/-- P02 Remark 8.6: the same for stateful oracles whose success probability is at least `δ` in each state. The time
bounds of `ReducesToSis` (`PolyOracleProgram.Halts`, in `PolyOracleProgram.Runs`) cover stateful oracles. -/
@[expose] def ReducesStateful (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop :=
  ∀ (n m q bsq : ℕ) [NeZero q] (δ : ℚ), 2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ bsq → 0 < δ → δ ≤ 1 →
    C * √bsq * √(n * logb 2 n) ≤ q →
    let 𝒮 := {𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ | δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _)}
    (∀ B : RatMatrix n n, HasIndependentColumns B → P₁.RunsIn (m + ⌈1 / δ⌉₊) ((n, m, q, bsq, δ), B) 𝒮 fun μ =>
      1 - 2⁻¹ ^ n ≤ μ.prob {o | ∃ v ∈ o, (MinimaFiltration n (C * √bsq * √(n * logb 2 (n * m / δ)))).IsSolution B v ∧
        Covers B (C * √bsq * √n) ((δ / (n * m)) ^ C) v}) ∧
    ∀ x : RatMatrix (n - 1) (n - 1) × QVec (n - 1),
      HasIndependentColumns x.1 → P₂.RunsIn (m + ⌈1 / δ⌉₊ + ⌈√bsq⌉₊) ((n, m, q, bsq, δ), x) 𝒮
      fun μ => 1 - 2⁻¹ ^ n ≤ (CVP (n - 1) (C * √bsq * √(n * logb 2 (n * m * √bsq / δ)))).wins x μ

/-- After Theorem A: the vectors approximate the smoothing filtration. -/
@[expose] def FindsFiltration (C : ℕ) (P : PolyOracleProgram) : Prop :=
  ∀ (n m q bsq : ℕ) [NeZero q] (δ : ℚ) (𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ),
    2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ bsq →
    0 < δ → δ ≤ 1 → C * √bsq * √(n * logb 2 n) ≤ q → δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _) →
      ∀ B : RatMatrix n n,
      HasIndependentColumns B → P.Runs (m + ⌈1 / δ⌉₊) ((n, m, q, bsq, δ), B) 𝒪.spec ⊤ ⊤ fun μ =>
      1 - 2⁻¹ ^ n ≤ (SmoothingFiltration n ((δ / (n * m)) ^ C) (C * √bsq * √n)).wins B μ

/-- No assumption; for `q ≥ C β √(n lg n)`. P02 Theorem A, the sentence on the smoothing filtration after it, and Remark
8.6; P03 Theorem 4.5 (a) and (b). -/
structure TheoremA (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop where
  reduces : ReducesToSis C P₁ P₂
  stateful : ReducesStateful C P₁ P₂
  filtration : FindsFiltration C P₁
  minima : ExecutesMinima C P₁
  closest : ExecutesClosest C P₂

/-- No assumption. Oracles as in Theorem A exist if `q^n < 2^m` and `β² ≥ m`. -/
@[expose] def SisOracleExists : Prop := ∀ (n m q bsq : ℕ) [NeZero q], q ^ n < 2 ^ m → m ≤ bsq →
  ∃ 𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ, 𝒪.success (SIS n m q √bsq) (uniformLaw _) = 1

/-! ## Section 9 -/

/-- No assumption. P02 Corollary 9.1, parts (a) and (b), and the last claim for the oracles of (b). -/
@[expose] def AverageCase (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop :=
  (∀ (n m q : ℕ) [NeZero q] (γ δ : ℚ), ClassNumbers n m q γ δ →
    (∀ A : SisInst n m q, successiveMinimum (kernelLattice A) 1 < 2 * √m) ∧
      (3 / 4 ≤ (uniformLaw (SisInst n m q)).prob {A | successiveMinimum (kernelLattice A) m < 3 * √m}) ∧
    ∀ 𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ, δ ≤ 𝒪.success (ShortInKernel n m q γ) (uniformLaw _) →
      δ ≤ 𝒪.success (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _) ∧ (C * γ * √(m * n * logb 2 n) ≤ q →
        FindsMinima P₁ (m + ⌈1 / δ⌉₊) (n, m, q, γ, δ) 𝒪 n (C * γ * √(m * n * logb 2 (n * m * γ / δ))) (2⁻¹ ^ n) ∧
        FindsClosest P₂ (m + ⌈1 / δ⌉₊ + ⌈γ⌉₊) (n, m, q, γ, δ) 𝒪 (n - 1) (C * γ * √(m * n * logb 2 (n * m * γ / δ)))
          (2⁻¹ ^ n))) ∧
  ExecutesAverage C P₁ P₂

/-- P02 Corollary 9.1 (c) and the last claim, for the problem `A m γ` in dimension `m`: `P` is the oracle for SIS, and
`r` finds a short vector with the solver. -/
@[expose] def WorstCase {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)] (A : ∀ m, ℝ → Search (I m) fun _ => V m)
    (r : ∀ m, RatMatrix m m → Alg (askSig (I m) fun _ => V m) (Option (QVec m))) (C : ℕ) (P P₁ P₂ : PolyOracleProgram) :
    Prop :=
  (∀ (n m q : ℕ) [NeZero q] (γ : ℚ), ClassNumbers n m q γ (1 / 2) → (A m γ).ForSolvers (2 / 3) fun 𝒪 =>
    (∃ 𝒪' : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ, (∀ x, P.Runs 0 (γ, x) 𝒪.spec ⊤ m (· = 𝒪' x)) ∧
      1 / 2 ≤ 𝒪'.success (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _)) ∧ (C * γ * √(m * n * logb 2 n) ≤ q →
      FindsMinima P₁ m (n, m, q, γ) 𝒪 n (C * γ * √(m * n * logb 2 (n * m * γ * 2))) (2⁻¹ ^ n) ∧
      FindsClosest P₂ (m + ⌈γ⌉₊) (n, m, q, γ) 𝒪 (n - 1) (C * γ * √(m * n * logb 2 (n * m * γ * 2))) (2⁻¹ ^ n))) ∧
  ExecutesWorst r C P P₁ P₂

/-- No assumption. Corollary 9.1 (c) for `SVP`. -/
abbrev WorstSVP : ℕ → PolyOracleProgram → PolyOracleProgram → PolyOracleProgram → Prop := WorstCase SVP fun _ => askOne

/-- No assumption. Corollary 9.1 (c) for `SIVP`. -/
abbrev WorstSIVP : ℕ → PolyOracleProgram → PolyOracleProgram → PolyOracleProgram → Prop :=
  WorstCase SIVP fun _ => askFirst

/-- No assumption. Corollary 9.1 (c) for `SMP`. -/
abbrev WorstSMP : ℕ → PolyOracleProgram → PolyOracleProgram → PolyOracleProgram → Prop :=
  WorstCase SMP fun _ => askFirst

/-- No assumption. Corollary 9.1 (c) for `SAP`, which is asked for the subspace `{0}`. -/
abbrev WorstSAP : ℕ → PolyOracleProgram → PolyOracleProgram → PolyOracleProgram → Prop :=
  WorstCase SAP fun _ B => askOne (B, [])

/-- No assumption. Corollary 9.1 (c) for `CVP`, by [GMSS99, Theorem 6]. -/
abbrev WorstCVP : ℕ → PolyOracleProgram → PolyOracleProgram → PolyOracleProgram → Prop :=
  WorstCase CVP fun _ => GMSS99.svp

/-! ## Section 10 -/

/-- No assumption; for prime powers `q ≥ C β √(n lg n)`. P02 Theorem 10.2. -/
@[expose] def Modules (C : ℕ) (P : PolyOracleProgram) : Prop :=
  (∀ (a d m q bsq : ℕ) [NeZero q] (δ : ℚ) (𝒪 : RandomFunction (Fin m → Fin d → Fin (2 ^ a) → ZMod q) fun _ =>
    Fin m → Fin (2 ^ a) → ℤ), let n := 2 ^ a * d
    2 ≤ n → 1 ≤ m → IsPrimePow q → 1 ≤ bsq → 0 < δ → δ ≤ 1 → C * √bsq * √(n * logb 2 n) ≤ q →
    δ ≤ 𝒪.success (ModuleSIS (2 ^ a) d m q √bsq) (uniformLaw _) →
    FindsMinima P (m + ⌈1 / δ⌉₊) (2 ^ a, d, m, q, bsq, δ) 𝒪 n (C * √bsq * √(n * logb 2 (n * m / δ))) (2⁻¹ ^ n)
      (fun B v => Covers B (C * √bsq * √n) ((δ / (n * m)) ^ C) v) (IsModuleLattice (2 ^ a))) ∧
  ExecutesModules C P

/-! ## Section 11 -/

/-- No assumption; for `q > β`. P02 Theorem 11.1; P03 Theorem 4.6. `Q₁`, `Q₂` execute the algorithms of Proposition 11.6
as guests; they compute `1/δ₁ + 1/ω` on their own (`TowerBy`). -/
@[expose] def SmallModuli (C : ℕ) (P₁ P₂ Q₁ Q₂ : PolyOracleProgram) : Prop :=
  (∀ (n m q bsq binf : ℕ) [NeZero q] (δ : ℚ) (𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ),
    let γ := C * √bsq * √(n * logb 2 (n * m * binf / δ) / (1 - bsq / q ^ 2))
    2 ≤ n → 2 ≤ m → 2 ≤ q → 1 ≤ binf → binf ^ 2 ≤ bsq → bsq < q ^ 2 → 0 < δ → δ ≤ 1 →
    δ ≤ 𝒪.success (SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ √bsq ∧ ∀ j, |z j| ≤ binf}) (uniformLaw _) →
    FindsMinima P₁ (m + binf + ⌈1 / δ⌉₊) (n, m, q, bsq, binf, δ) 𝒪 n γ (2⁻¹ ^ n) ∧
    FindsClosest P₂ (m + binf + ⌈1 / δ⌉₊) (n, m, q, bsq, binf, δ) 𝒪 (n - 1) γ (2⁻¹ ^ n)) ∧
  ExecutesSmall P₁ P₂ Q₁ Q₂

/-- No assumption; for `q² > m`. P02 Corollary 11.2; `Q₁`, `Q₂` are as in `SmallModuli`. -/
@[expose] def Collisions (C : ℕ) (P₁ P₂ Q₁ Q₂ : PolyOracleProgram) : Prop :=
  (∀ (n m q : ℕ) [NeZero q] (δ : ℚ) (𝒪 : RandomFunction (SisInst n m q) fun _ => (Fin m → Bool) × (Fin m → Bool)),
    let γ := C * √(n * m * logb 2 (n * m / δ) / (1 - m / q ^ 2))
    2 ≤ n → 2 ≤ m → 2 ≤ q → m < q ^ 2 → 0 < δ → δ ≤ 1 → δ ≤ 𝒪.success (Collision n m q) (uniformLaw _) →
    FindsMinima P₁ (m + ⌈1 / δ⌉₊) (n, m, q, δ) 𝒪 n γ (2⁻¹ ^ n) ∧
      FindsClosest P₂ (m + ⌈1 / δ⌉₊) (n, m, q, δ) 𝒪 (n - 1) γ (2⁻¹ ^ n)) ∧
  ExecutesCollisions P₁ P₂ Q₁ Q₂

/-- No assumption. Oracles as in Corollary 9.1 (b) exist; so do those of Theorems 10.2 and 11.1, Proposition 11.6 and
Corollary 11.2 when there are more strings of bits than values. -/
structure SolversExist : Prop where
  perp : ∀ (n m q : ℕ) [NeZero q] (γ : ℝ),
    1 ≤ m → 1 ≤ γ → ∃ 𝒪, RandomFunction.success 𝒪 (ShortInKernel n m q γ) (uniformLaw _) = 1
  modules : ∀ (a d m q : ℕ) [NeZero q], q ^ (2 ^ a * d) < 2 ^ (m * 2 ^ a) →
    ∃ 𝒪, RandomFunction.success 𝒪 (ModuleSIS (2 ^ a) d m q √(m * 2 ^ a : ℕ)) (uniformLaw _) = 1
  signs : ∀ (n m q : ℕ) [NeZero q] (S : Set (Fin m → ℤ)), q ^ n < 2 ^ m → (∀ z, z ≠ 0 → (∀ j, |z j| ≤ 1) → z ∈ S) →
    ∃ 𝒪, RandomFunction.success 𝒪 (SISIn n m q S) (uniformLaw _) = 1
  collisions :
    ∀ (n m q : ℕ) [NeZero q], q ^ n < 2 ^ m → ∃ 𝒪, RandomFunction.success 𝒪 (Collision n m q) (uniformLaw _) = 1

/-- No assumption; for `q > β`. P02 Proposition 11.6. -/
@[expose] def CoprimeSolutions (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop :=
  (∀ (n m q bsq : ℕ) [NeZero q] (δ : ℚ) (𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ),
    let ω : ℚ := 1 - bsq / q ^ 2
    let δ₁ : ℚ := δ / (m * q)
    let γ := C * √bsq * √(n * logb 2 (n * m / (δ₁ * ω)) / ω)
    2 ≤ n → 2 ≤ m → 2 ≤ q → 1 ≤ bsq → bsq < q ^ 2 → 0 < δ → δ ≤ 1 →
    δ ≤ 𝒪.success (SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ √bsq ∧ Int.gcd (Finset.univ.gcd z) q = 1}) (uniformLaw _) →
    FindsMinima P₁ (⌈1 / δ₁⌉₊ + ⌈1 / ω⌉₊) (n, m, q, bsq, δ) 𝒪 n γ (2⁻¹ ^ (n + 1)) ∧
    FindsClosest P₂ (⌈1 / δ₁⌉₊ + ⌈1 / ω⌉₊) (n, m, q, bsq, δ) 𝒪 (n - 1) γ (2⁻¹ ^ (n + 1))) ∧
  ExecutesTower P₁ P₂

/-! ## Claims in the running text -/

/-- No assumption. After Definition 1.2: vectors that approximate the filtration by minima give solutions of
`SMP_γ`, `SIVP_γ`, `SVP_γ` and `SAP_γ`. -/
@[expose] def MinimaSolve : Prop := ∀ (n : ℕ) (γ : ℝ) (B : RatMatrix n n) (v : Fin n → QVec n),
  1 ≤ γ → HasIndependentColumns B → (MinimaFiltration n γ).IsSolution B v →
    (∀ σ : Equiv.Perm (Fin n), (Monotone fun i => ‖toSpace (v (σ i))‖) →
    (SMP n γ).IsSolution B (v ∘ σ) ∧ (SIVP n γ).IsSolution B (v ∘ σ) ∧
      ∀ i, i.1 = 0 → (SVP n γ).IsSolution B (v (σ i))) ∧
  ∀ S, (SAP n γ).IsInstance (B, S) → let W := Submodule.span ℝ (toSpace '' {u | u ∈ S})
    (∃ i, toSpace (v i) ∉ W) ∧
      ∀ i, toSpace (v i) ∉ W → (∀ j, toSpace (v j) ∉ W → ‖toSpace (v i)‖ ≤ ‖toSpace (v j)‖) →
      (SAP n γ).IsSolution (B, S) (v i)

open Euclid in
/-- No assumption (the reverse Minkowski theorem [RS24] is proved). After Theorem A, and P02 Remark 3.11. The largest
sublattices `L^[μ]` with `η_det ≤ μ` form the canonical filtration, which agrees with the smoothing filtration up to the
factors `1 + ε` and `10 (ln n + 2) + η_ε(ℤ)` in the scale. -/
@[expose] def AgreesWithCanonical : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : Submodule ℤ F),
    IsDiscreteLattice L →
    ∃ largest : ℝ → Submodule ℤ F,
      (∀ μ > 0, IsGreatest {Λ | Λ ≤ L ∧ determinantSmoothing Λ ≤ μ} (largest μ)) ∧
      (∃ Y k, IsCanonical L Y k ∧ largest '' Set.Ioi 0 = Y '' Set.Iic k) ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ s > 0, smoothTerm ε L s ≤ largest ((1 + ε) * s) ∧
        largest s ≤ smoothTerm ε L ((10 * (log (latticeRank L) + 2) + integerSmoothing ε) * s)

/-- No assumption. After Theorem A: the case `L' = ℤ x`. -/
@[expose] def CoversLine : Prop := ∀ (n : ℕ) (B : RatMatrix n n) (c ε : ℝ) (v : Fin n → QVec n),
  0 < ε → Covers B c ε v → ∀ x ∈ latticeOf B,
    x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (c * integerSmoothing ε * ‖x‖)

/-- No assumption. After Theorem A: only a lower bound `2^(-j₀)` for the success probability `p` is known. -/
@[expose] def UnknownSuccess (C : ℕ) (P₁ P₂ : PolyOracleProgram) : Prop :=
  (∀ (n m q bsq j₀ : ℕ) [NeZero q] (𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ),
    let p := 𝒪.success (SIS n m q √bsq) (uniformLaw _)
    2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ bsq → C * √bsq * √(n * logb 2 n) ≤ q → 2⁻¹ ^ j₀ ≤ p →
    FindsMinima P₁ (m + 2 ^ j₀) (n, m, q, bsq, j₀) 𝒪 n (2 * C * √bsq * √(n * logb 2 (n * m / p))) (2⁻¹ ^ n)
      (fun B v => Covers B (2 * C * √bsq * √n) ((p / (n * m)) ^ (2 * C)) v) ∧
    FindsClosest P₂ (m + 2 ^ j₀ + ⌈√bsq⌉₊) (n, m, q, bsq, j₀) 𝒪 (n - 1)
      (2 * C * √bsq * √(n * logb 2 (n * m * √bsq / p))) (2⁻¹ ^ n)) ∧
  ExecutesUnknown C P₁ P₂

/-- No assumption. After Theorem A: `CVP` from part (a) and [DH11], in time polynomial in the length of the input, `m`
and `1/δ`; `e` holds the program of [DH11]. -/
@[expose] def ClosestFromMinima (C : ℕ) (P : PolyOracleProgram) (e : Five.Bounds) : Prop :=
  (∀ (n m q bsq : ℕ) [NeZero q] (δ : ℚ) (𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ),
    2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ bsq →
    0 < δ → δ ≤ 1 → C * √bsq * √(n * logb 2 n) ≤ q → δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _) →
    FindsClosest P (m + ⌈1 / δ⌉₊) (n, m, q, bsq, δ) 𝒪 (n - 1) ((C * √bsq * √(n * logb 2 (n * m / δ))) ^ 2 * √n)
      (n * 2⁻¹ ^ (n + 1))) ∧
  ExecutesFromMinima C P e

/-- No assumption. After Corollary 9.1: for `γ, 1/δ ≤ n^c` there are `m = O(n log n)` and `q ≤ poly(n)` that satisfy the
hypotheses, and the factor is `O(γ n log n)`. -/
@[expose] def ClassParameters : Prop :=
  ∀ C c : ℕ, ∃ K : ℕ, ∀ (n : ℕ) (γ δ : ℚ), 2 ≤ n → 1 ≤ γ → γ ≤ n ^ c → 0 < δ → δ ≤ 1 → 1 / δ ≤ n ^ c →
  ∃ m q, ClassNumbers n m q γ δ ∧ C * γ * √(m * n * logb 2 n) ≤ q ∧ m ≤ K * n * logb 2 n ∧ q ≤ n ^ K ∧
    C * γ * √(m * n * logb 2 (n * m * γ / δ)) ≤ K * γ * n * logb 2 n

/-- No assumption. After Theorem 10.2: an oracle for `MSIS_(d,m,q,β)` yields one for `MSIS_(d',m,q,β)`, `d' ≤ d`. -/
@[expose] def FewerRows : Prop := ∀ (N d' e m q : ℕ) [NeZero q] (β : ℝ)
  (𝒪 : RandomFunction (Fin m → Fin (d' + e) → Fin N → ZMod q) fun _ => Fin m → Fin N → ℤ),
  𝒪.success (ModuleSIS N (d' + e) m q β) (uniformLaw _) ≤ RandomFunction.success
    (fun a => (uniformLaw (Fin m → Fin e → Fin N → ZMod q)).bind fun w => 𝒪 fun i => Fin.append (a i) (w i))
      (ModuleSIS N d' m q β)
      (uniformLaw _)

/-- No assumption. After Theorem 10.2: an oracle for `MSIS_(d,m,q,β)` serves for module lattices of rank `d' ≤ d`,
`d = d' + e`. -/
@[expose] def ModulesOfLowerRank (C : ℕ) (P : PolyOracleProgram) : Prop :=
  (∀ (a d' e m q bsq : ℕ) [NeZero q] (δ : ℚ)
    (𝒪 : RandomFunction (Fin m → Fin (d' + e) → Fin (2 ^ a) → ZMod q) fun _ => Fin m → Fin (2 ^ a) → ℤ),
    let n := 2 ^ a * d'
    2 ≤ n → 1 ≤ m → IsPrimePow q → 1 ≤ bsq → 0 < δ → δ ≤ 1 → C * √bsq * √(n * logb 2 n) ≤ q →
    δ ≤ 𝒪.success (ModuleSIS (2 ^ a) (d' + e) m q √bsq) (uniformLaw _) →
    FindsMinima P (m + e + ⌈1 / δ⌉₊) (2 ^ a, d', e, m, q, bsq, δ) 𝒪 n (C * √bsq * √(n * logb 2 (n * m / δ))) (2⁻¹ ^ n)
      (fun B v => Covers B (C * √bsq * √n) ((δ / (n * m)) ^ C) v) (IsModuleLattice (2 ^ a))) ∧
  ExecutesLowerRank C P

/-- No assumption. After Theorem 11.1: for `q ≤ β`, `q` times a standard basis vector is a solution. -/
@[expose] def TrivialSIS : Prop := ∀ (n m q : ℕ) (β : ℝ) (A : SisInst n m q) (j : Fin m), 1 ≤ q → q ≤ β →
  (SIS n m q β).IsSolution A (Pi.single j q)

/-- No assumption. After Corollary 11.2: `q = Θ(√(n log n))`, collisions exist, and the factor is `O(n log n)`. -/
@[expose] def AjtaiParameters : Prop := (∀ n : ℕ, ∃ q, IsLeast {q : ℕ | 2 ≤ q ∧ 2 * ⌈2 * n * logb 2 q⌉₊ ≤ q ^ 2} q) ∧
  ∀ n q m : ℕ, 2 ≤ n → IsLeast {q : ℕ | 2 ≤ q ∧ 2 * ⌈2 * n * logb 2 q⌉₊ ≤ q ^ 2} q →
  m = ⌈2 * n * logb 2 q⌉₊ → √(2 * n * logb 2 n) ≤ q ∧ q ≤ 6 * √(n * logb 2 n) ∧ 2 ≤ m ∧ m < q ^ 2 ∧
    (∀ A : SisInst n m q, ∃ x, (Collision n m q).IsSolution A x) ∧ ∀ (c : ℕ) (δ : ℝ), 0 < δ → 1 / δ ≤ n ^ c →
      √(n * m * logb 2 (n * m / δ) / (1 - m / q ^ 2)) ≤ 6 * √(c + 8) * (n * logb 2 n)

/-! ## Remark 10.3

For ranks `d, m ≤ (lg N + 2)^c` both problems of Theorem 10.2 are solved in quasi-polynomial quantum time
`2^((lg N + 2)^e) b^C`, where `b` is the length of the input and `N = 2^a`. -/

/-- Given the Gram matrix of the basis `B` and the matrix of `x` in this basis, `P` finds, with zero error, the
coordinates of vectors that solve SMP and SIVP within `11 n`; the first one solves SVP. -/
@[expose] def ModuleMinima (P : Prog Empty Empty) (C c e : ℕ) : Prop :=
  ∀ (a d κ : ℕ) (B : RatMatrix (d * 2 ^ a) (d * 2 ^ a)), let n := d * 2 ^ a
    1 ≤ d → d ≤ (a + 2) ^ c → 1 ≤ κ → HasIndependentColumns B → IsModuleLattice (2 ^ a) B →
    SolvesWithin P κ (Bᵀ * B, B⁻¹ * xMatrix (2 ^ a) n * B)
      (2 ^ (a + 2) ^ e * (64 * κ) ^ C) fun y : List (Fin n → ℤ) =>
      ∃ z : Fin n → Fin n → ℤ, y = .ofFn z ∧ let v i := B *ᵥ fun j => (z i j : ℚ)
        (SMP n (11 * n)).IsSolution B v ∧ (SIVP n (11 * n)).IsSolution B v ∧
          ∀ i, i.1 = 0 → (SVP n (11 * n)).IsSolution B (v i)

/-- For `d < m`, `P` solves every instance of `MSIS_(d,m,q,β)` with `β ≥ 11 N m q^(d/m)`, with zero error. The input is
written as in `QL.ModuleSIS`; `T₀` bounds steps and qubits. -/
@[expose] def ModuleSolutions (P : Prog Empty Empty) (T₀ : ℕ → ℕ → ℕ → ℕ → ℕ) (C c e : ℕ) : Prop :=
  ∀ a κ d m T : ℕ, 1 ≤ κ → 1 ≤ d → d < m → m ≤ (a + 2) ^ c → T₀ (2 ^ a) κ d m ≤ T →
    T₀ (2 ^ a) κ d m ≤ 2 ^ (a + 2) ^ e * (matrixBits κ 1 1 + matrixBits κ (d * m) (2 ^ a)) ^ C ∧
    HaltsWithin P [2 ^ a, κ, d, m] (T₀ (2 ^ a) κ d m) T ∧
    ∀ (x : SISWord κ d m (2 ^ a)) (q : ℕ) (β : ℝ), x.1.mat 0 0 = q → 2 ≤ q →
      11 * 2 ^ a * m * (q : ℝ) ^ (d / m : ℝ) ≤ β →
      QL.Finds P [2 ^ a, κ, d, m] T x.words fun y : MatrixInMemory (κ + m * 2 ^ a) m (2 ^ a) =>
        (ModuleSIS (2 ^ a) d m q β).IsSolution (fun i k j => x.2.mat (finProdFinEquiv (k, i)) j) y.mat

/-- For `d ≥ m` the bound exceeds `q`, and `q` times a standard basis vector is a solution. -/
@[expose] def ManyRows : Prop := ∀ (a d m q : ℕ) (β : ℝ) (A) (i : Fin m) (j : Fin (2 ^ a)), m ≤ d → 1 ≤ q →
  11 * 2 ^ a * m * (q : ℝ) ^ (d / m : ℝ) ≤ β → (ModuleSIS (2 ^ a) d m q β).IsSolution A (Pi.single i (Pi.single j q))

/-- No assumption. P02 Remark 10.3. The programs are those of Theorems B (b) and D (a) of paper 1. -/
@[expose] def SmallRanks (P P' : Prog Empty Empty) (T₀ : ℕ → ℕ → ℕ → ℕ → ℕ) (C C' : ℕ) : Prop :=
  (∀ c, ∃ e, ModuleMinima P C c e ∧ ModuleSolutions P' T₀ C' c e) ∧ ManyRows

end QL.P02.End
