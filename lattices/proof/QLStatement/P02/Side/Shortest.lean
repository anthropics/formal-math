/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.EndsThree
public import QLStatement.P02.PartOne
public import QLStatement.P02.PartTwo
public import QLStatement.P02.Text.Shortest

/-! TRUSTED. Paper 2: the reductions from search problems that the abstract, the overview and the running text name.
But for `RaisedDimension`, the output of a program is the solution itself. -/

public section

namespace QL.P02.End

open Common Real

section
variable {α I J : Type} {O : I → Type} {O' : J → Type} [Enc α] [Enc I] [Enc J] [∀ x, Enc (O x)] [∀ x, Enc (O' x)]

/-- Given `a` and the oracle `𝒪`, `P` solves `A` with probability at least `1 - e`, in time polynomial in the length of
the input and in `u`, which it is not told. -/
@[expose] def SolvesBy (P : PolyOracleProgram) (u : ℕ) (a : α) (𝒪 : RandomFunction J O') (A : Search I O)
    (e : ℝ) : Prop :=
  P.Untold ∧ ∀ x, A.IsInstance x → P.Runs u (a, x) 𝒪.spec ⊤ ⊤ fun μ => 1 - e ≤ A.wins x μ

end

/-! ## Part 1 -/

/-- No assumption. P02 abstract, after Definition 1.2: `SVP` (`P₁`), `SMP` and `SIVP` (`P₂`), and `SAP` (`P₃`) reduce to
SIS with the hypotheses and the factor of Theorem A (a); `bsq` is `β²`. -/
@[expose] def SearchFromSis (C : ℕ) (P₁ P₂ P₃ : PolyOracleProgram) : Prop := ∃ (_ : Reals) (_ : Draw.Reals),
  ∀ (n m q bsq : ℕ) [NeZero q] (δ : ℚ), 2 ≤ n → 1 ≤ m → 1 ≤ bsq → 0 < δ → δ ≤ 1 → C * √bsq * √(n * logb 2 n) ≤ q →
    let γ := C * √bsq * √(n * logb 2 (n * m / δ))
    let u := m + ⌈1 / δ⌉₊
    let a := (n, m, q, bsq, δ)
    (∀ 𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ, δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _) →
      SolvesBy P₁ u a 𝒪 (SVP n γ) (2⁻¹ ^ n) ∧ SolvesBy P₂ u a 𝒪 (SMP n γ) (2⁻¹ ^ n) ∧
        SolvesBy P₂ u a 𝒪 (SIVP n γ) (2⁻¹ ^ n) ∧ SolvesBy P₃ u a 𝒪 (SAP n γ) (2⁻¹ ^ n)) ∧
    (∀ B, HasIndependentColumns B → P₁.Executes u (a, B) (fun _ => sisBd m bsq) (svpText n m q bsq δ B) ∧
      P₂.Executes u (a, B) (fun _ => sisBd m bsq) (smpText n m q bsq δ B)) ∧
    ∀ x, (SAP n γ).IsInstance x → P₃.Executes u (a, x) (fun _ => sisBd m bsq) (sapText n m q bsq δ x)

/-- No assumption. P02 Section 9, before Corollary 9.1, with its hypotheses: worst-case `SVP` reduces to `SVP_γ` on the
lattices `Λ^⊥(𝐀)` (any oracle as in part (b)). In `QL/Named`, `P` is the first program of `SearchFromSis`. -/
@[expose] def SvpFromPerp (C : ℕ) (P : PolyOracleProgram) : Prop :=
  ∀ (n m q : ℕ) [NeZero q] (γ δ : ℚ) (𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ), ClassNumbers n m q γ δ →
    C * γ * √(m * n * logb 2 n) ≤ q → δ ≤ 𝒪.success (ShortInKernel n m q γ) (uniformLaw _) →
    SolvesBy P (m + ⌈1 / δ⌉₊) (n, m, q, ⌊9 * γ ^ 2 * m⌋₊, δ) 𝒪
      (SVP n (C * γ * √(m * n * logb 2 (n * m * γ / δ)))) (2⁻¹ ^ n)

/-- For `γ, 1/δ ≤ n^c` there are `m = O(n log n)` and `q ≤ poly(n)` as in Corollary 9.1 such that
`Φ n m q γ δ β² f` holds with `β² = ⌊9 γ² m⌋`, `β ≤ poly(n)` and a factor `f = O(γ n log n)`. -/
@[expose] def Suitable (Φ : ∀ (_ _ q : ℕ) [NeZero q], ℚ → ℚ → ℕ → ℝ → Prop) : Prop :=
  ∀ c : ℕ, ∃ K : ℕ, ∀ (n : ℕ) (γ δ : ℚ), 2 ≤ n → 1 ≤ γ → γ ≤ n ^ c → 0 < δ → δ ≤ 1 → 1 / δ ≤ n ^ c →
    ∃ (m q : ℕ) (_ : NeZero q), ClassNumbers n m q γ δ ∧ m ≤ K * n * logb 2 n ∧ q ≤ n ^ K ∧
      √⌊9 * γ ^ 2 * m⌋₊ ≤ n ^ K ∧ Φ n m q γ δ ⌊9 * γ ^ 2 * m⌋₊ (K * γ * n * logb 2 n)

/-- With each solver for `A`, the program `P` is an oracle for SIS with success probability at least `1/2`. -/
@[expose] def GivesSis {I V : Type} [Enc I] [Enc V] (P : PolyOracleProgram) (A : Search I fun _ => V) (n m q : ℕ)
    [NeZero q] (γ : ℚ) (bsq : ℕ) : Prop :=
  A.ForSolvers (2 / 3) fun 𝒪 => ∃ 𝒪' : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ,
    (∀ x, P.Runs 0 (γ, x) 𝒪.spec ⊤ m (· = 𝒪' x)) ∧ 1 / 2 ≤ 𝒪'.success (SIS n m q √bsq) (uniformLaw _)

/-- No assumption. P02, after Corollary 9.1; also Section 1.2 and Overview, «Further results»: average-case SIS is
equivalent to the five worst-case problems. In `QL/Named`, the programs `P` are those of `SearchFromSis` and Theorem A
(b), the programs `W` those of Corollary 9.1 (c). -/
@[expose] def Equivalent (P : Fin 4 → PolyOracleProgram) (W : Fin 5 → PolyOracleProgram) : Prop :=
  Suitable fun n m q _ γ δ bsq factor =>
  let u := m + ⌈1 / δ⌉₊
  let a := (n, m, q, bsq, δ)
  (∀ 𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ, δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _) →
    SolvesBy (P 0) u a 𝒪 (SVP n factor) (2⁻¹ ^ n) ∧ SolvesBy (P 1) u a 𝒪 (SIVP n factor) (2⁻¹ ^ n) ∧
      SolvesBy (P 1) u a 𝒪 (SMP n factor) (2⁻¹ ^ n) ∧ SolvesBy (P 2) u a 𝒪 (SAP n factor) (2⁻¹ ^ n) ∧
      SolvesBy (P 3) (u + ⌈√bsq⌉₊) a 𝒪 (CVP (n - 1) factor) (2⁻¹ ^ n)) ∧
  GivesSis (W 0) (SVP m γ) n m q γ bsq ∧ GivesSis (W 1) (SIVP m γ) n m q γ bsq ∧ GivesSis (W 2) (SMP m γ) n m q γ bsq ∧
    GivesSis (W 3) (SAP m γ) n m q γ bsq ∧ GivesSis (W 4) (CVP m γ) n m q γ bsq

/-- No assumption. P02 Overview, «Further results» and Section 9: `SVP` in dimension `n` reduces to `SIVP_γ` in
dimension `O(n log n)` with a factor that is linear in `γ`. The program is given the numbers `m` and `q` of
`Suitable`. -/
@[expose] def SvpFromLarger (P : PolyOracleProgram) : Prop :=
  P.Untold ∧ ∃ (_ : Reals) (_ : Draw.Reals) (_ : ∀ h k, (smithTask h k).Method), Suitable fun n m q _ γ _ _ factor =>
    P.Reduces m (n, m, q, γ) (SVP n factor) (SIVP m γ) (1 - 2⁻¹ ^ n) ∧ ∀ B, HasIndependentColumns B →
      P.Executes m ((n, m, q, γ), B) (solverBd γ) (withBound γ m fun bsq =>
        (svpText n m q bsq (1 / 2) B).via (fun _ => sisBd m bsq) (perpText fun _ => askFirst))

/-- No assumption. P02 Section 12.3, «Reductions that increase the dimension». In `QL/Named`, the programs are those of
Corollary 9.1: `P₁`, `P₂` for a solver for `SIVP_γ`, and `P₁'`, `P₂'` for an oracle as in part (b). They are given the
numbers `m` and `q` of `Suitable`. -/
@[expose] def RaisedDimension (P₁ P₂ P₁' P₂' : PolyOracleProgram) : Prop := Suitable fun n m q _ γ δ _ factor =>
  ((SIVP m γ).ForSolvers (2 / 3) fun 𝒪 => FindsMinima P₁ m (n, m, q, γ) 𝒪 n factor (2⁻¹ ^ n) ∧
    FindsClosest P₂ (m + ⌈γ⌉₊) (n, m, q, γ) 𝒪 (n - 1) factor (2⁻¹ ^ n)) ∧
  ∀ 𝒪 : RandomFunction (SisInst n m q) fun _ => Fin m → ℤ, δ ≤ 𝒪.success (ShortInKernel n m q γ) (uniformLaw _) →
    FindsMinima P₁' (m + ⌈1 / δ⌉₊) (n, m, q, γ, δ) 𝒪 n factor (2⁻¹ ^ n) ∧
      FindsClosest P₂' (m + ⌈1 / δ⌉₊ + ⌈γ⌉₊) (n, m, q, γ, δ) 𝒪 (n - 1) factor (2⁻¹ ^ n)

/-! ## Part 2 -/

open Rand in
/-- No assumption; for `n ≥ n₀`. P02 abstract: `SVP` reduces to Hermite-SVP on random lattices, with the hypotheses and
the factor of Theorem B (c). -/
@[expose] def SvpFromHsvp (n₀ : ℕ) (P : PolyOracleProgram) (C : ℕ) : Prop := ∃ (_ : Draw.Reals) (_ : Logs) (_ : Reals),
  ∀ n ≥ n₀, ∀ g δ : ℚ, 0 < g → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  Finds P ⌈δ⁻¹⌉₊ (g, δ) {𝒪 | δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n)}
    (SVP n (C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) (1 - 2⁻¹ ^ n) ∧
  Follows P ⌈δ⁻¹⌉₊ (g, δ) (leafCount g) (svpHsvp (n := n) g δ)

/-! ## Part 3 -/

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Rounding]

/-- No assumption. P02 abstract: `SVP` reduces to search and decision LWE, with the hypotheses and the number `c` of
Theorem C. -/
@[expose] def SvpFromLwe (Q : QProg) (c : ℕ) : Prop := Picked c <|
  ∀ (n) (I : Lwe) (B : RatMatrix n n) (C : QuantumCircuit G) (f : Form C),
    I.Numbers n → I.Given C f → HasIndependentColumns B →
    Q.Obeys (2⁻¹ ^ (n + 2)) C I.ratio (I, B) (fun _ => shortestOf (I.subP (failure 9 4 n) (scalesOn B))) ∧
      f.access Q I.ratio (I, B)
        (Likely (1 - 2⁻¹ ^ n) ((SVP n (c * n * √(logb 2 (n * I.m * log (2 / I.α) / I.δ)) / I.α)).IsSolution B))

/-- No assumption. P02 abstract and Overview, «Main results»: for `γ ≤ n^a`, `SVP` within `O_a(n^(3/2) √(log n)) γ`
reduces to `GapSVP_γ` in rank `m + 1 = O_a(n)`. The solver is needed on instances of size at most `(m + b₀ + 2)^f`, as
in Corollary 18.2. -/
@[expose] def SvpFromGap (Q : QProg) (f c : ℕ) : Prop := Picked c <| ∀ a : ℕ, ∃ n₀ M₀ M : ℕ, ∀ n : ℕ, 2 ≤ n →
  let m := gapRank a n₀ M₀ n
  m + 1 ≤ M * n ∧ ∀ (γ : ℚ) (B : RatMatrix n n) (C : QuantumCircuit G) (F : Form C), 1 ≤ γ → γ ≤ n ^ a → C.WellFormed →
    (∀ x, (bitsOf x).length ≤ (m + (bitsOf γ).length + 2) ^ f → (GapSVP (m + 1) γ).IsInstance x →
      2 / 3 ≤ (GapSVP (m + 1) γ).wins x (F.test x)) → HasIndependentColumns B →
    Q.Obeys (2⁻¹ ^ (n + 2)) C m ((m, γ), B) (fun _ => shortestOf (gapP m γ B)) ∧
      F.access Q m ((m, γ), B) (Likely (1 - 2⁻¹ ^ n) ((SVP n (M * n ^ (3 / 2 : ℝ) * √(log n) * γ)).IsSolution B))

end QL.P02.End
