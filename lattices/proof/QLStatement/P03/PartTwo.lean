/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.CircuitOracles
public import QLStatement.Base.Tie.Given.Untold
public import QLStatement.P03.Data.Sizes
public import QLStatement.Base.Tie.Given.Made
public import QLStatement.P03.Quick
public import QLStatement.P02.Objects
public import QLStatement.P03.Text.Two.Sis
public import QLStatement.Base.Model.Unreadable

/-! TRUSTED. Paper 3, Sections 14 to 19: algorithms as in Definition 15.2, Theorems B and C; one remark of Section
20. -/

public section

namespace QL.P03

open QL.Common Real Matrix
open Euclid (dual)

/-! ## Classical algorithms with access to an algorithm as in Definition 15.2 -/

/-- `a` is `⌊A⌋`; `none` is `∞`. -/
@[expose] def IsFloor (A : EReal) : Option ℕ → Prop
  | none => A = ⊤
  | some a => (a : ℝ) ≤ A ∧ A < (a + 1 : ℝ)

/-- The constant before the square root in the range of ranks of Theorems 18.6 and B («`4 r_* + 4 ≤ C √nb`»). The print
has one constant `C` for this, for the factors and, in Theorem 18.6, for the exponents; they are kept apart here.
Theorems 18.6 and B and Remark 18.7 take this constant as their last argument `s`; for `s = C` they have the printed
form, which is weaker (`SivpByTransfer.oneConstant`, `SIVPFromLWE.oneConstant`, `AllModuli.oneConstant`). -/
@[expose] def cSlack : ℕ := 160

/-- The number `H₀` of Theorem 18.6. -/
@[expose] noncomputable def hSivp (C : ℕ) (nb : ℕ) (g : ℝ) : ℝ := logb 2 (C * g * √nb ^ 3 * √(log nb))

section

variable (P : PolyOracleProgram) (C : ℕ)

/-- No assumption; rank `n ≥ 2`. P03 Proposition 16.4 -/
@[expose] def MinimaByTransfer : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ g g' : ℚ, 1 ≤ g → 1 ≤ g' → ∀ B : RatMatrix n n, HasIndependentColumns B →
  P.Executes 0 (g, g', B) (transBd g g') (spansByTrans g g' B) ∧ ∀ A H : EReal, (n * (logb 2 g + 2) : ℝ) ≤ A →
    (logb 2 g + 2 : ℝ) ≤ H → ∀ 𝒪 : RandomFunction TransQ TransA, 𝒪.Solves (TransferUpTo g g' A H n) (1 / 2) →
    P.Runs 0 (g, g', B) 𝒪.spec ⊤ (n ^ C : ℕ) fun μ => 1 - 2⁻¹ ^ n ≤ (MinimaFiltration n (C * g * g')).wins B μ

/-- No assumption. P03 Theorem 18.6, for `ξ`. The condition on `A` says `n ≤ ξ (A/H₀ - s √nb)`. The program is given
`nb` in binary; it executes the step `i` of the induction in the proof. -/
@[expose] def SivpByTransfer (e : ℕ) (ξ : ℝ) (s : ℕ := cSlack) : Prop :=
  P.Untold ∧ ∃ (i : ℕ) (_ : SivpMethods), IsLevel ξ i ∧
  ∀ nb : ℕ, 2 ≤ nb → ∀ g g' : ℚ, 1 ≤ g → 1 ≤ g' → ∀ (A H : EReal) (a : Option ℕ), IsFloor A a →
  hSivp C nb g ≤ H → ∀ 𝒪 : RandomFunction TransQ TransA, 𝒪.Solves (TransferUpTo g g' A H nb) (1 / 2) → ∀ n : ℕ,
    1 ≤ n → n ≤ nb → ((n / ξ + s * √nb) * hSivp C nb g : ℝ) ≤ A → ∀ B : RatMatrix n n, HasIndependentColumns B →
      P.Runs nb (nb, g, g', a, B) 𝒪.spec
          (fun x => 1 ≤ x.1 ∧ x.1 ≤ nb ∧ HasIndependentColumns x.2.1 ∧ 0 < x.2.2) (nb ^ e : ℕ)
          (fun μ => 1 - 2⁻¹ ^ n ≤ (SIVP n (C * √(nb * g * g'))).wins B μ) ∧
        P.Executes nb (nb, g, g', a, B) (transBd g g') (sivpText ⟨nb, g, g', a⟩ i n B)

end

/-! ## Quantum reductions that use a given circuit coherently (Theorem B, Sections 16, 18, 20)

Each algorithm appears twice: as a classical program `R` that is not given the circuit and generates templates (the
model of the paper, in which calls are counted), and as a program `P` of the quantum machine that is given the
circuit. A third program `P'`, on the machine too, is tied to `R` by the law of the output only; so is `R₀`, which
generates templates as `R` does but is told `u`. The given circuit and
the templates are over the set `G` of gates (Section 2.1); the statements are proved for every standard set
(`GateSet.Standard`). The other programs are not told the number `u` on which their time depends. -/

variable {G : Type} [Gates G] [Gates.Matrices G]

/-- The programs for the three forms of an algorithm, and the exponent in the bound for the size of the templates and
for the number of words of a query. -/
structure Both : Type 1 where
  R : BitwiseOracleProgram
  P : QRunner
  e : ℕ
  P' : QRunner
  R₀ : PolyOracleProgram
  e₀ : ℕ

/-- The form of which a statement speaks. Each form has its own circuits for the rotations and phase shifts: over `G`
for the templates, over the gates of the machine for the machine; all other methods and the constants are common to
all. The time of the machine may grow with the given circuit, so that the statements say of the methods left open that
they take polynomial time (`QuickSvp`, `LevelMeans.Quick`, `QuickB`). The form `compiled` ties the machine to the
templates: the law of the output of `P'` is within `2^(-bitSize x)` of that of `R`. Its clause on executed steps is
that of `R`; of the steps of `P'` nothing is said. -/
class inductive Form : Type
  | templates
  | machine
  | compiled

variable (G) in
/-- The gates over which the programs of a form write circuits down. The decoder of Lemma 2.4 in Proposition 16.1, whose
gates outside the calls are classical reversible gates, is recorded over the gates of the machine in all forms. -/
@[expose, reducible] noncomputable def Form.gates [Enc G] : [Form] → Alphabet
  | .templates | .compiled => .of G
  | .machine => .of Crypto.Gate

section
variable [φ : Form] [Enc G] {α γ : Type} [Enc α] [Enc γ] (A : Both)

/-- The bound for the size of the templates and for the number of words of a query, for the input `x`. -/
@[expose] def Both.room (u : ℕ) (x : α) : ℕ := (bitSize x + u + 2) ^ A.e

/-- Given `x`, the algorithm calls `V` at most `Q` times in every run, makes a number of further steps that is
polynomial in `u`, the size of `x` and the numbers of input and output qubits of `V`, and its output has the law `μ`. On
the quantum machine it runs in time polynomial in `u` and the sizes of `x` and `V`, and every set of outputs has at
least the probability that `μ` gives it. In the third form `P'` writes the failure as the output `none`, so that `μ` is
the law of its output, and `μ` is near to the law `ν` of the output of `R`. -/
@[expose] def Both.Returns (u : ℕ) (x : α) (V : QuantumCircuit G) (Q : ℝ) (μ : PMF (Option γ)) : Prop :=
  let y := (x, unary V.inputQubits, unary V.outputQubits)
  match φ with
  | .templates => A.R.Coherent u y (A.room u y) V G ⌊Q⌋₊ (A.room u y) (· = μ) ∧
      A.R₀.Coherent u y V ⌊Q⌋₊ ((bitSize y + u + 2) ^ A.e₀) (· = μ) G
  | .machine => ∀ good, A.P.Finds u (x, V) good (μ.prob {o | ∃ z ∈ o, good z})
  | .compiled => (∀ good, A.P'.Finds u (x, V) good (μ.prob {o | good o})) ∧ ∃ ν,
      A.R.Coherent u y (A.room u y) V G ⌊Q⌋₊ (A.room u y) (· = ν) ∧ μ.totalVariation ν ≤ 2⁻¹ ^ bitSize x

/-- The program follows the printed algorithm `T`; on the machine words within `2^(-bitSize x)` replace the gates of
`V`. -/
@[expose] def Both.Follows (u : ℕ) (x : α) (V : QuantumCircuit G) (T : Printed (Option γ)) : Prop :=
  match φ with
  | .templates | .compiled =>
    let y := (x, unary V.inputQubits, unary V.outputQubits); A.R.Follows y (A.room u y) V G T
  | .machine => A.P.FollowsOver (2⁻¹ ^ bitSize x) V u (x, V) T

/-- The same as `Both.Returns`, with a law that satisfies `Φ`. -/
@[expose] def Both.Uses (u : ℕ) (x : α) (V : QuantumCircuit G) (Q : ℝ) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∃ μ, Φ μ ∧ A.Returns u x V Q μ

/-- The same for all instances of a problem, with success probability `p`. -/
@[expose] def Both.Solves {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (u : ℕ) (a : α)
    (V : QuantumCircuit G) (Q : ℝ) (S : Search I O) (p : ℝ) : Prop :=
  ∀ x, S.IsInstance x → A.Uses u (a, x) V Q fun μ => p ≤ S.wins x μ

/-- Given `x`, the algorithm calls `V` at most `Q` times in every run and makes a number of further steps that is
polynomial in the size of `x` alone. Here `V` serves for instances of size at most `b`: its first `b` input qubits and
its first `o` output qubits, those that are read, are regarded as its input and output registers. On the quantum machine
it runs in time polynomial in the sizes of `x` and `V`. The law `μ`, as in the three cases of `Both.Returns`, satisfies
`Φ`. -/
@[expose] def Both.UsesUpTo (x : α) (V : QuantumCircuit G) (b o : ℕ) (Q : ℝ) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∃ μ, Φ μ ∧ match φ with
  | .templates => A.R.Coherent (1 : ℕ) x (A.room 1 x) (V.resize b o) G ⌊Q⌋₊
      (A.room 1 x) (· = μ)
  | .machine => ∀ good, A.P.Finds 1 (x, V) good (μ.prob {o | ∃ z ∈ o, good z})
  | .compiled => (∀ good, A.P'.Finds 1 (x, V) good (μ.prob {o | good o})) ∧ ∃ ν,
      A.R.Coherent (1 : ℕ) x (A.room 1 x) (V.resize b o) G ⌊Q⌋₊ (A.room 1 x) (· = ν) ∧
        μ.totalVariation ν ≤ 2⁻¹ ^ bitSize x

/-- In this format the program follows the printed algorithm `T`. -/
@[expose] def Both.FollowsUpTo (x : α) (V : QuantumCircuit G) (b o : ℕ) (T : Printed (Option γ)) : Prop :=
  match φ with
  | .templates | .compiled => A.R.Follows x (A.room 1 x) (V.resize b o) G T
  | .machine => A.P.FollowsOver (2⁻¹ ^ bitSize x) (V.resize b o) 1 (x, V) T

end

/-- `V` is a `δ`-solver or a `δ`-distinguisher for `LWE_(k,m,q,α)` without quantum advice. -/
@[expose] def LweArgs.Broken (a : LweArgs) (V : QuantumCircuit G) : Prop := ∃ _ : NeZero a.q, V.WellFormed ∧
  bif a.solver then a.δ ≤ V.solver.finds (uniformLaw _) (lweTorusAt (k := a.k) a.m a.q a.p a.α)
  else a.δ ≤ |V.decider.signedAdvantage (lweTorus a.k a.m a.q a.p a.α) (uniformLaw _)|

/-- `k, m ≥ 1`, `q ≥ 2`, `α ∈ (0, 1)`, `δ ∈ (0, 1]`. -/
@[expose] def LweArgs.Valid (a : LweArgs) : Prop := 1 ≤ a.k ∧ 1 ≤ a.m ∧ 2 ≤ a.q ∧ 0 < a.α ∧ a.α < 1 ∧ 0 < a.δ ∧ a.δ ≤ 1

/-- `ℓ_δ = ln (n m/δ)` -/
@[expose] noncomputable def LweArgs.ell (a : LweArgs) (n : ℕ) : ℝ := log (n * a.m / a.δ)

/-- The time is polynomial in `n`, `m` and `1/δ`. -/
@[expose] def LweArgs.scale (a : LweArgs) (n : ℕ) : ℕ := n + a.m + ⌈1 / a.δ⌉₊

section
variable (G) [Enc G]

/-! ### Section 16 -/

/-- No assumption; rank `n ≥ 16`. P03 Proposition 16.1; `T = 2^t`. -/
@[expose] def TransferFromSVP (C : ℕ) (A : Both) : Prop :=
  ∃ (_ : Means) (_ : P02.Prep.Series) (_ : Draw.Reals), QuickSvp ∧ ∀ _ : Form, WithCircuits (Form.gates G) <|
  ∀ (n j : ℕ) (γ T : ℚ) (B : RatMatrix n n) (V : QuantumCircuit G), 16 ≤ n → 1 ≤ γ → HasIndependentColumns B → 0 < T →
    1 ≤ j → j ≤ n → let b := bitSize (B, T, γ) ^ C
    SolvesUpTo V (SVP (n + 1) γ) b → A.FollowsUpTo (γ, B, T, j) V b (C * b ^ 3) (Svp.printed γ T B j) ∧
      A.UsesUpTo (γ, B, T, j) V b (C * b ^ 3) (C * j) fun μ : PMF (Option ((Fin j → RatVector n) ⊕ RatVector n)) =>
      1 / 2 ≤ μ.prob {o | ∃ y ∈ o, y.elim (fun v => LinearIndependent ℚ v ∧
        ∀ i, toSpace (v i) ∈ latticeOf B ∧ ‖toSpace (v i)‖ ≤ C * n * γ * T) fun y =>
          toSpace y ∈ dual (latticeOf B) ∧ y ≠ 0 ∧ ‖toSpace y‖ ≤ 1 / T}

/-- With a distinguisher `V`, the algorithm is an algorithm as in Definition 15.2 in every rank up to `n̄` with the
bounds `A`, `H`, and it halts and follows `T`, also on inputs that exceed the bounds. -/
@[expose]
def TransfersWithin [Form] (C e : ℕ) (Alg : Both) (a : LweArgs) (nb : ℕ) (A H : ℝ)
    (T : ∀ x, Printed (Option (TransA x))) : Prop := ∀ V : QuantumCircuit G, a.solver = false → a.Broken V →
  let task := TransferUpTo (C * nb * √(a.ell nb) / a.α) (C * √(nb * a.ell nb)) A H nb
  Alg.Solves (a.scale nb) (a, nb) V ((nb * a.m / a.δ) ^ e) task (1 / 2) ∧
    ∀ x : TransQ, 1 ≤ x.1 → x.1 ≤ nb → HasIndependentColumns x.2.1 → 0 < x.2.2 →
      Alg.Uses (γ := TransA x) (a.scale nb) ((a, nb), x) V ((nb * a.m / a.δ) ^ e) ⊤ ∧
        Alg.Follows (a.scale nb) ((a, nb), x) V (T x)

/-- No assumption; `q = 2^l`, `n₀ ≤ n̄ < k l`. P03 Theorem 16.3. -/
@[expose] def TransferFromLWE (n₀ C e : ℕ) (A : Both) : Prop :=
  ∃ _ : LevelMeans, LevelMeans.Quick ∧ ∀ _ : Form, WithCircuits (Form.gates G) <|
  ∀ (a : LweArgs) (l nb : ℕ), a.Valid → a.q = 2 ^ l → n₀ ≤ nb → nb < a.k * l →
    TransfersWithin G C e A a nb (a.k * l - nb) l fun x => (a.lv nb).forPowers a.k a.p a.q x l

/-- No assumption; `q = 2^l`, rank `n ≥ n₀`. P03 Proposition 16.5. -/
@[expose] def MinimaFromLWE (n₀ C e : ℕ) (A : Both) : Prop :=
  ∃ (_ : LevelMeans) (C₁ : ℕ), LevelMeans.Quick ∧ C₁ ∈ Set.Icc 1 C ∧ ∀ _ : Form, WithCircuits (Form.gates G) <|
  ∀ (a : LweArgs) (l n : ℕ) (V : QuantumCircuit G), a.Valid → a.q = 2 ^ l → n₀ ≤ n → C * n * √(a.ell n) ≤ a.α * a.q →
    n * logb 2 (C * n * √(a.ell n) / a.α) ≤ a.k * l → a.Broken V →
    A.Solves (a.scale n) a V ((n * a.m / a.δ) ^ e) (MinimaFiltration n (C * n ^ (3 / 2 : ℝ) * a.ell n / a.α))
      (1 - 2⁻¹ ^ n) ∧ ∀ B, HasIndependentColumns B → A.Follows (a.scale n) (a, B) V (a.minima C₁ n B)

/-- No assumption; range as in `MinimaFromLWE`. P03 Section 14, the form of Proposition 16.5 for search SVP. -/
@[expose] def SVPFromLWE (n₀ C e : ℕ) (A : Both) : Prop :=
  ∃ (_ : LevelMeans) (C₁ : ℕ), LevelMeans.Quick ∧ C₁ ∈ Set.Icc 1 C ∧ ∀ _ : Form, WithCircuits (Form.gates G) <|
  ∀ (a : LweArgs) (l n : ℕ) (V : QuantumCircuit G), a.Valid → a.q = 2 ^ l → n₀ ≤ n → C * n * √(a.ell n) ≤ a.α * a.q →
    n * logb 2 (C * n * √(a.ell n) / a.α) ≤ a.k * l → a.Broken V →
    A.Solves (a.scale n) a V ((n * a.m / a.δ) ^ e) (SVP n (C * n ^ (3 / 2 : ℝ) * a.ell n / a.α)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → A.Follows (a.scale n) (a, B) V
        ((a.minima C₁ n B).within fun t => t.bind fun o => .pure (o.bind fun v => shortest (.ofFn v)))

/-! ### Theorem B and Section 18 -/

/-- `Q = C n^(5/2) √(ℓ_δ ln n)` -/
@[expose] noncomputable def LweArgs.bigQ (a : LweArgs) (C : ℝ) (n : ℕ) : ℝ := C * n ^ (5 / 2 : ℝ) * √(a.ell n * log n)

/-- `γ = C n^(5/4) √ℓ_δ α^(-1/2)` -/
@[expose] noncomputable def LweArgs.factor (a : LweArgs) (C : ℝ) (n : ℕ) : ℝ :=
  C * n ^ (5 / 4 : ℝ) * √(a.ell n) * a.α ^ (-1 / 2 : ℝ)

/-- The hypotheses of Theorem B. -/
@[expose] def LweArgs.InRange (a : LweArgs) (ξ C : ℝ) (n : ℕ) (s : ℕ := cSlack) : Prop := a.Valid ∧ 2 ≤ n ∧
  ∃ l : ℕ, a.q = 2 ^ l ∧ a.bigQ C n ≤ a.α * a.q ∧ n ≤ ξ * (a.k * l / logb 2 (a.bigQ C n / a.α) - s * √n)

/-- The hypotheses in Remark 18.7. -/
@[expose] def LweArgs.InRange' (a : LweArgs) (ξ C : ℝ) (n : ℕ) (s : ℕ := cSlack) : Prop := a.Valid ∧ 2 ≤ n ∧
  n * a.bigQ C n ≤ a.α * a.q ∧ n ≤ ξ * (a.k * logb 2 (a.q / n) / logb 2 (a.bigQ C n / a.α) - s * √n)

/-- No assumption; range `InRange ξ C`. P03 Theorem B, with a bound for the number of calls. -/
@[expose] def SIVPFromLWE (ξ : ℝ) (C e : ℕ) (A : Both) (s : ℕ := cSlack) : Prop :=
  ∃ (_ : SivpMethods) (_ : LevelMeans) (C₁ i : ℕ), QuickB ∧ C₁ ∈ Set.Icc 1 C ∧ IsLevel ξ i ∧
  ∀ _ : Form, WithCircuits (Form.gates G) <|
  ∀ (a : LweArgs) (n : ℕ) (V : QuantumCircuit G), a.InRange ξ C n s → a.Broken V →
    A.Solves (a.scale n) a V ((n * a.m / a.δ) ^ e) (SIVP n (a.factor C n)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → A.Follows (a.scale n) (a, B) V (thmB nLv C₁ i a n B)

/-- No assumption. P03 Remark 18.7: Theorems 16.3 and B for all moduli. -/
@[expose] def AllModuli (ξ : ℝ) (n₀ C₀ C e : ℕ) (A A' : Both) (s : ℕ := cSlack) : Prop :=
  ∃ (_ : SivpMethods) (_ : LevelMeans) (i : ℕ), QuickB ∧ IsLevel ξ i ∧
  ∀ _ : Form, WithCircuits (Form.gates G) <|
  (∀ (a : LweArgs) (nb : ℕ), a.Valid → n₀ ≤ nb → nb < a.q →
    TransfersWithin G C₀ e A a nb (a.k * logb 2 (a.q / nb)) (logb 2 (a.q / nb)) ((a.lv nb).forModuli a.k a.p a.q)) ∧
  ∀ (a : LweArgs) (n : ℕ) (V : QuantumCircuit G), a.InRange' ξ C n s → a.Broken V →
    A'.Solves (a.scale n) a V ((n * a.m / a.δ) ^ e) (SIVP n (a.factor C n)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → A'.Follows (a.scale n) (a, B) V (thmB' n₀ C₀ i a n B)

/-- No assumption; rank `n ≥ C`. P03 Corollary 18.9. -/
@[expose] def SIVPFromSVP (C : ℕ) (A : Both) : Prop :=
  ∃ (C₁ : ℕ) (_ : Means) (_ : P02.Prep.Series) (_ : Draw.Reals) (_ : P02.Rand.Logs),
  (QuickSvp ∧ P02.Rand.Logs.Quick) ∧ C₁ ∈ Set.Icc 1 C ∧ ∀ _ : Form, WithCircuits (Form.gates G) <|
  ∀ (n : ℕ) (γ : ℚ) (V : QuantumCircuit G), C ≤ n → 1 ≤ γ → let b := (n + bitSize γ) ^ C
    SolvesUpTo V (SVP (n + 1) γ) b → ∀ B, HasIndependentColumns B → A.UsesUpTo (γ, B) V b (C * b ^ 3) (C * n ^ 2)
      (fun μ => 1 - 2⁻¹ ^ n ≤ (SIVP n (C * n * √γ)).wins B μ) ∧
        A.FollowsUpTo (γ, B) V b (C * b ^ 3) (sivpBySolver γ (fun Θ T => Svp.printed γ T Θ 1) C₁ B)

end

/-- The hypotheses of Corollary 18.10. -/
@[expose]
def SolvesSIS (k m q : ℕ) (β : ℝ) (α δ : ℚ) (V : QuantumCircuit G) : Prop :=
  1 ≤ k ∧ 1 ≤ m ∧ 2 ≤ q ∧ 1 ≤ β ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 / (5 * β) ≤ α ∧ α ≤ 1 / (4 * β) ∧ V.WellFormed ∧ ∃ _ : NeZero q,
    δ ≤ V.solver.success (SIS k m q β) (uniformLaw _)

/-- The distinguisher of Corollary 18.10 reads `⌈lg (25 m/α)⌉` digits. -/
@[expose] def sisArgs (C₀ k m q : ℕ) (α δ : ℚ) : LweArgs := ⟨k, m, q, sisDigits m α, α, δ / C₀, false⟩

variable (G) in
/-- No assumption. P03 Corollary 18.10 (a): `M` computes the distinguisher, a circuit with one output qubit whose answer
has the law `sisLaw`. It is a template with one call, written out, that carries out the circuit of the proof and depends
on the given circuit only through the lengths of its registers. -/
@[expose] def DistinguisherFromSIS [Enc G] (C₀ C : ℕ) (M : Crypto.Prog Empty Empty) : Prop :=
  ∃ (D : ℕ → ℕ → ℕ → ℚ → QuantumCircuit G → QuantumCircuit G) (S : ℕ → ℕ → ℕ → ℚ → ℕ → ℕ → Template G),
    FPBy M C (fun z : ℕ × ℕ × ℕ × ℚ × QuantumCircuit G => (z.1, unary z.2.1, z.2.2))
      (fun z => D z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∧
    ∀ k m q β α δ V, SolvesSIS k m q β α δ V → (D k m q α V).outputQubits = 1 ∧
      (sisArgs C₀ k m q α δ).Broken (D k m q α V) ∧
      (∀ y : Samples (ZMod q) (ZMod (2 ^ sisDigits m α)) m k,
        (D k m q α V).decider y = (sisLaw V.solver α y).map some) ∧
      let S := S k m q α V.inputQubits V.outputQubits
      S.WellFormed V.inputQubits V.outputQubits ∧ (∃ Z, Copied S V (D k m q α V) Z) ∧ S.calls ≤ 1 ∧
        S.Builds V (sisTest k m q (sisDigits m α) α) (D k m q α V).inputQubits 1

variable (G) in
/-- No assumption. P03 Corollary 18.10 (b); `C'` is the constant of Theorem B. -/
@[expose] def SIVPFromSIS [Enc G] (ξ : ℝ) (C₀ C' C e : ℕ) (A : Both) : Prop :=
  ∃ (_ : SivpMethods) (_ : LevelMeans) (C₁ i : ℕ), QuickB ∧ C₁ ∈ Set.Icc 1 C' ∧ IsLevel ξ i ∧
  ∀ _ : Form, WithCircuits (Form.gates G) <|
  ∀ (k m q n : ℕ) (β : ℝ) (α δ : ℚ) (V : QuantumCircuit G), SolvesSIS k m q β α δ V →
    (sisArgs C₀ k m q α δ).InRange ξ C' n → A.Solves (n + m + ⌈1 / δ⌉₊) (k, m, q, α, δ) V ((n * m / δ) ^ e)
      (SIVP n (C * n ^ (5 / 4 : ℝ) * √(log (n * m / δ) * β))) (1 - 2⁻¹ ^ n) ∧
    ∀ B, HasIndependentColumns B → A.Follows (n + m + ⌈1 / δ⌉₊) ((k, m, q, α, δ), B) V
      ((thmB nLv C₁ i (sisArgs C₀ k m q α δ) n B).afterWriting [18, 10, 1]
        (sisTest k m q (sisDigits m α) α))

/-! ## Lemma 18.8

The algorithm of Theorem B with one decoder for all inputs, and its implementation with the bounds for gates, time and
copies. Both claims speak of the same methods, of the constant `C₁` in the factors of Theorem 16.3 and of the level
`i` (`CallsAndGates`). -/

/-- `V'` is `V` on renumbered qubits, with an output register that may be shorter or longer: the input qubits and the
output qubits that both have keep their numbers, and the other qubits of `V` lie outside the registers of `V'`. -/
@[expose]
def Renumbers (V' V : QuantumCircuit G) : Prop :=
  V'.inputQubits = V.inputQubits ∧
    ∃ e : Fin (V.inputQubits + V.outputQubits + V.otherQubits)
      ↪ Fin (V'.inputQubits + V'.outputQubits + V'.otherQubits),
  (∀ q : Fin _, if q.1 < V.inputQubits + min V.outputQubits V'.outputQubits then (e q).1 = q
    else V'.inputQubits + V'.outputQubits ≤ (e q).1) ∧
  V'.steps = V.steps.map (Sum.map (fun g => ⟨g.gate, e ∘ g.qubit, e.injective.comp g.distinct⟩) e)

section
variable [LevelMeans] [SivpMethods] [Circuits] (C₁ i : ℕ)

variable (G) in
/-- Range `InRange ξ C`. Lemma 18.8, first claim: the algorithm of Theorem B, carried out as in the proof,
calls the given circuit at most `(n m/δ)^e` times on every run. -/
@[expose] def CarriedSIVP [Form] [Enc G] (ξ : ℝ) (C e : ℕ) (A : Both) : Prop :=
  ∀ (a : LweArgs) (n : ℕ) (V : QuantumCircuit G), a.InRange ξ C n → a.Broken V →
    A.Solves (a.scale n) a V ((n * a.m / a.δ) ^ e) (SIVP n (a.factor C n)) (1 - 2⁻¹ ^ n) ∧
      ∀ B, HasIndependentColumns B → A.Follows (a.scale n) (a, B) V (a.carried nLv C₁ i n B)

variable (G) in
/-- Under the hypotheses of Theorem B, whose constant is `C'`. Lemma 18.8, second claim. All gates are those of `G`.
`M'` computes, without `V` and from numbers in unary, a template `S` with at most `(n m/δ)^C` calls; `M` computes from
`V` a circuit `U`, which is `S` written out with copies of `V` (the gates for tests and exchanges depend on `V` only
through its number of input qubits and the length `r ≤ C |V|` of a register); on every input its output has the law
that `S` has with copies of `V`, and `S` carries out the construction of the proof. The time of `M` is quasi-linear;
`M` reads all qubits and measurements of `V`, so that `V.size` stands for `|𝒱|` in the time. -/
@[expose] def ImplementedSIVP [Enc G] (ξ : ℝ) (C' C : ℕ) (M M' : Crypto.Prog Empty Empty) : Prop :=
  ∃ (U : LweArgs → ℕ → ℕ → QuantumCircuit G → QuantumCircuit G) (S : LweArgs → ℕ → ℕ → ℕ → Template G)
    (Y : ∀ a n b x, ℕ → Template.Step (S a n b x).qubits (S a n b x).registerCount G → List (G × List ℕ)),
    let Z := {z : LweArgs × ℕ × ℕ × QuantumCircuit G // z.1.InRange ξ C' z.2.1 ∧ z.1.Broken z.2.2.2}
    FPBy M' C (fun z : Z => (z.1.1, unary (z.1.1.scale z.1.2.1), z.1.2.1, unary z.1.2.2.1, unary z.1.2.2.2.inputQubits))
      (fun z => S z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.inputQubits) ∧
    ∀ (a : LweArgs) (n b : ℕ) (V : QuantumCircuit G), a.InRange ξ C' n → a.Broken V → 1 ≤ b →
      let U := U a n b V; let S := S a n b V.inputQubits; let p :=
        b ^ C * (a.scale n + bitSize (a.α, a.δ) + V.inputQubits) ^ C
      let N : ℕ := p * (V.size + 1) * (V.size.log2 + 2) ^ C
      DeterministicTime M (a, n, unary b, V) N (· = U) ∧ U.WellFormed ∧ U.Unitary ∧
      U.size ≤ p * (1 + V.gates.length) ∧ S.size ≤ p ∧ S.calls ≤ (n * a.m / a.δ : ℝ) ^ C ∧
      (∃ V', Renumbers V' V ∧ (∃ r ≤ C * V.gates.length, Copied S V' U (Y a n b V.inputQubits r)) ∧
        S.Implements V' U.law ∧ S.Builds V' (a.counted nLv C₁ i n b) b U.outputQubits) ∧
      ∀ B, HasIndependentColumns B → bitSize B ≤ b →
        1 - 2⁻¹ ^ n ≤ (SIVP n (a.factor C' n)).wins B (U.solver (O := fun _ => Fin n → RatVector n) B)

end

variable (G) in
/-- No assumption; range `InRange ξ C'`. P03 Lemma 18.8: the algorithm of Theorem B, whose constant is `C'`, can be
carried out so that both claims hold; the second one is about templates and circuits over `G`. -/
@[expose] def CallsAndGates [Enc G] (ξ : ℝ) (C' e : ℕ) (A : Both) (C : ℕ) (M M' : Crypto.Prog Empty Empty) : Prop :=
  ∃ (_ : LevelMeans) (_ : SivpMethods) (C₁ i : ℕ), QuickB ∧ C₁ ∈ Set.Icc 1 C' ∧ IsLevel ξ i ∧
    ∀ φ : Form, WithCircuits (Form.gates G) <|
      CarriedSIVP G C₁ i ξ C' e A ∧ (φ = .templates → ImplementedSIVP G C₁ i ξ C' C M M')

/-! ## Theorem C and Section 19: from search LWE to approximate SIVP

Nothing is assumed. The samples `(aᵢ, bᵢ)` are the rows of `x.1` and the entries of `x.2`; the matrix `A` with the
columns `aᵢ` is `x.1ᵀ`. The statements of Sections 19 and 20 are asserted together, for the same methods
(`ForMethods`). -/

/-- The hypotheses of Theorem C with the constant `C`; the numbers `bᵢ` are truncated to `p` binary digits. -/
structure InvertRange (C : ℝ) (N k q p : ℕ) (α γ ε : ℝ) : Prop where
  rank : C ≤ N
  dim : 1 ≤ k ∧ k ≤ (3 / 4 : ℝ) * N
  modulus : 2 ≤ q ∧ C * √N ≤ q ^ (k / N : ℝ) ∧ logb 2 q ≤ 2 ^ N
  reals : 0 < α ∧ 1 ≤ γ ∧ 0 < ε ∧ ε < 1
  noise : C * γ * √(N * log (N / ε)) * q ^ (k / N : ℝ) ≤ 1 / α
  digits : logb 2 (C * N / α) ≤ p

/-- P03 Theorem C; nothing is assumed. The deterministic polynomial-time program `P` computes a function `f` of the
instance and `z₁, …, z_N`, which finds the secret in the range `InvertRange C`. That `z` is conditionally independent of
the errors given `A` means that its conditional law given the instance is a function `Z A` of `A`. -/
@[expose] def Inverts [Invert.Methods] (C : ℝ) (P : PolyOracleProgram) : Prop :=
  ∃ f : ∀ {N k q p : ℕ}, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N) → Fin k → ZMod q,
    ∀ (N k q p : ℕ) [NeZero q],
      (1 ≤ N → 1 ≤ k → ∀ x : Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N),
        P.Maps 0 x (f x) ∧ P.Executes (I := Empty) (O := fun _ => Unit) 0 x (fun _ => 0)
          (some <$> Invert.invert x.1.1 (fracVec x.1.2) x.2)) ∧
      ∀ α γ ε : ℝ, InvertRange C N k q p α γ ε →
      ∀ (s : Fin k → ZMod q) (Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Fin N → RatVector N)),
        (∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) →
        1 - (ε + 2 ^ (-N / 8 : ℝ)) ≤ ((lweTorusAt N q p α s).bind fun x => (Z x.1ᵀ).map fun z => f (x, z)).prob
          {o | o = s}

/-- P03 Lemma 19.2 (a); nothing is assumed; all ranks, `γ ≥ 1`. -/
@[expose] def BestOfRuns : Prop :=
  ∀ (n : ℕ) (γ : ℝ), 1 ≤ γ → (SIVP n γ).ForSolvers (2 / 3) fun 𝒪 => ∀ B, HasIndependentColumns B → ∀ j : ℕ,
    1 - 1 / 3 ^ j ≤
      (iid (𝒪 B) j).prob {a | (∃ i v, a i = some v ∧ AreIndependentLatticeVectors B v) ∧
        ∀ i v, a i = some v → AreIndependentLatticeVectors B v →
      (∀ i' v', a i' = some v' → AreIndependentLatticeVectors B v' → (⨆ l, ‖toSpace (v l)‖) ≤
        ⨆ l, ‖toSpace (v' l)‖) → (SIVP n γ).IsSolution B v}

/-- With any solver for `SIVP_γ` in rank `n`, which it runs at most `Q n` times, `P` solves `SIVP_γ` in all ranks
`n' ≤ n` with probability at least `r n'`. It is given `n` and a number `g` with `1 ≤ γ ≤ 2^g`, which bounds the size
of solutions, in binary; its time is polynomial in `n + g`. It executes `t`. -/
@[expose] def SolvesBelow (P : PolyOracleProgram) (Q : ℕ → ℕ) (r : ℕ → ℝ)
    (t : ∀ {n n'}, RatMatrix n' n' → Alg (Ask (RatMatrix n n) fun _ => Invert.Family n) (Option (Invert.Family n'))) :
    Prop :=
  P.Untold ∧ ∀ (n n' g : ℕ) (γ : ℝ), 1 ≤ n' → n' ≤ n → 1 ≤ γ → γ ≤ 2 ^ g →
    (SIVP n γ).ForSolvers (2 / 3) fun 𝒪 => ∀ B : RatMatrix n' n', HasIndependentColumns B →
      (P.Runs (n + g) (n, g, B) 𝒪.spec HasIndependentColumns (Q n) fun μ => r n' ≤ (SIVP n' γ).wins B μ) ∧
        P.Executes (n + g) (n, g, B) (solBd g) (t (n := n) B)

/-- P03 Lemma 19.2 (b); nothing is assumed; ranks `1 ≤ n' ≤ n`. -/
@[expose] def SmallerRank [Invert.Methods] (P : PolyOracleProgram) : Prop :=
  SolvesBelow P (fun _ => 1) (fun _ => 2 / 3) (Invert.lower query)

/-- P03, the remark after Definition 20.2; nothing is assumed; ranks `1 ≤ n' ≤ n`: `n` runs of a solver in rank `n`
yield an algorithm for all ranks `n' ≤ n` that fails with probability at most `2^(-n')`. -/
@[expose] def AllRanks [Invert.Methods] (P : PolyOracleProgram) : Prop :=
  SolvesBelow P id (fun n' => 1 - 1 / 2 ^ n') (Invert.allRanks query)

/-- With any solver for `SIVP_γ` in rank `N`, which it runs at most three times, on the lattice `Λ^⊥(A)`, the classical
polynomial-time program `P` is a `1/2`-solver `W` for `LWE_(k,N,q,α)` that reads `p` binary digits. -/
@[expose] def SolvesLWE [Invert.Methods] (P : PolyOracleProgram) (N k q p : ℕ) (α γ : ℝ) : Prop :=
  ∀ [NeZero q], (SIVP N γ).ForSolvers (2 / 3) fun 𝒪 =>
    ∃ W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) N k) fun _ => Fin k → ZMod q,
      (∀ x, P.Runs 0 x 𝒪.spec (IsPerpBasis x.1ᵀ) 3 (· = W x) ∧ P.Executes 0 x (solBd p) (Invert.solve query x)) ∧
        1 / 2 ≤ W.finds (uniformLaw _) (lweTorusAt N q p α)

/-- The statement `Φ N k q p α γ` holds in the range of Lemma 19.3: `InvertRange C` with `ε = 1/4`. -/
@[expose] def InRange (C : ℝ) (Φ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ (N k q p : ℕ) (α γ : ℝ), InvertRange C N k q p α γ (1 / 4) → Φ N k q p α γ

/-- The statement `Φ N k q p α γ` holds in the range of Corollary 19.4, for its rank `N` and its factor `γ`. `C₁`, `C₂`,
`C₃` are the three occurrences of `C` in the corollary, `C` is the constant in the number of digits. -/
@[expose] def AtRank (C₁ C₂ C₃ C : ℝ) (Φ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ (k q p : ℕ) (α : ℝ), 1 ≤ k → 2 ≤ q → 0 < α → α < 1 →
    let lq := logb 2 q
    let lα := logb 2 (1 / α)
    let N := ⌈2 * k * lq / lα⌉₊
    C₁ ≤ N → logb 2 (N * log N) + C₂ ≤ lα → lα ≤ lq → lq ≤ 2 ^ N → lα ^ 2 ≤ 2 * k * lq → logb 2 (C * N / α) ≤ p →
      Φ N k q p α (α ^ (-1 / 2 : ℝ) / (C₃ * √(N * log N)))

/-- P03 Lemma 19.3; nothing is assumed. `C` is the constant of Theorem C, and `P` is the solver. -/
@[expose] def ThreeRuns [Invert.Methods] (C : ℝ) (P : PolyOracleProgram) : Prop := InRange C (SolvesLWE P)

/-- P03 Corollary 19.4; nothing is assumed. -/
@[expose] def ThreeRunsAtRank [Invert.Methods] (C₁ C₂ C₃ C : ℝ) (P : PolyOracleProgram) : Prop :=
  AtRank C₁ C₂ C₃ C (SolvesLWE P)

end QL.P03
