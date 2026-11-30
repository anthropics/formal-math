/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Alg.Chance
public import PaperDetails.Common.Alg.Logged
public import PaperDefs.P01.PartTwo
public import PaperDetails.P01.ListDecoding
public import PaperDetails.P01.Queries

/-! # Paper 1, Part 2: programs with a filtration oracle that compute a text

Construction 11.13 and the algorithms of Corollary 9.11 are written out as texts (`ListDecoding`, `Queries`); a program
computes a text if it asks the same queries and returns the same output. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real ModuleLattices Common Common.Letter

/-- The oracle that sends the letters of `answer`; `history.base.log` lists the earlier calls of this oracle, as pairs
of words. -/
noncomputable def letterOracle (answer : List Bool → List Bool) : AnswerLaw 64 :=
  fun history q => .pure (nextLetter answer history.base.log q)

/-- `WithFiltrationOracle` through the law of the runs: what it says of the run holds with probability one. -/
def SurelyWithFiltrationOracle {α β : Type} [Enc α] [Enc β] (P : OracleProgram) (x : α) (steps : ℝ)
    (allowed : List ModuleLattice → Prop) (good : β → Prop) : Prop :=
  ∀ answer, IsFiltrationOracle answer → ∃ m, ∀ N : ℕ, steps ≤ N →
    (letterOracle answer).law.prob (m := m) P [(wordsOf x).length] N (wordsOf x) (fun run =>
      run.side.log = [] ∧ (∃ y, good y ∧ Says run.out y) ∧
        ∃ queries, allowed queries ∧ queriesMade run.side.base.log = queries.map (bitsOf ·.data)) = 1

/-- With the filtration oracle the text `t` asks the `queries`, listed with the latest first, and returns `y`. The
output and the written queries are unique. -/
def ReturnsAfter {β : Type} (t : Alg filtSig β) (queries : List ModuleLattice) (y : β) : Prop :=
  ∃ calls, (t.logged []).Out filtrationProblem.IsSolution (y, calls) ∧ calls.map (·.1) = queries.map (·.query)

/-- Given `x` and a filtration oracle, `P` asks the queries of the text `t`, in the same order, and returns its output,
within `steps` steps. -/
def ComputesText {α β : Type} [Enc α] [Enc β] (P : OracleProgram) (x : α) (steps : ℝ) (t : Alg filtSig β) : Prop :=
  ∀ queries y, ReturnsAfter t queries y → SurelyWithFiltrationOracle P x steps (· = queries) (· = y)

/-- The query is a module lattice, and `verify` accepts it with the answer, written by bases in Hermite normal form, and
the certificate. -/
def IsAccepted (verify : Prog Empty Empty) (C₀ : ℕ) (e : Recorded fun _ => List Bool) : Prop :=
  filtrationProblem.IsInstance e.1 ∧ Maps verify C₀ (e.1, e.2.1.map basisRows, e.2.2) true

/-- The string lists at most `q₀` module lattices, among them the `queries`, each with its canonical filtration and a
certificate that `verify` accepts. -/
def ListsCertifiedAnswers (verify : Prog Empty Empty) (C₀ q₀ : ℕ) (queries : List ModuleLattice) (string : List Bool) :
    Prop :=
  ∃ record : List (Recorded fun _ => List Bool), record.length ≤ q₀ ∧ string = bitsOf record ∧
    (∀ X ∈ queries, ∃ e ∈ record, e.1 = X.query) ∧
    ∀ e ∈ record, filtrationProblem.IsSolution e.1 e.2.1 ∧ IsAccepted verify C₀ e

/-- `μ` is the law of the output of `program` on `x`, given in the least number of words; `none` is «failure». -/
def IsOutputLaw {α β : Type} [Enc α] [Enc β] (program : Prog Empty Empty) (x : α) (μ : PMF (Option β)) : Prop :=
  ∀ y, ∀ᶠ T in Filter.atTop,
    outputWeight program [(wordsOf x).length] T (wordsOf x) (fun r : BitVec T => Says r y) = (μ (some y)).toReal

/-- A call is an execution of `program`: whatever came before, the answer to a module lattice has the law of the output,
in which the chain is read as the sublattices that its generators span. -/
def AnswersByExecutions (program : Prog Empty Empty) (O : certSig.Oracle) : Prop :=
  ∀ earlier (X : ModuleLattice), ∃ μ : PMF (Option (List (List (Fin X.r → ℤ)) × List Bool)),
    IsOutputLaw program X.data μ ∧
      O earlier X.query = μ.map (Option.map fun (Y, string) => (Y.map fun rows => .span ℤ {x | x ∈ rows}, string))

open Classical in
/-- The verdict of `verify` on a query with its answer and a certificate. -/
noncomputable def verdictOf (verify : Prog Empty Empty) (C₀ : ℕ) (e : Recorded fun _ => List Bool) :
    Alg noInterface Bool := .pure (decide (IsAccepted verify C₀ e))

/-- The list of all `x ∈ Λ` with `‖t - x‖ ≤ ϱ`, or a sublattice `W ≠ 0` with `nd(W) ≤ c`. -/
def ListsOrDense (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (ϱ c : ℝ) : Decoding Λ.r → Prop
  | .inl list => ListsNear Λ t ϱ list
  | .inr W => W ≠ ⊥ ∧ normalizedDet (latOf Λ.b W) ≤ c

/-- Construction 11.13 on the input `(Λ, t, ϱ², J)`, with the reduced bases that `reduce` gives. -/
noncomputable def listDecoding (reduce : ∀ {g : ℕ}, Matrix (Fin g) (Fin g) ℚ → Matrix (Fin g) (Fin g) ℤ)
    (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (radiusSq : ℚ) (J : ℕ) : Alg filtSig (Decoding Λ.r) :=
  decodeBy Λ.n Λ.query.q t radiusSq J fun G => .pure (reduce G)

/-- `X` holds the Gram matrix of the vectors `b` and the matrix, in `b`, of the multiplication by `ζ`, which acts on
each block of `n` coefficients. -/
def IsGivenIn {ι : Type} [Fintype ι] {n r : ℕ} (X : Given r) (b : Fin r → EuclideanSpace ℝ (ι × Fin n)) : Prop :=
  gram ℝ b = X.G.map (↑) ∧
    ∀ x i, (fun j => rationalPoint b (X.Z *ᵥ x) (i, j)) = (shiftMatrix n).map (↑) *ᵥ fun j => rationalPoint b x (i, j)

end QL.P01
