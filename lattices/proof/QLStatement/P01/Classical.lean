/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Gauss.Oracle
public import QLStatement.P01.Data.Stored
public import QLStatement.P01.PartOne
public import QLStatement.P01.Text.Three.Module
public import QLStatement.Base.Tie.Run.Letters
public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.Base.Model.Complexity
public import QLStatement.Base.Tie.Circuit.Swaps

/-! TRUSTED. The classical side of Part 2 of paper 1: the algorithm Find with a sampling oracle, membership in NP and
coNP (Corollary 24.9, in Part 3), the hypothesis (Sampler) as a statement that is proved. Nothing is assumed. -/

public section

namespace QL.ModuleLattices

open Crypto Real Matrix
open Common (OracleClass Ask query toss ByLetters BegunByLetters VegasByLetters)

/-! ## Theorem A (a), (c): the classical randomized algorithm Find with a sampling oracle

Queries and answers travel bit by bit; a program is told the length of its input only. -/

/-- A sampling oracle returns, for a sampling instance of `β'` bits, an element of `L^∨` of at most `β'^(c_s)` bits
(Definition 9.5). -/
@[expose] def IsBrief (cs : ℕ) : AllowedAnswers sampSig := fun I y => I.Valid → 1 ≤ I.D → bitSize y ≤ bitSize I ^ cs

/-- The laws of the answers of the sampling oracles. -/
@[expose] def samplers (cs : ℕ) : OracleClass sampSig.Query sampSig.Answer :=
  fun I => PMF.map some '' Laws.on (IsBrief cs) I

/-- The laws of the answers of the Gaussian sampling oracles. -/
@[expose] def gaussians (cs : ℕ) : OracleClass sampSig.Query sampSig.Answer :=
  fun I => PMF.map some '' gaussOn (IsBrief cs) I

/-- An instance is sent and a vector is fetched; random bits come from the coin. -/
@[expose] def spoken : ∀ q, Alg (Ask sampSig.Query sampSig.Answer) (SamplingAndCoins.Answer q) :=
  Alg.either (S₁ := sampSig) (fun I => (query I).bind fun y => .pure (y.getD 0)) toss

/-- Definition 9.7 on the machine. Given `x`, the classical program `F` executes the text `t` for every sampling oracle,
also in runs that do not end. The outputs of `t` are `good`, its calls are made on instances of rank at most `D` whose
strings have at most `B` bits, and `F` takes at most `T` steps on average if the oracle is Gaussian, whatever precedes
the execution (`VegasByLetters.after`). A call costs steps for all its bits, not one step. -/
structure _root_.QL.Part3.Samples {α β : Type} [Enc α] [Enc β] (F : Prog (Adjoin (Adjoin Empty)) Empty) (cs : ℕ)
    (x : α) (t : Alg SamplingAndCoins β) (good : β → Prop) (D B : ℕ) (T : ℝ) : Prop where
  classical : F.classical
  executes : ByLetters F x (samplers cs) (t.subst spoken)
  begun : BegunByLetters F x (samplers cs) (t.subst spoken)
  outputs : t.Sure ⊤ good
  calls : t.Asks ((IsBrief cs).add ⊤) (Sum.elim (fun I => I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ D ∧ bitSize I ≤ B) ⊤)
  steps : VegasByLetters F x (gaussians cs) (bitSize · ^ cs) (.ofReal T)

variable [Part3.Facts] [Part3.Apps] in
/-- Theorem A (a), (c), for the constant `c_s` and the verifier `V` with its constant `C₀`. -/
@[expose] def Finder (F : Prog (Adjoin (Adjoin Empty)) Empty) (V : Prog Empty Empty) (C₀ cs C : ℕ) : Prop :=
  ∀ (Λ : ModuleLattice) β, bitSize Λ.data ≤ β → let m := samplingRank C Λ.n Λ.k
    Part3.Samples F cs Λ.data Λ.find (fun o => Λ.HasFiltration o.1 ∧ Λ.IsCertificate V C₀ o.1 o.2) m ((m * β) ^ C)
      (2 ^ (C * log (2 * Λ.n) ^ 2) * (m * β) ^ C)

/-- There are sampling oracles, and for large `c_s` Gaussian ones (proof of Corollary 24.8). -/
@[expose] def GaussianExists : Prop := (∀ cs, 1 ≤ cs → (samplers cs).Total) ∧ ∀ cs, 5 ≤ cs → ∃ K : AnswerLaw (64 * 1),
  Common.Letter.AnswersByLetters K (gaussians cs) ∧ ∀ t, K.law.chance t ≠ 0 →
    Common.Letter.AnswersFit (gaussians cs) (bitSize · ^ cs) t.base.log

variable [Part3.Facts] [Part3.Apps] in
/-- THEOREM A with Corollary 24.8, of the programs `V` and `F`; only the constant `C` depends on `c_s`. The last field,
here and in the like statements, is not printed: the oracles exist. -/
structure TheoremA (V : Prog Empty Empty) (C₀ : ℕ) (F : Prog (Adjoin (Adjoin Empty)) Empty) (C : ℕ → ℕ) : Prop where
  verifier : Verifier V C₀
  finder : ∀ cs, Finder F V C₀ cs (C cs)
  gaussian : GaussianExists

/-! ## Corollary 24.9

A module lattice is written as `(r, G, Z)`. -/

/-- `L` is in NP ∩ coNP, with the verifiers `V` and `V'`. -/
@[expose] def InBoth (V V' : Prog Empty Empty) (C : ℕ) (L : List Bool → Prop) : Prop :=
  (Promise.ofLanguage L).InNPBy V C C ∧ (Promise.ofLanguage L).complement.InNPBy V' C C

/-- The semistable module lattices of rank at most `k₀`. -/
@[expose] def Semistables (k₀ : ℕ) (s : List Bool) : Prop :=
  ∃ Λ : ModuleLattice, Λ.k ≤ k₀ ∧ Semistable (spannedLattice Λ.b) ∧ s = bitsOf Λ.data

/-- The triples `(Λ, j, λ²)` with `Λ` of rank at most `k₀`, `1 ≤ j ≤ r`, `λ > 0` and `nd_j Λ ≤ λ`. -/
@[expose] def Triples (k₀ : ℕ) (s : List Bool) : Prop :=
  ∃ (Λ : ModuleLattice) (j : ℕ) (L : ℚ), Λ.k ≤ k₀ ∧ 1 ≤ j ∧ j ≤ Λ.r ∧ 0 < L ∧
    successiveNormalizedDet (spannedLattice Λ.b) j ≤ √L ∧
    s = bitsOf (Λ.data, j, L)

variable [Part3.Facts] [Part3.Apps] (V V' : Prog Empty Empty) (C k₀ : ℕ)

/-- COROLLARY 24.9, semistability. -/
structure SemistablesInBoth : Prop where
  inBoth : InBoth V V' C (Semistables k₀)
  executes : ∀ Λ : ModuleLattice, Λ.k ≤ k₀ → Λ.Judged V V' C (bitsOf Λ.data) trivialText

/-- COROLLARY 24.9, the triples. -/
structure TriplesInBoth : Prop where
  inBoth : InBoth V V' C (Triples k₀)
  executes : ∀ (Λ : ModuleLattice) (j : ℕ) (L : ℚ), Λ.k ≤ k₀ → 1 ≤ j → j ≤ Λ.r → 0 < L →
    Λ.Judged V V' C (bitsOf (Λ.data, j, L)) (quotText Λ.G j L)

end QL.ModuleLattices

/-! ## The hypothesis (Sampler) of Section 9.3, of programs `A₀`, `A₁`

Conventions as in `QLStatement.P01.PartOne`. -/

namespace QL.IntLat

open Crypto

/-- (Sampler of Section 9.3). `𝒜₀` computes a string `χ` from the Gram matrix; given a sampling instance, with the Gram
matrix as `𝒜₀` was given it, and any such `χ`, `𝒜₁` returns an element of `L^∨`, of `D β^e` words, whose law is within
`ε` of `D_{L^∨,√S,c}`. The string `χ` is not counted in `β`. The bounds are asked of the executions that occur. The
length of `χ` is given by `e₀`: a suitable `e₀` leaves room for `T(D, β)` bits (`exists_TT_le_storedWords`), and for
`e₀ = (0, e')`, as in Lemma 9.6 (c), the length is at most `T(D, β)` with the exponent `e' + 1` of `β`
(`matBits_storedWords_le`). -/
@[expose] def HypSampler (A₀ A₁ : Prog Empty Empty) (C : ℕ) (e₀ : ℕ × ℕ) (e : ℕ) : Prop :=
  ∃ Aux : ∀ {m κ} (G : MatrixInMemory κ m m), BitVec (matrixBits (storedWords e₀ m (bits (toWords G))) m m) → Prop,
    (∀ m κ, 1 ≤ m → 1 ≤ κ → ∀ G : MatrixInMemory κ m m, Matrix.PosDef G.mat →
      let β := bits (toWords G)
      LasVegasIn A₀ [m, κ] (toWords G) (TT C m β) (Aux G) ∧ QubitsUsed A₀ [m, κ] (toWords G) (TT C m β)) ∧
    ∀ I : SamplingInstance,
      I.Valid → 1 ≤ I.D → ∀ κ₀ κ, 1 ≤ κ₀ → 1 ≤ κ → ∀ (b : MatrixInMemory κ₀ I.D I.D) (ε : RatWord κ 1 1)
      (S : RatWord κ I.D I.D) (c : RatWord κ 1 I.D) χ, b.mat = I.b → S.mat = I.S → c.mat 0 = I.c → ε.mat 0 0 = I.eps →
      Aux b χ →
      let input := toWords b ++ ε.words ++ S.words ++ c.words
      let β := bits input
      let T := ⌊TT C I.D β⌋₊
      EndsWithin A₁ [I.D, κ₀, κ] (input ++ toWords χ) T ∧ QubitsUsed A₁ [I.D, κ₀, κ] (input ++ toWords χ) T ∧ ∀ A,
        |outputWeight A₁ [I.D, κ₀, κ] T (input ++ toWords χ) (fun y : MatrixInMemory (β ^ e) 1 I.D => y.mat 0 ∈ A) -
          I.law.prob A| ≤ I.eps

/-- The program executes `t`, a call being a run of the circuit of Proposition 7.3, and writes the result `a` as
`w a`. The plans of the runs stand in the book for the numbers `ps`. -/
@[expose] def RunsDraws [Means] [Elimination] (P : Prog Empty Empty) (ps : List ℕ) (input : List Crypto.Word)
    (k : ℕ) (books : Books) {α : Type} {r c : ℕ} (t : Alg Sampler.drawSig α)
    (w : α → Matrix (Fin r) (Fin c) ℤ) : Prop :=
  RunsOnInputs P ps input Sampler.Draw.runs t (writtenAs k w) (books ps .nil).1

/-- The programs execute `𝒜₀` and `𝒜₁` of Corollary 1.5 on tables of words, the latter with the input `b`, `Σ = b⁻¹ S`,
`c' = b⁻¹ c`, `ε` (Lemma 9.6 (c)). The bounds for the qubits that are held, and for the steps of `𝒜₁`, hold on
all branches. -/
@[expose] def RunsInstance [Means] [Elimination] (A₀ A₁ : Prog Empty Empty) (C e₀ e : ℕ) : Prop :=
  (∃ books, ∀ m κ, 1 ≤ m → 1 ≤ κ → ∀ G : MatrixInMemory κ m m, Matrix.PosDef G.mat →
    RunsDraws A₀ [m, κ] (toWords G) (bits (toWords G) ^ e₀) books (Sampler.prepare G.mat) id ∧
    QubitsOn A₀ [m, κ] (toWords G) (TT C m (bits (toWords G))) ∧
    CircuitQubits A₀ [m, κ] (toWords G) (TT C m (bits (toWords G)))) ∧ ∃ books,
  ∀ I : SamplingInstance,
  I.Valid → 1 ≤ I.D → ∀ κ₀ κ, 1 ≤ κ₀ → 1 ≤ κ → ∀ (b : MatrixInMemory κ₀ I.D I.D) (ε : RatWord κ 1 1)
    (S : RatWord κ I.D I.D) (c : RatWord κ 1 I.D) (χ : MatrixInMemory (bits (toWords b) ^ e₀) I.D I.D), b.mat = I.b →
    S.mat = I.S → c.mat 0 = I.c → ε.mat 0 0 = I.eps → IsShortDual I.b χ.mat ((12 * I.D) ^ 2) →
    let input := toWords b ++ ε.words ++ S.words ++ c.words
    let T := TT C I.D (bits input)
    RunsDraws A₁ [I.D, κ₀, κ] (input ++ toWords χ) (bits input ^ e) books
      (Sampler.gaussFor I.b χ.mat I.S I.c (ε.mat 0 0)) (Matrix.replicateRow (Fin 1)) ∧
    HaltsOn A₁ [I.D, κ₀, κ] (input ++ toWords χ) ⌊T⌋₊ ∧ QubitsOn A₁ [I.D, κ₀, κ] (input ++ toWords χ) T

end QL.IntLat
