/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Letters
public import QLStatement.P01.Lemmas.Forms.Ideals
public import QLStatement.P01.Ideals
public import QLStatement.Base.Tie.Text.Expected

/-! TRUSTED. The steps of Part 4 of paper 1 that assert an algorithm: Lemma 29.8 (b), Proposition 30.1, Lemma 30.2,
Proposition 30.4; the numbers of executions in the proof of Theorem 26.3. -/

public section

namespace QL

namespace IntLat

open Crypto Matrix Real

variable [Means] [Elimination] (P : Prog Empty Empty) (C : ℕ)

/-- The output and the executions in Proposition 30.1; `q.H` is the Gram matrix of `⟨·,·⟩`. An execution of the circuit
has `N(m + 1, 145 m²) poly(β)` steps (Proposition 7.3). -/
@[expose] def SecondShapeRuns : Prop := ∃ books, ∀ q : NumberFields.ShapeQuery, 1 ≤ q.m → Iso.IsShape q →
  DrawsGiven P books q.m q q.alg (Sieve.parN (q.m + 1) (145 * q.m ^ 2) * · ^ C)
    (Program.OneSided (∀ Y ∈ ·, q.Short Y) (· ≠ none) q.ε) ∧
  q.alg.CallsAre (.replicate (3 * q.m * ⌈logb 2 (q.m / q.ε)⌉₊) ⟨q.m, q.G, q.H, q.X, 0, q.sSq, 1 / 8⟩)

/-- The further steps in Proposition 30.1: those of the algorithm with an oracle in place of the executions. Calls and
samples travel bit by bit; every oracle is allowed, and a message that spells no vector ends the run. The classical
program `Q` halts in time polynomial in `β` and in the length of the longest sample; the samples of the circuit are
short (`bitlen_fits_le`). -/
@[expose] def SecondShapeSteps (Q : Common.BitwiseOracleProgram) : Prop :=
  ∀ q : NumberFields.ShapeQuery, 1 ≤ q.m → Iso.IsShape q → Q.Converses 1 q (fun _ => .univ)
    (q.alg.attempted (.ask (S := Common.askSig Sampler.Draw fun x => Fin x.m → ℤ)))

/-- Proposition 30.1: `P` executes the algorithm with the circuits, `Q` with an oracle for them. -/
structure PropSecondShape (Q : Common.BitwiseOracleProgram) : Prop where
  runs : SecondShapeRuns P C
  further : SecondShapeSteps Q

end IntLat

namespace NumberFields

open Crypto NumberField Module IntLat

variable [Presents] [∀ d, (Roots.task d).Method] (P : Prog Empty Empty) (C : ℕ)

/-- A number field and a rational number `0 < η ≤ 1/(8k)`. -/
structure InnerInp : Type extends FieldInp where
  η : ℚ
  pos : 0 < η
  le : η ≤ 1 / (8 * k)

/-- The field and `η`. -/
@[expose] noncomputable def InnerInp.data (x : InnerInp) := (x.x, x.η)

/-- Lemma 29.8 (b). -/
@[expose] def LemInner : Prop :=
  ∃ ω : ∀ x : InnerInp, Conjugation x.K → x.K, FPBy P C InnerInp.data ω ∧ ∀ x, MapsBy P C x.data (approxText x.K x.η) ∧
    (∀ c, ω x c ∈ c.fix ∧ ∀ σ : x.K →+* ℂ, ‖σ (ω x c) - c.set.indicator 1 σ‖ ≤ x.η) ∧ (x.k = 1 → ∀ c, ω x c = 1)

/-! ### Lemma 30.2 and Proposition 30.4

Conventions as in `QLStatement.P01.Ideals`. The programs compute `ω` first, and write `(T, θ)` as the output `(θ, a)` of
Theorem 26.3(a). The bounds for the time allow `T(n, β)` steps for an execution: in Lemma 30.2 of the algorithm of
Proposition 7.5 or of the circuit of Proposition 7.3, in Proposition 30.4 of the algorithm of Lemma 30.2. -/

omit [Presents] [∀ d, (Roots.task d).Method] in
/-- The oracle answers as Propositions 7.5, for `ε = 1/2`, and 7.3 say. -/
structure AnswersPartOne (O : Part1.Oracle) : Prop where
  dual : ∀ h m G, 1 ≤ m → Matrix.PosDef G → (O h (.inl ⟨m, G⟩)).prob {none} ≤ 1 / 2 ∧
    ∀ X, some X ∈ (O h (.inl ⟨m, G⟩)).support → IsShortDual G X ((12 * m) ^ 2)
  draw : ∀ h q, 1 ≤ q.m → IsDraw q → ∀ S, |(O h (Part1.draw q)).prob S - drawProb q S| ≤ q.ε

section
omit [Presents] [∀ d, (Roots.task d).Method]

instance : Enc Part1.Query := ⟨InterfaceCode.q⟩

/-- The laws of the answers of such oracles. -/
@[expose] def partOne : Common.OracleClass Part1.Query Part1.Answer :=
  fun x => {ν | ∃ O h, AnswersPartOne O ∧ ν = (O h x).map some}

/-- A message that spells no output counts as «failure», or as the zero vector. -/
@[expose] def unheard : ∀ x : Part1.Query, Part1.Answer x
  | .inl _ => none
  | .inr (.inl _) => fun _ => 0
  | .inr (.inr _) => none

/-- A call is sent and the output of the execution is fetched. -/
@[expose] def spokenOne (x : Part1.Query) : Alg (Common.Ask Part1.Query Part1.Answer) (Part1.Answer x) :=
  (Common.query x).bind fun o => .pure (o.getD (unheard x))

end

namespace FieldInp

variable (F : FieldInp)

/-- The algorithm that computes `ω`. -/
noncomputable abbrev inner {S : Interface} : Alg S (Conjugation F.K → F.K) :=
  approxText F.K (1 / (8 * conjugationCount F.K))

/-- The output `(T, θ)` in coordinates. -/
noncomputable abbrev scaledCoords (r : Scaled F.K) := F.formCoords r.swap

omit [Presents] [∀ d, (Roots.task d).Method]

/-- The row `i` of the block for `c` in a matrix of `k` blocks of `n` rows. -/
@[expose] noncomputable def row (c : Conjugation F.K) (i : Fin F.n) : Fin (F.k * F.n) := finProdFinEquiv (F.c.symm c, i)

/-- The lattices and forms of ranks `m c` in the first rows and columns of the blocks of `B` and `G`, and `α`. -/
@[expose] noncomputable def posQuery (m : Conjugation F.K → Fin (F.n + 1)) (B : Matrix (Fin (F.k * F.n)) (Fin F.n) ℚ)
    (G : Matrix (Fin (F.k * F.n)) (Fin F.n) ℤ) (α : ℚ) : PosQuery F.K :=
  ⟨fun c => ⟨m c, fun i => F.rows B (F.row c (i.castLE (m c).is_le)),
    .of fun i j => G (F.row c (i.castLE (m c).is_le)) (j.castLE (m c).is_le), 0⟩, α⟩

end FieldInp

variable [Means] [Elimination] (C₂ : ℕ)

/-- The output and the executions in Lemma 30.2. The column `r` holds the ranks. -/
@[expose] def PositiveRuns : Prop := ∃ books,
  ∀ (F : FieldInp) (r : Matrix (Fin F.k) (Fin 1) ℤ) B G α (m : Conjugation F.K → Fin (F.n + 1))
    (ω : Conjugation F.K → F.K), (∀ a, r a 0 = m (F.c a)) → (F.inner (S := noInterface)).Out ⊤ ω →
    let q := F.posQuery m B G α
    q.Fits ω →
    (Setting.printed C₂).Executes P (printedQubits C) books F (r, B, G, α)
      (F.scaledCoords <$> F.inner.bind (q.positive C₂)) ∧
    Program.VegasGiven P (F.x, r, B, G, α) (4 * F.k * TT C F.n ·) (TT C F.n)
      (fun y => ∃ x, y = F.scaledCoords x ∧ q.SolvedBy C₂ ω x) ∧
    ∀ O, AnswersPartOne O → ∀ N, ∑' x, (q.positive C₂ ω).run O N [] 0 x * x.history.length ≤ 4 * F.k

omit [Means] [Elimination] in
/-- The further steps in Lemma 30.2: those of the algorithm with an oracle in place of the executions; calls and outputs
travel bit by bit. If the oracle answers a call of `β` bits in at most `(β + 2)^c` bits, the classical program `Q` takes
polynomial time on average. There are such oracles for `c = 6`, as the outputs of the executions are short
(`bitlen_dual_le`, `bitlen_fits_le`). -/
@[expose] def PositiveSteps (Q : Prog (Adjoin (Adjoin Empty)) Empty) (d : ℕ) : Prop :=
  Q.classical ∧ (∃ K : AnswerLaw (64 * 1), Common.Letter.AnswersByLetters K partOne ∧
    ∀ t, K.law.chance t ≠ 0 → Common.Letter.AnswersFit partOne (fun y => (bitSize y + 2) ^ 6) t.base.log) ∧
  ∀ (F : FieldInp) (r : Matrix (Fin F.k) (Fin 1) ℤ) B G α (m : Conjugation F.K → Fin (F.n + 1))
    (ω : Conjugation F.K → F.K), (∀ a, r a 0 = m (F.c a)) → (F.inner (S := noInterface)).Out ⊤ ω →
      (F.posQuery m B G α).Fits ω → let x := (F.x, r, B, G, α)
    Common.ByLetters Q x partOne ((F.scaledCoords <$> F.inner.bind ((F.posQuery m B G α).positive C₂)).subst
      spokenOne) ∧
    ∀ c, Common.VegasByLetters Q x partOne (fun y => (bitSize y + 2) ^ c) ((bitSize x + 2) ^ (d * (c + 1)) : ℕ)

/-- Lemma 30.2: `P` executes the algorithm with the circuits, `Q` with an oracle for the executions. -/
structure LemPositive (Q : Prog (Adjoin (Adjoin Empty)) Empty) (d : ℕ) : Prop where
  runs : PositiveRuns P C C₂
  further : PositiveSteps C₂ Q d

/-- Proposition 30.4 (a) and (b). The blocks of `B` are bases of the `𝔳_c`. -/
@[expose] def PropForm : Prop := ∃ books,
  ∀ (F : FieldInp) (B : Matrix (Fin (F.k * F.n)) (Fin F.n) ℚ) (𝔳 : Conjugation F.K → FractionalIdealOf F.K) (j : ℕ)
    (ω : Conjugation F.K → F.K), (∀ c, IsIdealBasis (𝔳 c) fun i => F.rows B (F.row c i)) → j < jOne F.n →
      (F.inner (S := noInterface)).Out ⊤ ω → (Setting.printed C₂).Executes P (printedQubits C) books F (B, j)
      (F.scaledCoords <$> F.inner.bind fun ω => formBy C₂ ω j 𝔳) ∧
    Program.VegasGiven P (F.x, B, j) ((j + 1) * F.k ^ j * TT C F.n ·) (TT C F.n)
      (fun y => ∃ x, y = F.scaledCoords x ∧ FormOut C₂ ω 𝔳 j x ∧ (j = jOne F.n - 1 → x.1 ≤ 2 * bigA F.K C₂ * nuMax 𝔳)) ∧
    (formAlg ω j 𝔳).CallsAtMost (fun q x => q.Fits ω → q.SolvedBy C₂ ω x) ((j + 1) * F.k ^ j)
      fun q => q.Fits ω ∧ leafCount q ≤ (leafCount (F.x, B, j) + 2) ^ C

/-- Proof of Theorem 26.3: the expected numbers of executions of the algorithm of Proposition 7.5 and of the circuit of
Proposition 7.3. -/
structure IdealExecutions : Prop where
  /-- P01, proof of Theorem 26.3, in (a) -/
  forms : ∀ (F : FieldInp) (𝔪 : FractionalIdealOf F.K) (ω : Conjugation F.K → F.K),
    𝔪 ≠ 0 → (F.inner (S := noInterface)).Out ⊤ ω → ∀ O, AnswersPartOne O → ∀ N,
      ∑' x, (scaled C₂ ω 𝔪).run O N [] 0 x * x.history.length ≤ (4 * jOne F.n * F.k ^ jOne F.n : ℕ)
  /-- P01, proof of Theorem 26.3, the bound for this number -/
  count : ∀ F : FieldInp, ((4 * jOne F.n * F.k ^ jOne F.n : ℕ) : ℝ) ≤ 16 * F.n ^ 3 * F.k ^ Real.logb 2 F.n
  /-- P01, proof of Theorem 26.3, the further executions of the algorithm of Proposition 7.5 in (b) -/
  dual : ∀ m ≥ 1, ∀ G : Matrix (Fin m) (Fin m) ℤ, Matrix.PosDef G → ∀ O, AnswersPartOne O → ∀ N,
    ∑' x, (prepare G).run O N [] 0 x * x.history.length ≤ 2
  /-- P01, proof of Theorem 26.3, the further executions of the circuit in (b), by the algorithm of Proposition 30.1 for
  `ε = 1/2` -/
  draws : ∀ q : ShapeQuery, 1 ≤ q.m → Iso.IsShape q → q.ε = 1 / 2 → ∀ O : Sampler.drawSig.Oracle,
    (∀ h d, 1 ≤ d.m → IsDraw d → ∀ S, |(O h d).prob S - drawProb d S| ≤ d.ε) → ∀ N,
      ∑' x, ((Alg.retry (.ask (Part1.shape q))).subst (Part1.texts false)).run O N [] 0 x * x.history.length ≤
        (6 * q.m * ⌈Real.logb 2 (2 * q.m)⌉₊ : ℕ)

end NumberFields

end QL
