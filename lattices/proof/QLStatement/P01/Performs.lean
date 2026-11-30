/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Passage
public import QLStatement.Base.Tie.Text.Chance
public import QLStatement.Base.Tie.Circuit.Single
public import QLStatement.P01.Forms.Quick
public import QLStatement.P01.Forms.WithOracle
public import QLStatement.P01.Text.Three.Module
public import QLStatement.P01.Text.Two.Gauss
public import QLStatement.P01.Text.Two.Keys
public import QLStatement.P01.Text.Two.Queries
public import QLStatement.P01.Text.Two.Stop

/-! TRUSTED. Part 2 of paper 1: the quantum programs execute the printed algorithms, down to the circuits of Part 1. -/

public section

namespace QL.ModuleLattices

open Crypto Sampler

/-- What is seen of the calls. -/
abbrev Seen (S : Interface) : Type := ∀ q, Behavior (Sight .empty) (S.Answer q)

/-- Told `κ` and given `x` in `κ` words, `P` executes `t`; what is seen of the calls is `ok`. -/
@[expose]
def Performs {α β : Type} [Enc α] [Enc β] {S : Interface} (P : Prog Empty Empty) (κ : ℕ) (x : α) (t : Alg S (Option β))
    (ok : Seen S → Prop) : Prop :=
  ∃ F, ok F ∧ ∀ input, Gives κ input x →
    ∃ m ≥ 1, Executes .empty ⊤ [κ] input P (t.Shown (Display.plain.withCalls F)) (m := m) (orFailure Says)

/-- Told `ps`, `P` executes `t` on the bits of the first `L ≥ L₀` words of its input, and writes `L` words. The book
of plans is chosen before the input. -/
@[expose] def PerformsTold {S : Interface} (P : Prog Empty Empty) (ps : List ℕ) (L₀ : ℕ)
    (t : List Bool → Alg S (List Bool)) (ok : Book → Seen S → Prop) : Prop :=
  ∃ book F, ok book F ∧ ∃ L ≥ L₀, ∀ m ≤ 64 * L, ∀ input, Executes .empty ⊤ ps input P
    ((t (.ofFn fun i : Fin (64 * L) => (wordsNum input).testBit i)).Shown (Display.plain.withCalls F))
    fun (r : BitVec m) y => r = Common.word m y

section
variable [Supplier]

/-- The number `T` in the second paragraph of the proof of Corollary 9.9. -/
structure Stopping [Part3.Facts] [Part3.Apps] [Means] [Elimination] where
  /-- the circuits that are run (none for a call that no circuit answers): Proposition 7.3 leaves the unitary form of
  the decoder open -/
  run : ∀ q, Set (InputTrial (Supplier.S.Answer q))
  printed : ∀ q, run q ⊆ Supplier.circuits q
  /-- an integer that bounds the expected number of the counted steps, even with the rounds of loops, and is at most
  `2^(C log² m_*) β^C` -/
  bound : FiltQuery → ℕ
  /-- it depends on the degree, the rank and the bit length only (proof of Corollary 9.9, «a number of the form») -/
  bound_eq : ∃ b : ℕ → ℕ → ℕ → ℕ, ∀ x, bound x = b x.n x.k (leafCount x)
  expected_le : ∀ x : FiltQuery, x.Valid → 1 ≤ x.k →
    expected run (x.find Approx.approxN) (2 * bound x) ≤ bound x
  bound_le : ∃ C, ∀ x : FiltQuery, x.Valid → 1 ≤ x.k → bound x ≤ steps C x.n x.k (bitSize x)

/-- What the paper leaves open in Corollary 9.9. -/
class Settings where
  [facts : Part3.Facts]
  [apps : Part3.Apps]
  [means : Means]
  [elimination : Elimination]
  quick : QuickMethods
  stopping : Stopping

attribute [instance_reducible] Settings.apps Settings.means Settings.elimination
attribute [local instance] Settings.facts Settings.apps Settings.means Settings.elimination

section
variable [Settings]

/-- A call is an execution of the algorithm of Corollary 9.9: Find with the oracle of (Sampler), stopped after twice the
bound, in the steps that the proof counts; its calls are runs of the circuits of the oracle, by plans on the page `1`
of `book`, or executions of its given programs. -/
@[expose] def Finding (book : Book) (F : Seen certSig) : Prop :=
  ∃ (m : FiltQuery → Supplier.S.Query → ℕ) (read : ∀ x q, BitVec (m x q) → Supplier.S.Answer q),
    ∀ x l o, F x l (some o) → x.Valid ∧ (stopped (x.find Approx.approxN) (2 * Settings.stopping.bound x)).Shown
      (orProgram (.onInputs Settings.stopping.run (read x) fun _ => book.1 1) .framed) l (some o)

/-- `P` executes this algorithm. -/
@[expose] def Filtering (P : Prog Empty Empty) : Prop := ∃ books : Books, ∀ (Λ : ModuleLattice) κ, 1 ≤ κ →
  Performs P κ Λ.data ((Alg.ask (S := certSig) Λ.query).bind fun o => .pure (o.map Λ.plain))
    (Finding (books [κ] (enc (Λ.n, Λ.k))))

/-- Theorem A (b), Corollary 24.8, Corollary 9.9, of programs that execute this algorithm and Verify. -/
@[expose] def Filters (P V : Prog Empty Empty) (C : ℕ) : Prop := Verifier V C ∧ Filtration P V C ∧ Filtering P

/-- A call is such an execution, of whose output the chain is kept. -/
@[expose] def Trying (book : Book) (F : Seen trySig) : Prop :=
  ∃ G, Finding book G ∧ ∀ x l o, F x l (some o) → ∃ r, G x l (some r) ∧ o = r.map Prod.fst

/-- Given `x`, an output, and the string of Corollary 9.11 (b), whose queries are nonzero module lattices, `V` executes
the verification for `t`. -/
@[expose]
def Checks {α β : Type} [Enc α] [Enc β] (V : Prog Empty Empty) (x : α) (q₀ : ℕ) (t : Alg filtSig β) : Prop :=
  ∀ y (l : List (Recorded FiltQuery.Cert)), l.length ≤ q₀ → (∀ e ∈ l, filtrationProblem.IsInstance e.1) →
    RunsText V (x, y, bitsOf l) (check verifying t (y, l))

/-- `P` executes the algorithm of Corollary 9.11 for `t`, which asks at most `q₀` queries, and `V` the verification. -/
@[expose] def Queries {α β : Type} [Enc α] [Enc β] (P V : Prog Empty Empty) (κ : ℕ) (x : α) (q₀ : ℕ)
    (t : Alg filtSig β) (book : Book) : Prop :=
  Performs P κ x (reported (π := fun _ => List Bool) (fun y => .ask (S := certSig) y) q₀ t) (Finding book) ∧
    Checks V x q₀ t

/-- With the filtration oracle `t` terminates and returns `y`; it asks at most `q₀` queries, all nonzero module
lattices. -/
@[expose] def ReturnsAsking {α : Type} (t : Alg filtSig α) (q₀ : ℕ) (y : α) : Prop :=
  ∀ f, (∀ x, filtrationProblem.IsInstance x → filtrationProblem.IsSolution x (f x)) →
    t.expected (fun x => {.pure (f x)}) 0 ≠ ⊤ ∧ t.Out (Alg.graph f) y ∧
      ∀ n, ∀ r ∈ (t.run (.fresh (.pure <| f ·)) n [] 0).support,
        r.history.length ≤ q₀ ∧ ∀ e ∈ r.history, filtrationProblem.IsInstance e.1

/-- The calls have zero error, as the executions of the algorithm of Corollary 9.9 have: whatever came before,
«failure» has probability at most `1/2`, and Verify accepts every other answer. -/
@[expose] def ZeroError (O : certSig.Oracle) : Prop := ∀ h x, filtrationProblem.IsInstance x →
  O h x none ≤ 1 / 2 ∧ ∀ r, O h x (some r) ≠ 0 → (verifying (S := noInterface) ⟨x, r⟩).Out ⊤ true

/-- Whatever came before, the answer to a call has the law of one of the circuits or programs that are run for it. -/
@[expose] def AnswersByRuns (K : Supplier.S.Oracle) : Prop :=
  ∀ h q, (answerLaws Settings.stopping.run q).Nonempty → K h q ∈ answerLaws Settings.stopping.run q

/-- Corollary 9.9, as a text: the algorithm terminates, and calls that are answered by its executions have zero
error. -/
@[expose] def FindHasZeroError : Prop :=
  let find (x : FiltQuery) := stopped (x.find Approx.approxN) (2 * Settings.stopping.bound x)
  (∀ x K, x.Valid → 1 ≤ x.k → AnswersByRuns K → (find x).chance K .univ = 1) ∧ ∀ O : certSig.Oracle,
    (∀ past x, x.Valid → 1 ≤ x.k → ∃ K, AnswersByRuns K ∧ (find x).Distributed K (O past x)) → ZeroError O

/-- Corollary 9.11 for ANY algorithm `t` with a filtration oracle, as a text. (a) The output is that of `t` or, with
probability at most `1/2`, «failure». (b) It passes the verification, with the answers and certificates that are
returned, and no other output does. -/
@[expose] def AnyAlgorithm : Prop :=
  ∀ (α : Type) (t : Alg filtSig α) (q₀ : ℕ) (y : α) (O : certSig.Oracle), 1 ≤ q₀ → ReturnsAsking t q₀ y → ZeroError O →
    let u := queried (π := fun _ => List Bool) (fun x => .ask (S := certSig) x) q₀ t
    u.chance O {none} ≤ 1 / 2 ∧
      u.chance O {o | ∀ z ∈ o, z.1 = y ∧ (check (S := noInterface) verifying t z).Out ⊤ true} = 1 ∧
      ∀ z, (check (S := noInterface) verifying t z).Out ⊤ true → z.1 = y

/-- `P` executes the algorithm of Corollary 9.11 for `t` and puts out what `f` reads from the result. -/
@[expose]
def QueriesRead {α β γ : Type} [Enc α] [Enc γ] (P : Prog Empty Empty) (κ : ℕ) (x : α) (q₀ : ℕ) (t : Alg filtSig β)
    (f : β → Option γ) (book : Book) : Prop :=
  Performs P κ x ((reported (π := fun _ => List Bool) (fun y => .ask (S := certSig) y) q₀ t).bind
    fun o => .pure (o.bind fun y => f y.1)) (Finding book)

/-- The quantum algorithm in the format of `PerformsTold`; after «failure» nothing is written. -/
@[expose]
def QueriesTold (P : Prog Empty Empty) (ps : List ℕ) (L₀ q₀ : ℕ) (t : List Bool → Alg filtSig (List Bool)) : Prop :=
  PerformsTold P ps L₀ (fun x => (queried (π := fun _ => List Bool) (fun y => .ask (S := certSig) y) q₀ (t x)).bind
    fun o => .pure (o.elim [] Prod.fst)) Finding

/-- Given the further input for the query `x`, the number `β` and a coset in `κ` words, `A` executes the decoder of
Theorem B (d) within `T` steps; its output has fewer than `κ` bits. -/
@[expose] def Decodes [lam0Task.Method] (A : Prog Empty Empty) (books : Books) (x : DgsQuery) (β κ T : ℕ) : Prop :=
  (∀ y : Regev.Words x.r (x.step β).errWidth, bitSize y < κ) ∧ ∀ t, bitSize (x.further, UnaryNumber.mk β, t) ≤ 64 * κ ∧
    HaltsOn A [κ] (toWords (DgsQuery.input β κ x.further t)) T ∧
      Performs A κ (x.further, UnaryNumber.mk β, t) (x.scaled β t) (Trying (books [κ] (enc (x.n, x.r / x.n))))

/-- ONE program `A` for the decoder of Theorem B (d), and the circuits `D` that simulate it (Lemma 13.1); chosen
before the input. -/
structure Decoder where
  [method : lam0Task.Method]
  quick : QuickLam0
  A : Prog Empty Empty
  D : CircuitSizes → Common.QuantumCircuit
  printed : AsPrinted A D
  simulates : Simulates A D
  /-- the input register has `κ = (β + 2)^e` words, the output register `κ` qubits -/
  e : ℕ
  /-- the number `T` of Lemma 13.1, for ring degree `n`, rank `k` and `κ` words -/
  T : ℕ → ℕ → ℕ → ℕ
  /-- it is at most `2^(C log² m_*) β^C` -/
  T_le : ∃ C, ∀ n k κ, 1 ≤ n → 1 ≤ κ → T n k κ ≤ steps C n (k + 1) κ
  /-- the plans of the circuits that `A` runs -/
  books : Books

/-- `y` is an input of Theorem B (d). -/
@[expose] def IsDgsInput (y : DgsQuery) : Prop := ∃ (Λ : ModuleLattice) (c : Fin Λ.r → ℚ) (ε sq : ℚ) (s : ℝ),
  y = ⟨Λ.n, Λ.r, Λ.query.q, c, ε, sq⟩ ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ s ^ 2 = sq ∧
    minWidth ε Λ.r * determinantSmoothing (spannedLattice Λ.b) ≤ s

/-- A call is a run of the circuit of Theorem B (d): a member of `D` is put into Construction B.1. The query is an
input of the theorem; the circuit serves all inputs with its parameters that are not longer. Its plan is on the page
`0`. -/
@[expose] def Drawing (δ : Decoder) (book : Book) (F : Seen dgsSig) : Prop :=
  letI := δ.method
  ∀ x, let κ := (leafCount x + 2) ^ δ.e
    let T := δ.T x.n (x.r / x.n) κ
    ∃ out n read, ∀ l o, F x l (some o) →
    (∀ d : DgsQuery.Inputs IsDgsInput x.n x.r (leafCount x) x.ε,
      Decodes δ.A δ.books (.of x.n x.ε d.1) (leafCount x) κ T) ∧ DgsQuery.Reads out ∧
    ∃ R ∈ x.onInput κ (δ.D ([⟨κ⟩], ⟨64 * κ⟩, ⟨T⟩, ⟨κ⟩)) IsDgsInput out,
      (R.following (R.lookUp (book.1 0)) (m := n) read).framed l (some o)

/-- Calls of both kinds. -/
@[expose] def TryingDrawing (δ : Decoder) (book : Book) (F : Seen Both) : Prop :=
  (Trying book fun x => F (.inl x)) ∧ Drawing δ book fun x => F (.inr x)

end

/-- «The algorithm of Corollary 9.9», for a statement that does not name it: settings for which the corollary holds.
They are chosen once, before the input. -/
class Choices extends Settings where
  filters : ∃ P V C, Filters P V C

variable [Settings] (P V : Prog Empty Empty) (C : ℕ)

/-- Corollary 9.11 for a given program `A` with a filtration oracle, which is told `u`, is given `x` and, when it is
answered correctly, asks at most `q₀` nonzero module lattices of ring degree at most `n` and rank at most `k`; the input
holds `u` and `q₀` in unary. That `P` is given `n`, `k` excludes no `A`: the number of bits of a query of `A` is a bound
for both. They serve the bound for the time, which is not part of the printed statement; `k ≥ 2` is no restriction on a
bound. The steps of `A` and the words in which its queries and answers are written are bounded by polynomials in `u` and
the length of `x` (`Common.Bounded`); `u` is arbitrary. -/
@[expose] def Answering (A : Common.PolyOracleProgram) : Prop := ∃ books : Books,
  ∀ (x : BinaryTree) (n k u q₀ κ : ℕ) (good : BinaryTree → Prop), 1 ≤ n → 2 ≤ k → 1 ≤ q₀ → 1 ≤ κ →
    A.ComputesOn u x filtrationProblem (fun y => filtrationProblem.IsInstance y ∧ y.n ≤ n ∧ y.k ≤ k) q₀ good →
      SolvesVerifiably P V C κ (x, n, k, UnaryNumber.mk u, UnaryNumber.mk q₀) (steps C n k κ) (certBits C n k κ)
        1 good ∧ ∃ t : Alg filtSig BinaryTree, A.RunPlain u x filtrationProblem t ∧
          Queries P V κ (x, n, k, UnaryNumber.mk u, UnaryNumber.mk q₀) q₀ t (books [κ] (enc (n, k)))

variable (δ : Decoder)

/-- Proof of Theorem B (a): Corollary 9.11 for the algorithm of Corollary 11.17. The plans depend on `γ` through
`⌈1/(γ - 1)⌉`, from which a bound for `J` is computed; for each `J` this number has at most three values. -/
@[expose] def DecodingText : Prop := ∃ (_ : gapTask.Method) (books : Books), QuickGap ∧
  ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (γ : ℚ) κ, 1 < γ → 1 ≤ κ →
  Queries P V κ (Λ.data, t, γ) (2 + Λ.n.log2) (decodeBelow Λ.n Λ.query.q t γ)
    (books [κ] (enc (Λ.n, Λ.k, ⌈1 / (γ - 1)⌉₊)))

/-- Proof of Theorem B (b); Proposition 13.5 (a) -/
@[expose] def SIVPText [denseTask.Method] : Prop := ∃ books : Books, ∀ (Λ : ModuleLattice) κ,
  Performs P κ Λ.data (sivp Λ.n Λ.query.q) (TryingDrawing δ (books [κ] (enc (Λ.n, Λ.k))))

/-- Proof of Theorem B (c) -/
@[expose] def CVPText [denseTask.Method] [halfGapTask.Method] : Prop := ∃ books : Books,
  ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) κ,
  Performs P κ (Λ.data, t) (cvp Λ.n Λ.query.q t) (TryingDrawing δ (books [κ] (enc (Λ.n, Λ.k))))

/-- Proof of Theorem B (d) -/
@[expose] def DGSText : Prop := ∃ books : Books,
  ∀ (Λ : ModuleLattice) (c : Fin Λ.r → ℚ) (ε sq : ℚ) (s : ℝ) κ, 0 < ε → ε ≤ 1 / 2 → s ^ 2 = sq →
  minWidth ε Λ.r * determinantSmoothing (spannedLattice Λ.b) ≤ s → Performs P κ (Λ.data, c, ε, sq)
    ((Alg.ask (S := dgsSig) ⟨Λ.n, Λ.r, Λ.query.q, c, ε, sq⟩).bind fun y => .pure (some y))
    (Drawing δ (books [κ] (enc (Λ.n, Λ.k))))

/-- Proof of Corollary 13.2 (a) -/
@[expose] def ShortVectorsText [denseTask.Method] : Prop := ∃ books : Books,
  ∀ (Λ : ModuleLattice) (a : ℕ) (L : ℚ) (l : ℝ) κ, 1 ≤ a →
  l ^ (2 * a) = L → determinantSmoothing (spannedLattice Λ.b) ≤ l →
    Performs P κ (Λ.data, List.replicate a false, L) (shortVectors Λ.n Λ.query.q a L)
      (Drawing δ (books [κ] (enc (Λ.n, Λ.k))))

/-- Proof of Corollary 13.2 (b) -/
@[expose] def CloseVectorText [denseTask.Method] : Prop := ∃ books : Books,
  ∀ (Λ : ModuleLattice) (a : ℕ) (L : ℚ) (l : ℝ) (t : Fin Λ.r → ℚ) κ,
  1 ≤ a → l ^ (2 * a) = L → determinantSmoothing (spannedLattice Λ.b) ≤ l →
    Performs P κ (Λ.data, List.replicate a false, L, t) (closeVector Λ.n Λ.query.q a L t)
      (Drawing δ (books [κ] (enc (Λ.n, Λ.k))))

/-- After Example 13.3: Corollary 9.11 for the algorithm that computes `𝖫`. -/
@[expose] def BoundText [halfGapTask.Method] : Prop := ∃ books : Books,
  ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) κ, 1 ≤ κ →
  Queries P V κ (Λ.data, t) (Λ.k + 1) (cvpBound Λ.n Λ.query.q t) (books [κ] (enc (Λ.n, Λ.k + 1)))

/-- Proof of Theorem C (a); the plans depend on `γ₀` as in `DecodingText`. -/
@[expose] def ListText [MLWE.radiusTask.Method] : Prop := ∃ books : Books, ∀ (p : Samples) κ, 1 ≤ κ →
  Queries P V κ p.data (1 + p.1.n.log2) p.text (books [κ] (enc (p.1.n, p.1.k, ⌈1 / (p.1.γ₀ - 1)⌉₊)))

/-- Proof of Theorem C (b); the plans depend on `γ₀` as in `DecodingText`. -/
@[expose] def SecretText [MLWE.radiusTask.Method] : Prop := ∃ books : Books, ∀ (p : AllSamples) κ, 1 ≤ κ →
  Queries P V κ p.data (1 + p.1.n.log2) p.text (books [κ] (enc (p.1.n, p.1.k, ⌈1 / (p.1.γ₀ - 1)⌉₊)))

/-- Proof of Theorem 9.1 -/
@[expose] def NormalFormText [MLWE.radiusTask.Method] : Prop := ∃ books : Books,
  ∀ (a D m q : ℕ) (A : Rows (m * D) (2 ^ a)) (b : Rows m (2 ^ a)) κ, 1 ≤ D → 1 ≤ m → 2 ≤ q →
    QueriesRead P κ (2 ^ a, D, m, q, A, b) (1 + a)
      ((MLWE.searchText (MLWE.matOfRows q A) (Negacyclic.reduceVector q (Negacyclic.ofRows b))).bind fun p =>
        .pure (MLWE.rowsOf p)) some
      (books [κ] (enc (2 ^ a, D + m + 1)))

/-- The same on tables of words -/
@[expose] def SearchText [MLWE.radiusTask.Method] : Prop := ∀ a κ D m, 1 ≤ D → 1 ≤ m →
  QueriesTold P [2 ^ a, κ, D, m] ((2 ^ a + κ + D + m + 2) ^ 4) (1 + a) (MLWE.search a κ D m)

/-- Proof of Theorem D (a) -/
@[expose] def SolutionText : Prop := ∃ (_ : SIS.widthsTask.Method) (books : Books), QuickWidths ∧
  ∀ (a d k q : ℕ) (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)) κ, 1 ≤ d → d < k → 2 ≤ q →
    Performs P κ (q, A) (SIS.find A) (TryingDrawing δ (books [κ] (enc (2 ^ a, k))))

/-- The same on tables of words -/
@[expose] def SISText : Prop := ∃ _ : SIS.widthsTask.Method, QuickWidths ∧ ∀ a κ d k, 1 ≤ d → d < k →
  PerformsTold P [2 ^ a, κ, d, k] (max (κ * (1 + d * k * 2 ^ a)) ((κ + k * 2 ^ a) * (k * 2 ^ a))) (SIS.sisText a κ d k)
    (TryingDrawing δ)

/-- Corollary 13.8, by the algorithm of Theorem D (b) -/
@[expose] def LineText : Prop := ∃ books : Books, ∀ (a q : ℕ) (h : Fin (2 ^ a) → ℤ) κ, 2 ≤ q →
  Performs P κ (2 ^ a, q, h) (NTRU.lineText a q h) (Trying (books [κ] (enc (2 ^ a, 2))))

/-- Told `n = 2^a` and `κ`, `P` executes the algorithm of Corollary 9.11 for `t a κ`; input and output have at most
`Q (n + κ + 2)²` words. -/
@[expose] def FamilyText (Q : ℕ) (t : ℕ → ℕ → List Bool → Alg filtSig (List Bool)) : Prop :=
  ∀ a κ, 1 ≤ κ → QueriesTold P [2 ^ a, κ] (Q * (2 ^ a + κ + 2) ^ 2) (1 + a) (t a κ)

section
open MLWE
variable [radiusTask.Method] (P : ℕ → Prog Empty Empty)

/-- Section 12.5, in byte formats: key recovery in the families of ML-KEM-512, -768, -1024. -/
@[expose] def KeyTextsInFamilies : Prop :=
  FamilyText (P 2) 16 (KEM.keyText 2 3 (291 / 200) (1 / 64)).onInput ∧
  FamilyText (P 3) 25 (KEM.keyText 3 2 (137 / 100) (1 / 10)).onInput ∧
  FamilyText (P 4) 36 (KEM.keyText 4 2 (1271 / 1000) (1 / 256)).onInput

/-- Message recovery in these families. -/
@[expose] def MessageTextsInFamilies : Prop :=
  FamilyText (P 2) 16 (KEM.messageText 2 3 2 4 (193 / 150) (171 / 125) (1 / 80)).onInput ∧
  FamilyText (P 3) 25 (KEM.messageText 3 2 2 4 (193 / 100) (1241 / 1000) (1 / 128)).onInput ∧
  FamilyText (P 4) 36 (KEM.messageText 4 2 2 5 (1387 / 1000) (117 / 100) (1 / 200)).onInput

/-- Key recovery in the families of ML-DSA-44, -65, -87. -/
@[expose] def SigningKeyTextsInFamilies : Prop :=
  FamilyText (P 4) 36 (DSA.keyText 4 4 2 (5620369 / 2) (26 / 25) (1 / 100)).onInput ∧
  FamilyText (P 6) 64 (DSA.keyText 6 5 4 (8430561 / 10) (26 / 25) (1 / 100)).onInput ∧
  FamilyText (P 8) 100 (DSA.keyText 8 7 2 (5620369 / 2) (26 / 25) (1 / 100)).onInput

/-- Beside the paper, as is the next: Module-LWE, one key. -/
@[expose] def ModuleKeyText (P : ℕ → ℕ → ℕ → Prog Empty Empty) : Prop := ∀ D m C : ℕ, 1 ≤ D → 1 ≤ m → 2 ^ (D + m) < C →
  FamilyText (P D m C) (1 + m * D + m + (1 + (D + m))) (keyText D m C)

/-- Module-LWE, the list of all keys. -/
@[expose] def ModuleListText (P : ℕ → ℕ → ℚ → Prog Empty Empty) : Prop := ∀ (D m : ℕ) (C : ℚ), 1 ≤ D → 1 ≤ m → 1 < C →
  ∃ ℓ, FamilyText (P D m C) (1 + m * D + m + (1 + ℓ * (1 + (D + m)))) (listText D m C ℓ)

end

end

end QL.ModuleLattices
