/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import CryptoDefs.Foundations
public import PaperDefs.Common.Probability
public import CryptoDefs.Problem
public import Mathlib.Probability.Distributions.Uniform

/-! # Programs of the machine: time, classes, oracles, solvers, reductions -/

@[expose] public section

/-! ## Words

Objects as inputs and outputs of a program. A program finds the string of its input in words of 64 bits and is told
some numbers, usually the number of these words; it writes a one and the string of its output. -/

namespace QL

open Crypto

variable {α β : Type} [Enc α] [Enc β]

/-- The input has `κ` words, so `64 κ` bits, and begins with the string of `x`. -/
def Gives (κ : ℕ) (input : List Word) (x : α) : Prop :=
  input.length = κ ∧ bitsOf x <+: List.ofFn fun i : Fin (64 * κ) => (wordsNum input).testBit i

/-- The string of `x`, filled up with zeros to whole words. -/
def wordsOf (x : α) : List Word := toWords (BitVec.ofFnLE fun i : Fin (bitSize x) => (bitsOf x)[i])

/-- The word `r` begins with the string of `y`. -/
def Common.Holds {m : ℕ} (r : BitVec m) (y : α) : Prop := bitsOf y <+: bitList r

/-- The result `r` begins with a one and the string of the output `y`. -/
def Says {m : ℕ} (r : BitVec m) (y : β) : Prop := true :: bitsOf y <+: bitList r

/-- Told `ps`, the classical program `P` writes `y` within `N` steps. -/
def Prints (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (N : ℕ) (y : β) : Prop :=
  P.classical ∧ Says (P.result Arity.empty nofun ps input N N) y

namespace Common

open Classical in
/-- The object that the bits spell after a leading one; it is unique if objects are determined by their trees. -/
noncomputable def reading {γ : Type} [Enc γ] (l : List Bool) : Option γ :=
  if h : ∃ y, true :: bitsOf y <+: l then some h.choose else none

end Common

end QL

/-! ## Steps

Runs of a classical program, and its time and memory on a given input. Steps and memory (in words of 64 bits) are
those of the machine; they include the text of the program. Memory counts the cells that differ from the input, the
registers, also those of subprograms in progress, and a record for each call in progress. -/

namespace QL

open Crypto

/-- The configuration from which `Prog.run` starts: `P` at its first instruction, told `ps` and given `input`, with no
exchange and no qubit. -/
noncomputable abbrev _root_.Crypto.Prog.atStart {Ω Ξ : Type} {ar : Arity Ω Ξ} (P : Prog Ω Ξ) (ps : List ℕ)
    (input : List Word) : Prog.Cfg Ω Ξ (Transcript ar) :=
  .start P ps input []

section

variable {Ω : Type} {ar : Arity Ω Empty} {m : ℕ}

/-- The end of a branch, with `m` bits of output. -/
abbrev RunOutcome (ar : Arity Ω Empty) (m : ℕ) : Type := Prog.Outcome Ω Empty (Transcript ar) m

variable [DecidableEq Ω] (P : Prog Ω Empty) (ps : List ℕ) (T : ℕ) (input : List Word)

/-- The branches within `T` steps when `O` gives the answers. -/
noncomputable def runsWith (O : Oracle ar) (m : ℕ) : List (RunOutcome ar m) := P.run ar O nofun ps T input m

variable (ar)

/-- The program is classical; whatever the answers are, it halts within `T` steps. -/
def HaltsWith : Prop := P.classical ∧ ∀ O : Oracle ar, ∀ r ∈ runsWith P ps T input O 0, r.halted ∧ r.cost ≤ T

end

variable {α β : Type} [Enc α] [Enc β]

/-- `P` is classical; whatever the oracles answer, it halts on `x` within `T` steps and `space` words of memory
with an output that is `ok`. It is `told` the number of words of `x`, unless a statement says otherwise. Memory never
exceeds the steps, so `space` is named only where a statement bounds it below the time. -/
def TimeWithOracles {Ω : Type} [DecidableEq Ω] (ar : Arity Ω Empty) (P : Prog Ω Empty) (x : α) (T : ℝ) (ok : β → Prop)
    (told : List ℕ := [(wordsOf x).length]) (space : ℝ := T) : Prop :=
  P.classical ∧ ∃ N : ℕ, ∀ O : Oracle ar, ∀ r ∈ runsWith P told N (wordsOf x) O N,
    r.halted ∧ r.cost ≤ T ∧ r.space ≤ space ∧ ∃ y, ok y ∧ Says r.out y

/-- Deterministic programs: no coin and no oracle. -/
abbrev DeterministicTime (P : Prog Empty Empty) (x : α) (T : ℝ) (good : β → Prop) (space : ℝ := T) : Prop :=
  TimeWithOracles .empty P x T good (space := space)

end QL

/-! ## Deterministic polynomial time -/

namespace QL

open Crypto

section

variable {α β : Type} [Enc α] [Enc β]

/-- Told `κ`, the classical program `V` halts within `(64 κ)^C` steps on every input. -/
def PolyTime (V : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ κ, 1 ≤ κ → ∀ input, HaltsWith .empty V [κ] ((64 * κ) ^ C) input

/-- Given `x` in any number `κ` of words, `V` writes `y` within `(64 κ)^C` steps. -/
def Maps (V : Prog Empty Empty) (C : ℕ) (x : α) (y : β) : Prop :=
  ∀ κ input, Gives κ input x → Prints V [κ] input ((64 * κ) ^ C) y

end

section

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- The program `V` computes `f i` from `x i`, for all `i`, in time `n^C` on inputs of `n` bits. -/
def FPBy (V : Prog Empty Empty) (C : ℕ) (x : ∀ i, α i) (f : ∀ i, β i) : Prop := PolyTime V C ∧ ∀ i, Maps V C (x i) (f i)

/-- `f i` is computed from `x i` in polynomial time. -/
def FP (x : ∀ i, α i) (f : ∀ i, β i) : Prop := ∃ V C, FPBy V C x f

end

end QL

/-! ## Probabilistic polynomial time

A probabilistic algorithm is a deterministic one that reads a random tape. -/

namespace QL.Cryptography

open Crypto

/-- Bit strings. -/
abbrev BitSequence : Type := List Bool

/-- A fair bit. -/
noncomputable def fair : PMF Bool := PMF.uniformOfFintype Bool

/-- `n` fair bits: the uniform law on the strings of length `n`. -/
noncomputable def coins : ℕ → PMF BitSequence
  | 0 => .pure []
  | n + 1 => fair.bind fun b => (coins n).map (b :: ·)

/-- The polynomial `(β + 1)^c` in the number `β` of bits of `x`. -/
def polyIn {α : Type} [Enc α] (c : ℕ) (x : α) : ℕ := ((bitsOf x).length + 1) ^ c

section

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- On the input `x i` and a random tape of `(|x i| + 1)^c` bits, the polynomial-time program `V` has an output of law
`K i`. -/
def PPTBy (V : Prog Empty Empty) (C c : ℕ) (x : ∀ i, α i) (K : ∀ i, PMF (β i)) : Prop :=
  ∃ f : ∀ i, BitSequence → β i,
    FPBy V C (ι := Σ i, {r : BitSequence // r.length = polyIn c (x i)}) (fun p => (x p.1, p.2.1))
      (fun p => f p.1 p.2.1) ∧ ∀ i, K i = (coins (polyIn c (x i))).map (f i)

/-- A probabilistic polynomial-time algorithm whose output on `x i` has the law `K i`. All probabilities of such a law
are dyadic. -/
def PPT (x : ∀ i, α i) (K : ∀ i, PMF (β i)) : Prop := ∃ V C c, PPTBy V C c x K

end

/-- `f n x` is sampled from `1^n` and `x` in probabilistic polynomial time. -/
abbrev PPTInParameter {X Y : ℕ → Type} [∀ n, Enc (X n)] [∀ n, Enc (Y n)] (f : ∀ n, X n → PMF (Y n)) : Prop :=
  PPT (ι := Σ n, X n) (fun p => (unary p.1, p.2)) fun p => f p.1 p.2

end QL.Cryptography

/-! ## The classes P, NP and coNP of promise problems -/

namespace QL.Promise

variable {α : Type} (A : Promise α)

/-- `R` is the problem on pairs `(x, w)` that is left when a witness `w` of at most `(|x| + 2)^c` bits is guessed. -/
def Guesses [Enc α] (R : Promise (α × List Bool)) (c : ℕ) : Prop :=
  (∀ x, A.yes x → ∃ w, w.length ≤ (bitSize x + 2) ^ c ∧ R.yes (x, w)) ∧
    ∀ x, A.no x → ∀ w, w.length ≤ (bitSize x + 2) ^ c → R.no (x, w)

variable [Enc α]

/-- Deterministic polynomial time. -/
def InP : Prop := ∃ f : A.Instances → Bool, FP (fun x => x.1) f ∧ ∀ x, A.Answer x.1 (f x)

/-- Nondeterministic polynomial time. -/
def InNP : Prop := ∃ R c, A.Guesses R c ∧ R.InP

/-- The complement is in NP. -/
def InCoNP : Prop := A.complement.InNP

/-- The language of the strings `code x` of the objects `x` in `A`. -/
def language {ι : Type} (code : ι → List Bool) (A : ι → Prop) : Promise (List Bool) :=
  ofLanguage fun s => ∃ x, A x ∧ s = code x

end QL.Promise

/-! ## Quantum runs

Runs of a program without oracle, which may use qubits: branches, probabilities of outputs, time. -/

namespace QL

open Crypto

/-- The branches of `A`, told `ps`, in the time `T`, with `m` bits of output. -/
noncomputable def runs (A : Prog Empty Empty) (ps : List ℕ) (T : ℕ) (input : List Word) (m : ℕ) :
    List (Prog.Outcome Empty Empty (Transcript Arity.empty) m) :=
  A.run Arity.empty nofun nofun ps T input m

open scoped Classical in
/-- The probability of a `good` output: the total weight of the branches that have one. -/
noncomputable def outputWeight (A : Prog Empty Empty) (ps : List ℕ) (T : ℕ) (input : List Word) {m : ℕ}
    (good : BitVec m → Prop) : ℝ :=
  Prog.haltedPayoff (fun r => if good r.out then 1 else 0) (runs A ps T input m)

section

variable (A : Prog Empty Empty) (ps : List ℕ) (input : List Word)

/-- On `input` the machine never holds more than `s` qubits. -/
def QubitsOn (s : ℝ) : Prop :=
  ∀ fuel, ∀ r ∈ Prog.exec Arity.empty nofun nofun fuel (A.atStart ps input), r.1.bank.W ≤ s

/-- On `input` every branch halts within `T` steps. -/
def HaltsOn (T : ℕ) : Prop := ∀ r ∈ runs A ps T input 0, r.halted ∧ r.cost ≤ T

/-- At most `N` steps and `s` qubits; the probabilities of the sets of outputs satisfy `Φ`. -/
def Within (N s : ℝ) {m : ℕ} (Φ : ((BitVec m → Prop) → ℝ) → Prop) : Prop :=
  QubitsOn A ps input s ∧ ∃ T : ℕ, T ≤ N ∧ HaltsOn A ps input T ∧ Φ (outputWeight A ps T input)

end

variable {α β : Type} [Enc α] [Enc β]

/-- Quantum programs, without coin and oracle: on every branch `P` halts on `x` within `T` steps and holds at most `T`
qubits, and its output is `good` with probability at least `p`. -/
def QuantumTime (P : Prog Empty Empty) (x : α) (T : ℝ) (good : β → Prop) (p : ℝ) : Prop :=
  ∃ m, Within P [(wordsOf x).length] (wordsOf x) T T fun pr : (BitVec m → Prop) → ℝ =>
    p ≤ pr fun r => ∃ y, good y ∧ Says r y

end QL

/-! ## Queries

Programs with a coin (name `none`) and one oracle (name `some none`), in time polynomial in the length of the input
and in a number `u`. The input stands at the beginning of `κ` words; the program is told `κ` and `u`. Queries and
answers are words of a fixed number `W` of bits: a query is the beginning of its word, the rest is zero. Each statement
says what `u` is; mostly it is a formula in the parameters that the program is given. -/

namespace QL

open Crypto

/-- The oracle and the coin. At the end `r` of a run, `r.side.log` lists the coin tosses and `r.side.base.log` the calls
of the oracle, as pairs (query, answer), the latest first. -/
abbrev oracleAndCoin (W : ℕ) : Arity (Adjoin (Adjoin Empty)) Empty := (Arity.empty.adjoin ⟨W, W, 1⟩).withCoin

/-- Programs with a coin and an oracle. -/
abbrev OracleProgram : Type 1 := Prog (Adjoin (Adjoin Empty)) Empty

namespace Common

variable {I : Type} [Enc I] {W : ℕ}

/-- The word `q` is the query `x`. -/
def IsQuery (q : BitVec W) (x : I) : Prop := (bitsOf x).length ≤ W ∧ q = word W (bitsOf x)

/-- The words in `log` are queries, and their list (the latest first) is in `E`. -/
def QueriesIn (E : List I → Prop) (log : List (BitVec W × BitVec W)) : Prop :=
  ∃ l, List.Forall₂ (fun e y => IsQuery e.1 y) log l ∧ E l

/-- A program with the exponents of its bounds: a power of `κ + u + 2` for the words of queries, answers and output,
and a power of `64 κ + u + 2` for the steps. -/
structure Bounded (Ω : Type) : Type 1 where
  prog : Prog Ω Empty
  (widthExponent timeExponent : ℕ)

/-- The number of bits of queries, answers and output. -/
def Bounded.width {Ω : Type} (P : Bounded Ω) (κ u : ℕ) : ℕ := 64 * (κ + u + 2) ^ P.widthExponent

/-- The bound for the steps. -/
def Bounded.time {Ω : Type} (P : Bounded Ω) (κ u : ℕ) : ℕ := (64 * κ + u + 2) ^ P.timeExponent

/-- Classical programs with a coin and an oracle. -/
abbrev PolyOracleProgram : Type 1 := Bounded (Adjoin (Adjoin Empty))

end Common

end QL

/-! ### Non-adaptive queries -/

namespace QL.Common

/-- The queries do not depend on the answers: two runs on `x`, with any two oracles, make the same queries if the coins
of one are the first coins of the other. (`side.log` lists the coins and `side.base.log` the queries, the latest first;
a run of weight zero does not occur.) -/
def PolyOracleProgram.IgnoresAnswers {Input : Type} [Enc Input] (P : PolyOracleProgram) (u : ℕ) (x : Input) : Prop :=
  ∀ κ input, Gives κ input x → ∀ O O' : Crypto.Oracle (oracleAndCoin (P.width κ u)),
    let runs (O : Crypto.Oracle _) := runsWith P.prog [κ, u] (P.time κ u) input O (P.width κ u)
    ∀ r ∈ runs O, ∀ r' ∈ runs O', r.weight ≠ 0 → r'.weight ≠ 0 →
      r.side.log.map (·.2) <:+ r'.side.log.map (·.2) → r.side.base.log.map (·.1) = r'.side.base.log.map (·.1)

end QL.Common

/-! ## Oracle laws

Oracles whose answers are drawn from laws that may depend on all that precedes. -/

namespace QL

open Crypto Filter Topology
open scoped ENNReal

section

variable {Ω : Type} {ar : Arity Ω Empty} {m : ℕ}

/-- The law of the answer of each oracle to a query, after given exchanges. -/
abbrev OracleLaw (ar : Arity Ω Empty) : Type :=
  Transcript ar → ∀ o, BitVec (ar.inLen o) → PMF (BitVec (ar.outLen o))

/-- The probability of the answers in a list of exchanges, the latest first. -/
noncomputable def OracleLaw.chance (K : OracleLaw ar) : Transcript ar → ℝ≥0∞
  | [] => 1
  | ⟨o, q, a⟩ :: t => K.chance t * K t o q a

/-- The coin returns a uniform word; the other oracles answer as `K` says. -/
noncomputable def OracleLaw.withCoin
    (K : Transcript ar.withCoin → ∀ o, BitVec (ar.inLen o) → PMF (BitVec (ar.outLen o))) : OracleLaw ar.withCoin
  | _, none, _ => PMF.uniformOfFintype Word
  | t, some o, q => K t o q

variable [DecidableEq Ω] (K : OracleLaw ar) (P : Prog Ω Empty) (ps : List ℕ) (T : ℕ) (input : List Word)

open Classical in
/-- The mean of `f` over the runs that halt within `T` steps, by the lists `t` of exchanges and their probabilities:
for a classical program each list fixes a run. It is `0` for other programs. -/
noncomputable def OracleLaw.mean (f : RunOutcome ar m → ℝ≥0∞) : ℝ≥0∞ :=
  if P.classical then ∑' t, K.chance t * ⨆ O, ((runsWith P ps T input O m).map fun r =>
    if r.side = t then .ofReal r.weight * f r else 0).sum else 0

open Classical in
/-- The probability of halting within `T` steps with an end in `A`. -/
noncomputable def OracleLaw.prob (A : RunOutcome ar m → Prop) : ℝ≥0∞ :=
  K.mean P ps T input fun r => if A r then 1 else 0

/-- The program halts with probability one. -/
def OracleLaw.Terminates : Prop := Tendsto (fun T => K.prob (m := 0) P ps T input ⊤) atTop (𝓝 1)

end

/-- The law of the answer of the oracle to a query after given exchanges. -/
abbrev AnswerLaw (W : ℕ) : Type := Transcript (oracleAndCoin W) → BitVec W → PMF (BitVec W)

variable {W : ℕ}

/-- The fair coin and the oracle `κ`. -/
noncomputable def AnswerLaw.law (κ : AnswerLaw W) : OracleLaw (oracleAndCoin W) := .withCoin fun | t, none => κ t

namespace Common

variable {I : Type} {O : I → Type}

/-- For each query, the laws that the answer may have (`none`: an answer that cannot be read). -/
abbrev OracleClass (I : Type) (O : I → Type) : Type := ∀ x, Set (PMF (Option (O x)))

/-- Every query has an answer: an oracle of `L` exists. -/
class OracleClass.Total (L : OracleClass I O) : Prop where
  nonempty : ∀ x, (L x).Nonempty

end Common

end QL

/-! ## Programs with oracles

Classical programs that ask a randomized oracle. An answer is read up to the width `W` of the words. -/

namespace QL.Common

open Crypto
open scoped ENNReal

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] {W : ℕ}

/-- The algorithm `D`, which always answers, as an oracle. -/
def asOracle {X Y : Type} (D : X → PMF Y) : OracleClass X fun _ => Y := fun x => {(D x).map some}

/-- After every history, the law of the answer to `x` is one of `L x`, as far as answers fit into `W` bits. -/
def Obeys (K : AnswerLaw W) (L : OracleClass I O) : Prop :=
  ∀ t q x, IsQuery q x → ∃ μ ∈ L x, ∀ y : O x, (bitsOf y).length ≤ W →
  (K t q).toOuterMeasure {a | Holds a y} = μ (some y)

section

variable (P : PolyOracleProgram) (u : ℕ) (x : α)

/-- Told `u` and given `x`, the classical algorithm `P` runs in time polynomial in `u` and the length of the input, for
every oracle. -/
abbrev PolyOracleProgram.Halts : Prop :=
  ∀ κ input, Gives κ input x → HaltsWith (oracleAndCoin (P.width κ u)) P.prog [κ, u] (P.time κ u) input

/-- The probability that `P`, told `u` and given `input`, halts in time with an end in `A` when the oracle is `K`. -/
noncomputable def PolyOracleProgram.prob {κ : ℕ} (input : List Word) (K : AnswerLaw (P.width κ u))
    (A : RunOutcome (oracleAndCoin (P.width κ u)) (P.width κ u) → Prop) : ℝ≥0∞ :=
  K.law.prob P.prog [κ, u] (P.time κ u) input A

/-- Told `u` and given `x`, with an oracle of `L`, `P` halts in time with the list of its queries in `E`, with
probability one. -/
def PolyOracleProgram.Asks (L : OracleClass I O) (E : List I → Prop) : Prop :=
  ∀ κ input, Gives κ input x → ∀ K : AnswerLaw (P.width κ u), Obeys K L →
    P.prob u input K (fun r => QueriesIn E r.side.base.log) = 1

/-- Told `u` and given `x`, with an oracle of `𝒦`, the law `μ` of the output of `P` (`none`: no output) satisfies
`Φ`. -/
def PolyOracleProgram.Outputs (𝒦 : ∀ {W}, AnswerLaw W → Prop) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ κ input, Gives κ input x → ∀ K : AnswerLaw (P.width κ u), 𝒦 K →
    ∃ μ, Φ μ ∧ ∀ y, P.prob u input K (Says ·.out y) = μ (some y)

/-- `P` halts in time. Each query has a law in `L`, so oracles of `L` exist if queries and answers are determined by
their trees; with each of them it makes at most `Q` queries, all `ok`, and the law of its output satisfies `Φ`. -/
structure PolyOracleProgram.Runs (L : OracleClass I O) (ok : I → Prop) (Q : ℕ∞) (Φ : PMF (Option γ) → Prop) : Prop where
  halts : P.Halts u x
  total : L.Total
  calls : P.Asks u x L fun l => l.length ≤ Q ∧ ∀ y ∈ l, ok y
  output : P.Outputs u x (Obeys · L) Φ

/-- With an oracle of `L`, the prices `p` of the queries add up to at most `Q`. -/
def PolyOracleProgram.Spends (L : OracleClass I O) (p : I → ℕ) (Q : ℕ) : Prop := P.Asks u x L fun l => (l.map p).sum ≤ Q

end

end QL.Common

/-! ## Queries and answers bit by bit

Such programs need not know how long an answer may be.

The oracle takes one machine word (64 bits) and returns one word; a word holds a bit or none (`Letter.bit`). The
program sends the string of its query, one bit a call. Then it calls with no bit, and each such call fetches the next
bit of the string of the answer; a reply without a bit ends the answer. The calls so far are a list of pairs (word
sent, word returned), the latest first. `L` gives for each query the laws that its answer may have. -/

namespace QL.Common.Letter

open Crypto

variable {I α : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α]

open Classical in
/-- The object whose string is `l`, if there is one; it is unique if objects are determined by their trees. -/
noncomputable def read (l : List Bool) : Option α := if h : ∃ y : α, bitsOf y = l then some h.choose else none

open Classical in
/-- The bit in a word. -/
noncomputable def bit (a : Word) : Option Bool :=
  if Holds a (some true) then some true else if Holds a (some false) then some false else none

/-- The bits that have been sent and fetched since the last message ended; the latest call is the first in the list. -/
noncomputable def pending : List (Word × Word) → List Bool × List Bool
  | [] => ([], [])
  | e :: log => (bit e.1).elim ((bit e.2).elim ([], []) fun b => ((pending log).1, (pending log).2 ++ [b]))
      fun b => ((pending log).1 ++ [b], [])

/-- Each answer to a query `x` has at most `u x` bits, and when it ends it is possible for a law in `L x`. -/
def AnswersFit (L : OracleClass I O) (u : I → ℕ) (log : List (Word × Word)) : Prop :=
  ∀ e earlier x, e :: earlier <:+ log → bit e.1 = none → (pending earlier).1 = bitsOf x →
    (bit e.2).elim (∃ μ ∈ L x, read (pending earlier).2 ∈ μ.support) fun _ => (pending earlier).2.length < u x

/-- Whenever a bit is fetched, the bits that have been sent spell a query that is `ok`. -/
def QueriesSpelled (ok : I → Prop) (log : List (Word × Word)) : Prop :=
  ∀ e earlier, e :: earlier <:+ log → bit e.1 = none → ∃ y, ok y ∧ (pending earlier).1 = bitsOf y

open Classical in
/-- The queries of a run: the bits that have been sent at each call that begins an answer, the latest first. -/
noncomputable def queriesMade : List (Word × Word) → List (List Bool)
  | [] => []
  | e :: log => (if bit e.1 = none ∧ (pending log).2 = [] then [(pending log).1] else []) ++ queriesMade log

end QL.Common.Letter

/-! ### Randomized oracles that answer bit by bit -/

namespace QL.Common.Letter

open Crypto
open scoped ENNReal

variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)]

/-- The probability that calls that fetch, after the exchanges `t`, return the given bits and then the end. -/
noncomputable def answerProbability (K : AnswerLaw 64) : Transcript (oracleAndCoin 64) → List Bool → ℝ≥0∞
  | t, [] => (K t (word 64 (bitsOf (none : Option Bool)))).toOuterMeasure {a | bit a = none}
  | t, b :: l => ∑' a, K t (word 64 (bitsOf (none : Option Bool))) a *
      if bit a = some b then answerProbability K (⟨some none, word 64 (bitsOf (none : Option Bool)), a⟩ :: t) l else 0

/-- In every history that can occur, the answers that have ended are possible for `L`, also where a caller breaks a
message off. After every history, the answer to `x` ends with probability one, and its law is one of `L x`. -/
def AnswersByLetters (K : AnswerLaw 64) (L : OracleClass I O) : Prop :=
  (∀ t, K.law.chance t ≠ 0 → ∃ u, AnswersFit L (fun _ => u) t.base.log) ∧ ∀ t x, pending t.base.log = (bitsOf x, []) →
    ∑' l, answerProbability K t l = 1 ∧ ∃ μ ∈ L x, ∀ y, answerProbability K t (bitsOf y) = μ (some y)

end QL.Common.Letter

/-! ## Solvers

Randomized functions without state as solvers; `none` is an answer that cannot be read. A test always answers: it is
a function `X → PMF Bool` (`Common/Probability`). -/

namespace QL.Common

/-- A randomized function: the law of the answer to each query. -/
abbrev RandomFunction (I : Type) (O : I → Type) : Type := ∀ x, PMF (Option (O x))

variable {I : Type} {O : I → Type}

/-- The probability that an answer with the law `μ` is a solution of `x`. -/
noncomputable def Search.wins (A : Search I O) (x : I) (μ : PMF (Option (O x))) : ℝ :=
  μ.prob {o | ∃ y ∈ o, A.IsSolution x y}

/-- `𝒪` answers every instance of `A` by a solution with probability at least `p` (a solver: `p = 2/3`). -/
def RandomFunction.Solves (𝒪 : RandomFunction I O) (A : Search I O) (p : ℝ) : Prop :=
  ∀ x, A.IsInstance x → p ≤ A.wins x (𝒪 x)

/-- Some oracle solves `A` with probability `p`, and `Φ` holds of every such oracle. -/
def Search.ForSolvers (A : Search I O) (p : ℝ) (Φ : RandomFunction I O → Prop) : Prop :=
  (∃ 𝒪 : RandomFunction I O, 𝒪.Solves A p) ∧ ∀ 𝒪 : RandomFunction I O, 𝒪.Solves A p → Φ 𝒪

/-- The success probability on random instances with the law `ν`. -/
noncomputable def RandomFunction.success (𝒪 : RandomFunction I O) (A : Search I O) (ν : PMF I) : ℝ :=
  (ν.bind fun x => (𝒪 x).map (⟨x, ·⟩ : _ → Σ x, Option (O x))).prob {z | ∃ y ∈ z.2, A.IsSolution z.1 y}

/-- The test that `𝒪` gives: an answer that cannot be read counts as `0`. -/
noncomputable def RandomFunction.test (𝒪 : RandomFunction I fun _ => Bool) (x : I) : PMF Bool :=
  (𝒪 x).map (·.getD false)

/-- The probability that `𝒪` returns the secret, for a secret of law `σ` and instances of law `ν s`. -/
noncomputable def RandomFunction.finds {I S : Type} (𝒪 : RandomFunction I fun _ => S) (σ : PMF S) (ν : S → PMF I) : ℝ :=
  (σ.bind fun s => ((ν s).bind 𝒪).map (s, ·)).prob {z | z.2 = some z.1}

end QL.Common

/-! ## Randomized functions as oracles; reductions between search problems -/

namespace QL.Common

variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)]

/-- The stateless oracle `𝒪`. -/
def RandomFunction.spec (𝒪 : RandomFunction I O) : OracleClass I O := fun x => {𝒪 x}

variable {I' : Type} {O' : I' → Type} [Enc I'] [∀ x, Enc (O' x)] {β : Type} [Enc β] in
/-- Given the parameters `a` and an instance of `A`, and any stateless oracle that solves `B` (probability `2/3`;
there is one), `P` solves `A` with probability at least `p`. -/
def PolyOracleProgram.Reduces (P : PolyOracleProgram) (u : ℕ) (a : β) (A : Search I O) (B : Search I' O')
    (p : ℝ) : Prop :=
  B.ForSolvers (2 / 3) fun 𝒪 => ∀ x, A.IsInstance x → P.Runs u (a, x) 𝒪.spec ⊤ ⊤ fun μ => p ≤ A.wins x μ

end QL.Common
