/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Socket
public import QLStatement.P01.Text.Apply.Eight
public import QLStatement.P01.Text.Five.SharpCircuits
public import QLStatement.P01.Text.One.Inputs

/-! TRUSTED. Paper 1, Part 5: the algorithms that call one another, down to the four kinds of circuits that they
execute; what it means that a program follows them. -/

public section

namespace QL.Five

open Alg Pair Sampler

/-- Algorithms that construct and execute a circuit. -/
structure Calls (S : Interface) : Type 1 where
  /-- Proposition 38.2 (a) -/
  draw : ∀ q, Alg S (drawSig.Answer q)
  /-- random bits -/
  coin : ∀ n, Alg S (coinSig.Answer n)
  /-- Theorem 36.3 -/
  gen : ∀ q, Alg S (genSig.Answer q)
  /-- Construction 36.4 over Theorem 37.14 -/
  split : ∀ q, Alg S (split2Sig.Answer q)

namespace Calls

variable [Lagrange.Program] {S : Interface} (𝒞 : Calls S)

/-- Proposition 38.2 (b). -/
@[expose]
noncomputable def dual : ∀ q, Alg S (dualSig.Answer q) :=
  answeredBy (S₂ := dualSig) (fun q => Sharp.dual q.G q.ε) 𝒞.draw

/-- Theorem 31.2 (a). -/
@[expose] noncomputable def frames : ∀ q, Alg S (framesSig.Answer q) := answeredBy (S₂ := framesSig) Pair.frames 𝒞.split

/-- One execution of the algorithm of [PT18]. -/
@[expose] noncomputable def squares : ∀ n, Alg S (Lagrange.squaresSig.Answer n) :=
  answeredBy (S₂ := Lagrange.squaresSig) Lagrange.execution 𝒞.coin

/-- Proposition 39.3. -/
@[expose] noncomputable def hull : ∀ q, Alg S (Eight.hullSig.Answer q) :=
  answeredBy (S₂ := Eight.hullSig) (fun q => Eight.hullAlg q.S q.L q.N q.ε) (either 𝒞.dual 𝒞.squares)

/-- Theorem 39.6. -/
@[expose] noncomputable def any : ∀ q, Alg S (Eight.anySig.Answer q) :=
  answeredBy (S₂ := Eight.anySig) (fun q => Eight.anyGens q.ix q.S q.Λ q.Ω q.chain q.Q q.v q.ε) 𝒞.gen

/-- Theorem 31.2 (b). -/
@[expose] noncomputable def summands : ∀ q, Alg S (summandsSig.Answer q) :=
  answeredBy (S₂ := summandsSig) Eight.summands (either 𝒞.hull 𝒞.split)

/-- Theorem 31.1. -/
@[expose]
noncomputable def decompose : ∀ q, Alg S (blocksSig.Answer q) := answeredBy (S₂ := blocksSig) Eight.decompose 𝒞.summands

/-- Theorem 31.4. -/
@[expose] noncomputable def groups : ∀ q, Alg S (groupsSig.Answer q) := answeredBy (S₂ := groupsSig) Pair.groups 𝒞.gen

/-- Theorem 38.3 (d). -/
@[expose] noncomputable def units (q : Sharp.UnitsQuery) : Alg S (Sharp.unitsSig.Answer q) :=
  (Sharp.units q).subst 𝒞.frames

end Calls

/-- The four kinds of circuits. -/
abbrev circuitSig : Interface := (drawSig ⊞ coinSig) ⊞ (genSig ⊞ split2Sig)

/-- Their numbers. -/
@[expose] def kind : circuitSig.Query → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

/-- Each execution of a circuit is one call. -/
@[expose] def calls : Calls circuitSig where
  draw q := ask (S := circuitSig) (.inl (.inl q))
  coin n := ask (S := circuitSig) (.inl (.inr n))
  gen q := ask (S := circuitSig) (.inr (.inl q))
  split q := ask (S := circuitSig) (.inr (.inr q))

variable [Means] [Sines] [∀ r ν, (smithTask r ν).Method]

/-- The circuit of Theorem 36.3, with the length of the query as `β`. -/
@[expose] def genTrials (q : genSig.Query) : Set (InputTrial (genSig.Answer q)) :=
  q.executions (leafCount q.query) q.query.par (·.Valid) (·.generatorsTrial (leafCount q.query))

/-- The decomposition circuit, in the same way. -/
@[expose] def splitTrials (q : split2Sig.Query) : Set (InputTrial (split2Sig.Answer q)) :=
  letI := Four.Sixteenth.compiled
  let β := leafCount (q.1.query, UnaryNumber.mk q.2)
  q.1.executions β (UnaryNumber.mk q.2, q.1.query.par) (·.ValidTwo q.2) fun x => (x.decompositionTrial β q.2).map spans

/-- The circuit of Proposition 38.2 (a) on the input `q`, for the least `k`. -/
@[expose] def drawTrials (q : Draw) : Set (InputTrial (Fin q.m → ℤ)) :=
  letI := Four.Sixteenth.compiled
  let k := Sharp.kForm q.G
  samplersOn (UnaryNumber.mk k) (fun y => IntLat.IsDraw y ∧ Sharp.rankTwo y.G ≤ k - 1) (Sharp.drawDecoding k) q

/-- The circuits that the calls execute. The gate of order `16` in them is the phase shift of the paragraph after
Theorem 37.13 (`Four.Sixteenth.compiled`). -/
@[expose] def circuits : ∀ q, Set (InputTrial (circuitSig.Answer q))
  | .inl (.inl q) => drawTrials q
  | .inl (.inr n) => {(Trial.coins n).closed}
  | .inr (.inl q) => genTrials q
  | .inr (.inr q) => splitTrials q

/-- Told `ps` and given `input`, `P` executes `t` and these circuits, by plans in `book`; the word that it writes
`spells` the output. -/
@[expose]
def Follows (P : Crypto.Prog Empty Empty) (ps : List ℕ) (input : List Crypto.Word) {α : Type} (t : Alg circuitSig α)
    {m : ℕ} (spells : BitVec m → α → Prop) (book : ℕ → Set (List Bool) → Set QAct.Plan) : Prop :=
  RunsOnInputs P ps input circuits t spells book kind

open Program

variable (P : Crypto.Prog Empty Empty) (books : Books) {K α β γ : Type} [Enc K] [Enc α] [Enc β]
  (key : K) (x : α)

/-- Given `x` in `b` bits, `P` executes `t` and these circuits within `N b` steps and `s b` qubits; the plans of the
circuits depend on `b` and `key` only. The output is `ok`, and `good` with probability at least `1 - ε`. -/
@[expose] def Solves (t : Alg circuitSig β) (N s : ℕ → ℝ) (ε : ℚ) (ok good : β → Prop) : Prop :=
  RunsGiven P books (enc key) x circuits kind t N s (OneSided ok good ε)

/-- The same if the output is read off what is written. -/
@[expose] def SolvesAs (t : Alg circuitSig γ) (output : β → γ) (N s : ℕ → ℝ) (ε : ℚ) (ok good : γ → Prop) : Prop :=
  OnWritten x β fun b start =>
    (∃ n read, Program.Executes start P fun l r =>
      t.Shown (.onInputs circuits (m := n) read ((books start.told (enc key)).1 ∘ kind)) l (r.map output)) ∧
    ReturnsWithin start P (N b) (s b) (OneSided (ok <| output ·) (good <| output ·) ε)

/-- As `Solves`, if `none` is written as a zero. -/
@[expose] def Finds (t : Alg circuitSig (Option β)) (N s : ℕ → ℝ) (ε : ℚ) (good : β → Prop) : Prop :=
  OnWritten x (Option β) fun b start => let found := { start with code := (·.elim [false] objectCode) }
    RunsCircuits found P circuits t (books start.told (enc key)).1 kind ∧
      ReturnsWithin found P (N b) (s b) (Succeeds (∃ y ∈ ·, good y) (1 - ε))

end QL.Five
