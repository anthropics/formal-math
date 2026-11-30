/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Expected
public import QLStatement.Base.Tie.Text.Recall
public import QLStatement.Base.Tie.Gauss.Sampling
public import QLStatement.P01.Text.One.Inputs

/-! TRUSTED. The sampling oracle of (Sampler) in Section 9.3 of paper 1, made of the algorithms of Corollary 1.5, and
the stop in Corollary 9.9. -/

public section

namespace QL

open Alg Matrix

/-- The Gram matrices `b`. -/
abbrev GramKey : Type := Σ D : ℕ, Matrix (Fin D) (Fin D) ℤ

/-- What is stored for a Gram matrix. -/
abbrev GramAux (k : GramKey) : Type := Matrix (Fin k.1) (Fin k.1) ℤ

/-- The Gram matrix of an instance. -/
abbrev SamplingInstance.key (I : SamplingInstance) : GramKey := ⟨I.D, I.b⟩

namespace Sampler

/-- Algorithms `𝒜₀`, `𝒜₁` as in (Sampler), and a source of random bits. -/
structure Texts (S : Interface) where
  /-- `𝒜₀`, on a Gram matrix -/
  prep : ∀ k : GramKey, Alg S (GramAux k)
  /-- `𝒜₁`, on a sampling instance and an output of `𝒜₀` -/
  draw : ∀ I : SamplingInstance, GramAux I.key → Alg S (Fin I.D → ℤ)
  /-- `n` random bits -/
  coin : ∀ n, Alg S (coinSig.Answer n)

namespace Texts

variable {S : Interface} (s : Texts S)

/-- The sampling oracle of (Sampler): at the first call with a given Gram matrix `𝒜₀` is executed and its output is
stored; at every call `𝒜₁` is executed on the instance and the stored output. -/
@[expose] def stored (I : SamplingInstance) : Alg (S ⊞ memSig GramKey GramAux) (Fin I.D → ℤ) :=
  (memoized I.key (s.prep I.key)).bind fun X => (Alg.step [9, 5, 1] X).bind fun X =>
    (s.draw I X).inl.bind (.step [9, 5, 2])

/-- The calls to the sampling oracle are answered by the oracle of (Sampler). -/
@[expose] def answer : ∀ q : SamplingAndCoins.Query, Alg (S ⊞ memSig GramKey GramAux) (SamplingAndCoins.Answer q)
  | .inl I => s.stored I
  | .inr n => tick.bind fun _ => (s.coin n).inl

/-- The quantum algorithm that results from an algorithm with a sampling oracle. -/
@[expose] def quantum {α : Type} (t : Alg SamplingAndCoins α) : Alg (S ⊞ memSig GramKey GramAux) α := t.subst s.answer

end Texts

/-- Runs of the circuit of Proposition 7.3, and random bits. -/
abbrev Circuits : Interface := drawSig ⊞ coinSig

/-- The circuits that are run. -/
@[expose] def circuits [Means] [Elimination] : ∀ q : Circuits.Query, Set (InputTrial (Circuits.Answer q)) :=
  Sum.rec Draw.runs fun n => {(Trial.coins n).closed}

/-- The algorithms of Corollary 1.5; in dimension `0` there is nothing to do. -/
@[expose] noncomputable def paper : Texts Circuits where
  prep k := if k.1 = 0 then .pure 0 else (prepare k.2).inl
  draw I X := if I.D = 0 then .pure 0 else (gaussFor I.b X I.S I.c I.eps).inl
  coin n := .ask (S := Circuits) (.inr n)

/-- What the oracle of (Sampler) is made of. -/
class Supplier where
  S : Interface
  /-- the algorithms, inside an algorithm that is stopped after a given number of calls -/
  texts : ℕ → Texts S
  /-- the circuits that answer their calls -/
  circuits : ∀ [Means] [Elimination] q, Set (InputTrial (S.Answer q))
  /-- for calls that are executions of given programs instead: the law of the answer -/
  programLaws : ∀ q, Set (PMF (S.Answer q)) := fun _ => ∅
  /-- … and what is seen of such a call -/
  programSeen : ∀ q, Behavior (Sight .empty) (S.Answer q) := ⊥

/-- Where nothing else is said, these are the algorithms of Corollary 1.5: Lemma 9.6 (c). -/
noncomputable instance Supplier.paper : Supplier :=
  { S := Circuits, texts _ := Sampler.paper, circuits := Sampler.circuits }

open Supplier

variable [Supplier] {α : Type}

/-- The laws of the answers, if the circuits `R` are run. -/
@[expose] def answerLaws (R : ∀ q, Set (InputTrial (S.Answer q))) (q : S.Query) : Set (PMF (S.Answer q)) :=
  InputTrial.laws R q ∪ programLaws q

/-- A call is seen as `D` says, or it is an execution of a given program, with `frame` around it. -/
@[expose] def orProgram (D : Display S (Sight .empty))
    (frame : ∀ {α : Type}, Behavior (Sight .empty) α → Behavior (Sight .empty) α) : Display S (Sight .empty) :=
  D.withCalls fun q l o => D.call q l o ∨ frame (programSeen q) l o

/-- The expected number of calls and rounds of `t` with the oracle of (Sampler) for `T` calls, if the circuits `R` are
run. -/
@[expose] noncomputable def expected (R : ∀ q, Set (InputTrial (S.Answer q))) (t : Alg SamplingAndCoins α) (T : ℕ) :
    ENNReal :=
  (((texts T).quantum t).hosted memHost []).expected (answerLaws R) 0

/-- Corollary 9.9, «More generally»: the algorithm `t` with the oracle of (Sampler), stopped after `T` of the steps that
its proof counts: runs of circuits, executions of given programs, generations of random bits and accesses to the store,
one step each. -/
@[expose] noncomputable def stopped (t : Alg SamplingAndCoins α) (T : ℕ) : Alg S (Option α) :=
  remembering ((texts T).quantum t) T

end Sampler

end QL
