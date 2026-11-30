/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Control
public import QLStatement.Base.Tie.Guest.Passage
public import QLStatement.Base.Tie.Given.Made
public import QLStatement.Base.Tie.Text.Chance
public import QLStatement.Base.Routines.Universal
public import QLStatement.P03.Objects

/-! TRUSTED. Paper 3, Fact 2.2: a program with calls as a text that generates templates and runs of the subroutine. -/

public section

namespace QL

open Common Staged Crypto

variable {G : Type} [Gates G] [Gates.Matrices G] (V : QuantumCircuit G) {α : Type}

namespace P03

/-- A template is run with copies of `V`, and a run of the subroutine is a run of `V`. -/
@[expose] noncomputable def Request.trial : Request G → Trial (List Bool)
  | .template T => T.trial V.socket
  | .run x => ((V.socket.run (x.getD · false)).trial V.socket.zero).map .ofFn

variable (G) in
/-- Fair bits, and requests. -/
abbrev runSig : Interface := coinSig ⊞ ⟨Request G, fun _ => List Bool⟩

/-- The algorithm `t`, whose requests are carried out with copies of `V`. -/
@[expose] def generating (t : Alg (runSig G) α) : Printed α :=
  fun _ _ _ s => s = ⟨runSig G, t, Sum.rec Trial.coins (Request.trial V)⟩

/-- The algorithm `t`, which also returns the words of its queries and of their answers, the latest first. -/
@[expose] def onWords {I A : Type} [Enc I] {W : ℕ} (write : A → BitVec W) (t : Alg (coinSig ⊞ ⟨I, fun _ => A⟩) α) :
    Alg (coinSig ⊞ ⟨I, fun _ => A⟩) (Option (α × List (BitVec W × BitVec W))) :=
  t.hosted (fun q l => (Alg.ask q).bind fun a => .pure (some (a, match q, a with
    | .inl _, _ => l
    | .inr x, y => (word W (bitsOf x), write y) :: l))) []

/-- Each execution of `t` with possible answers is a run of `P` on the input `x`, state by state; the requests, their
answers and the output of `t` have the joint law of those of `P`. The answer to `T` has the law `ν T`, one of `L T`, and
the oracle `K` writes it. -/
@[expose] def Generates [Enc G] [Enc α] (L : OracleClass (Request G) fun _ => List Bool) (P : PolyOracleProgram)
    (κ u : ℕ) (x : α) (t : Alg (runSig G) (Fin (P.width κ u) → Bool)) : Prop :=
  let input := toWords (word (64 * κ) (bitsOf x))
  ∀ (ν : Request G → PMF (List Bool)) (K : BitVec (P.width κ u) → PMF (BitVec (P.width κ u))),
    (∀ T, (ν T).map some ∈ L T) →
    (∀ q T, IsQuery q T → K q = (ν T).map (writeAns _ <| some ·)) →
    P.RunBy κ u input (fun _ l => writeAns _ (some l)) (fun T l => l ∈ (ν T).support) (· = .ofFnLE ·) t ∧
    ∀ E : List (_ × _) → BitVec _ → Prop, (onWords (writeAns _ <| some ·) t).chance
      (.fresh (S := runSig G) (besideBits ν)) {o | ∃ z ∈ o, E z.2 (.ofFnLE z.1)} =
      (P.prob u input (fun _ => K) fun r => E r.side.base.log r.out).toReal

/-- With copies of `V` the template `S` is the unitary implementation of an algorithm that makes requests, all copies
acting on one register, and on the inputs with `ok` it behaves as `P`. (The requests are read with `V` only; `S` is made
without `V`.) -/
@[expose] def Imitates [Enc G] (S : Template G) (P : PolyOracleProgram) (κ u : ℕ)
    (ok : ∀ {α : Type} [Enc α], α → Prop) : Prop :=
  ∃ t : (Fin (64 * κ) → Bool) → Alg (runSig G) (Fin (P.width κ u) → Bool), Universal.OnFixed S.steps ∧
    S.Builds V (implementing (fun x : Subtype ⊤ => .ofFn x.1) (fun _ l (k : Fin (P.width κ u)) => l.getD k false)
      (fun x => generating V (t x.1)) False) (64 * κ) (P.width κ u) ∧
    ∀ (α : Type) [Enc α] (x : α), (bitsOf x).length ≤ 64 * κ → ok x →
      Generates (serving V ⊤ V.law) P κ u x (t fun k => (bitsOf x).getD k false)

end P03

end QL
