/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Given.Interp.Course
public import QLStatement.Cited.Followed
import QL.Quantum.Texts.Calls.Trusted
import QL.Prob.Uniform.Coins

/-! # A text that is the run of a given program has the output and the law of this program

The clauses `Code.Run`, `Code.Draw` and `RunQ` stand in statements without a word on the law of the text.
It follows from what is assumed of the program. -/

public section

namespace QL.Cryptography

open Process

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {x : ∀ i, α i} {i : ι}

/-- CONSISTENCY of `Code.Run`: the text puts no query and returns what the program writes. -/
theorem Code.Run.party_eq {S : Interface} {A B : Type} [Enc A] [Enc B] [Enc.Injective B] {P : Code} {a : A}
    {t : Text S B} {b : B} (run : P.Run a t) (maps : Maps P.prog P.C a b) : t.party = ret b := by
  obtain ⟨_, _, -, written, rfl⟩ := run
  rw [party_passing, written.unique maps]

/-- CONSISTENCY of `Code.Draw`: the output has the law that the program samples. -/
theorem Code.Draw.call_eq {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {S : Interface} {P : Code}
    {K : ∀ i, PMF (β i)} {t : Text S (β i)} (samples : P.Samples x K) (run : P.Draw (x i) t)
    (F : ∀ q, PMF (S.Answer q)) :
    t.party.call F = K i := by
  obtain ⟨f, computes, law⟩ := samples
  obtain ⟨u, runs, rfl⟩ := run
  rw [law, party, call]
  refine PMF.bind_congr_support fun r hr => ?_
  have long := length_of_mem_coins hr
  rw [(runs r long).party_eq (computes.2 ⟨i, r, long⟩), call]
  rfl

/-- CONSISTENCY of `RunQ`: if well-formed circuits are answered by their outcomes, the output has the law of the quantum
algorithm. -/
theorem RunQ.call_eq {β : ι → Type} [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {g f : Code} {K : ∀ i, PMF (β i)}
    {t : Text outcomeSig (β i)} (given : QPTBy g f x K) (run : RunQ g f (x i) t)
    {F : Common.QuantumCircuit → PMF (Option (List Bool))}
    (answers : ∀ C, Maps g.prog g.C (x i) C → C.WellFormed → F C = (outcome C).map some) : t.party.call F = K i := by
  obtain ⟨C, out, writes, law, reads⟩ := given
  obtain ⟨t₁, t₂, first, second, rfl⟩ := run
  rw [party_bind, first.party_eq (writes.2 i), (law i).2]
  change (F (C i)).bind _ = _
  same_draws [answers _ (writes.2 i) (law i).1] with y
  exact congrArg (call F) ((second _ (writes.2 i) y hy).party_eq (reads.2 ⟨i, y, hy⟩))

end QL.Cryptography
