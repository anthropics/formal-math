/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Clerk
public import QLStatement.P01.Performs

/-! TRUSTED. Paper 1, Corollary 9.11 for a given program whose queries and answers travel bit by bit. -/

public section

namespace QL.ModuleLattices

open Common Crypto Sampler

open Classical in
/-- The program `A` is run on `x` for `T` steps, without coins, and `T` bits of its output are read. Its queries are put
to the filtration oracle; the run is given up at a query that is no nonzero module lattice. -/
@[expose] noncomputable def interpreted (A : Prog (Adjoin (Adjoin Empty)) Empty) (x : BinaryTree) (T : ℕ) :
    Alg filtSig BinaryTree :=
  letI : Common.Coins filtSig := ⟨fun _ => .pure fun _ => false⟩
  (Letter.served (O := SentChain) (fun y _ => if filtrationProblem.IsInstance y then
    (Alg.ask (S := filtSig) y).bind fun Y => .pure (some (Y.map basisRows, 0)) else .pure none) T A x T).bind
      fun o => .pure (o.elim .nil fun r => if h : ∃ y : BinaryTree, Says r.1 y then h.choose else .nil)

/-- Corollary 9.11 for a given deterministic program `A` that executes a text `t` with the filtration oracle, as the
programs of `WithOracle` do: within `T` steps it asks at most `q₀` nonzero module lattices and returns a `good` output;
queries and output have fewer than `T` bits. `P` is given `x`, `T` and `q₀`. As `T + 2` stands for the ring degree and
the rank, the bounds for steps and strings are exponential in `T`. -/
@[expose] def AnsweringInBits [Supplier] [Settings] (P V : Prog Empty Empty) (C : ℕ)
    (A : Prog (Adjoin (Adjoin Empty)) Empty) : Prop :=
  A.classical → ∃ books : Books,
    ∀ (x : BinaryTree) (t : Alg filtSig BinaryTree) (T q₀ κ : ℕ) (good : BinaryTree → Prop),
    1 ≤ q₀ → 1 ≤ κ → (∀ f, (∀ y, filtrationProblem.IsInstance y → filtrationProblem.IsSolution y (f y)) →
      AsksInBits (sending f) A x (hearing t) T (fun y => good y ∧ bitSize y < T) ∧
      ∀ l o, t.Shown (.queries (Alg.graph f)) l (some o) →
        l.length ≤ q₀ ∧ ∀ y ∈ l, filtrationProblem.IsInstance y ∧ bitSize y < T) →
    SolvesVerifiably P V C κ (x, UnaryNumber.mk T, UnaryNumber.mk q₀) (steps C (T + 2) (T + 2) κ)
      (certBits C (T + 2) (T + 2) κ) 1
      good ∧ Queries P V κ (x, UnaryNumber.mk T, UnaryNumber.mk q₀) q₀ (interpreted A x T) (books [κ] (enc T))

end QL.ModuleLattices
