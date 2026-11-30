/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Strays
public import QLStatement.Base.Tie.Text.Loops

/-! TRUSTED. How the calls of a given program are seen. -/

public section

namespace QL

open Crypto

/-- The classical program `A` is given an object: the exchanges of a run of `A` are seen, and the answer is what this
run writes. The number beside the object is the caller's room for the answer, in words; `A` is not told it. If `A`
has neither coin nor oracle, the call shows no event: only its answer is bound. -/
@[expose]
def Display.program {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} (A : Prog Ω Empty) (α β : Type) [Enc α] [Enc β] :
    Display (bigSig (α × UnaryNumber) fun _ => β) (Sight ar) := onMachine fun q => .once fun (y : β) l =>
  A.classical ∧ ∃ (O : Oracle ar) (T m : ℕ), ∃ r ∈ runsWith A [(wordsOf q.1).length] T (wordsOf q.1) O m,
    r.halted ∧ Says r.out y ∧ l.map (·.1) = r.side.reverse.map .call

/-- The classical program `A`, which tosses coins, is given the bits `q` by a program with an oracle on words of `W`
bits: the coins of a run of `A` are seen, and the answer is the first `L` words that this run writes. -/
@[expose]
def Behavior.guest (A : Prog (Adjoin Empty) Empty) (L W : ℕ) (q : List Bool) :
    Behavior (Sight (oracleAndCoin W)) (List Bool) :=
  let input := toWords (BitVec.ofFnLE fun i : Fin q.length => q[i])
  once fun a l => A.classical ∧ ∃ (O : Oracle Arity.empty.withCoin) (T : ℕ),
    ∃ r ∈ runsWith A [input.length] T input O (64 * L),
    r.halted ∧ a = List.ofFn (fun i : Fin (64 * L) => r.out.getLsbD i) ∧
      l.map (·.1) = r.side.reverse.map fun | ⟨none, _, x⟩ => .call ⟨none, (0 : BitVec 0), x⟩

end QL
