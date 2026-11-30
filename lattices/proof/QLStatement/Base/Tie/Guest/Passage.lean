/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Asking
public import QLStatement.Base.Tie.Party.Course
public import QLStatement.Base.Tie.Guest.Replay

/-! TRUSTED. A text carries out a given program with coin and oracle transition by transition. -/

public section

namespace QL

open Crypto Prog

namespace Common

variable {I α γ : Type} {A : I → Type} [Enc I]

/-- The bits that are tossed, the queries with their answers, as far as `ans` allows them, and the records are seen. -/
@[expose] def openly (ans : ∀ x, A x → Prop) : Display (coinSig ⊞ ⟨I, A⟩) ((Bool ⊕ Σ x, A x) ⊕ BinaryTree) where
  call
    | .inl _ => .once fun ω l => l = (List.ofFn ω).map (.inl <| .inl ·)
    | .inr x => .once fun y l => ans x y ∧ l = [.inl (.inr ⟨x, y⟩)]
  note v := .once fun _ l => l = [.inr v]

/-- A word of the coin is seen as its bits. An exchange with the oracle is seen as a query, the one that the word spells
if it spells one, and an answer that `write` writes as the word that is returned. -/
@[expose] def seenAs {W : ℕ} (write : ∀ x, A x → BitVec W) :
    Exchange (oracleAndCoin W).inLen (oracleAndCoin W).outLen → List (Bool ⊕ Σ x, A x) → Prop
  | ⟨none, _, w⟩, l => l = .ofFn fun i : Fin 64 => .inl (w.getLsbD i)
  | ⟨some none, q, a⟩, l => ∃ x y, l = [.inr ⟨x, y⟩] ∧ (∀ x', IsQuery q x' → x' = x) ∧ a = write x y

/-- Every complete execution of `t` with answers in `ans` shows a run of `P`, told `κ` and `u` and given `input`: all
its states, its coins and its exchanges in their order, and nothing else; the output of the run `spells` that of `t`.
That `t` has such executions is to be said by its law. -/
@[expose] def PolyOracleProgram.RunBy (P : PolyOracleProgram) (κ u : ℕ) (input : List Word)
    (write : ∀ x, A x → BitVec (P.width κ u)) (ans : ∀ x, A x → Prop) (spells : BitVec (P.width κ u) → γ → Prop)
    (t : Alg (coinSig ⊞ ⟨I, A⟩) γ) : Prop :=
  ∀ es y, t.Shown (openly ans) es (some y) → ∃ c, Passage (ar := oracleAndCoin (P.width κ u)) (seenAs write)
    (P.prog.atStart [κ, u] input) es c ∧
      spells (readBits c.C.mem (c.C.aregs 0) _) y

/-- Whatever the oracle answers, `t` is the run of `P`, told `u` and given `x`; it returns what `P` writes. -/
@[expose] def PolyOracleProgram.RunAs {O : I → Type} [∀ q, Enc (O q)] [Enc α] [Enc γ] (P : PolyOracleProgram)
    (u : ℕ) (x : α) (t : Alg (Ask I O) (Option γ)) : Prop :=
  P.RunBy _ u (wordsOf x) (fun _ => writeAns (P.wide u x)) ⊤ (fun r o => ∀ y, o = some y ↔ Says r y) t

/-- The same for a program that needs no oracle; a query would get no answer. -/
@[expose] def PolyOracleProgram.RunAlone [Enc α] [Enc γ] (P : PolyOracleProgram) (u : ℕ) (x : α)
    (t : Alg coinSig (Option γ)) : Prop :=
  ∃ t₀ : Alg (Ask Unit fun _ => Unit) (Option γ), P.RunAs u x t₀ ∧ t = t₀.via (fun _ => P.wide u x) fun _ => .pure none

section
variable {O : I → Type} [∀ q, Enc (O q)] [Enc α] [Enc γ] (P : PolyOracleProgram) (u : ℕ) (x : α) (B : Search I O)

/-- DETERMINISTIC, AS LONG AS THE ANSWERS ARE CORRECT: with every oracle, stateless or not, that answers the instances
of `B` by solutions, `P`, told `u` and given `x`, halts in time without tossing the coin, after at most `Q` queries, all
`ok`, with a `good` output. Nothing is asked of `P` with other oracles; that there are such oracles (`B.Total`) is said
beside. -/
@[expose] def PolyOracleProgram.ComputesOn (ok : I → Prop) (Q : ℕ) (good : γ → Prop) : Prop :=
  ∀ K : AnswerLaw (P.wide u x), Obeys K (B.spec 1) → P.prob u (wordsOf x) K (fun r => r.side.log = [] ∧
    QueriesIn (fun l => l.length ≤ Q ∧ ∀ y ∈ l, ok y) r.side.base.log ∧ ∃ y, good y ∧ Says r.out y) = 1

/-- `t` terminates with every function as the oracle, and is the run of such a program as long as the instances of `B`
are answered by solutions (a call of the coin is not seen); it returns what `P` writes, if that is an object. -/
@[expose] def PolyOracleProgram.RunPlain (t : Alg ⟨I, O⟩ γ) : Prop :=
  (∀ f, ∃ y, t.Out (Alg.graph f) y) ∧
  ∀ es y, t.inr.Shown (openly fun q a => B.IsInstance q → B.IsSolution q a) es (some y) → ∃ c,
    Passage (ar := oracleAndCoin (P.wide u x))
    (fun e l => e.name = none ∧ l = [] ∨ seenAs (fun _ a => writeAns _ (some a)) e l)
    (P.prog.atStart [(wordsOf x).length, u] (wordsOf x)) es c ∧
      ∀ z, Says (readBits c.C.mem (c.C.aregs 0) (P.wide u x)) z → y = z

end

end Common

end QL
