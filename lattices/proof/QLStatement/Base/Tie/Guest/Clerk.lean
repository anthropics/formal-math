/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Clocked
public import QLStatement.Base.Tie.Run.Letters
public import QLStatement.Base.Tie.Run.Asking

/-! TRUSTED. A program whose queries and answers travel bit by bit is run inside an algorithm that answers them. -/

public section

namespace QL

open Crypto

variable {S : Interface}

namespace Common.Letter

open Alg

variable {I α : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α]

/-- A word of the coin; or a word for the oracle, with the steps that are left, answered by a word and the steps that
were taken. -/
abbrev timedSig : Interface := coinSig ⊞ ⟨BitVec (64 * 1) × ℕ, fun _ => BitVec (64 * 1) × ℕ⟩

/-- The bits that have been sent and, once the answer is there, those of its bits that have not been fetched. -/
abbrev Tray : Type := List Bool × Option (List Bool)

/-- The bits that are sent are collected, and no bit is returned. When the first bit is fetched, `s` answers the query
that they spell, in the steps that are left; the answer is handed out bit by bit. The clerk gives up if they spell no
query or `s` gives up; a bit that is sent drops what is left of the answer. -/
@[expose] noncomputable def clerk [Coins S] (s : ∀ x, ℕ → Alg S (Option (O x × ℕ))) : Host timedSig S Tray
  | .inl n, tray => (tosses n).bind fun ω => .pure (some (ω, tray))
  | .inr (q, left), (sent, rest) => (bit q).elim
      ((rest.elim ((read sent).elim (.pure none) fun x => (s x left).andThen fun y => .pure (some (bitsOf y.1, y.2)))
        fun l => .pure (some (l, 0))).andThen fun r =>
          .pure (some ((word _ (bitsOf r.1.head?), r.2), r.1.casesOn ([], none) fun _ l => (sent, some l))))
      fun b => .pure (some ((word _ (bitsOf (none : Option Bool)), 0), sent ++ [b], none))

/-- The calls of a program. -/
@[expose] def pass : ∀ o, BitVec ((oracleAndCoin (64 * 1)).inLen o) → ℕ →
    Alg timedSig (Option (BitVec ((oracleAndCoin (64 * 1)).outLen o) × ℕ))
  | none, _, _ => (ask (S := timedSig) (.inl 64)).bind fun ω : Fin 64 → Bool => .pure (some (.ofFnLE ω, 0))
  | some none, q, left => (ask (S := timedSig) (.inr (q, left))).bind fun a => .pure (some a)

/-- The program `P` (meant for a classical one), given `x`, whose queries `s` answers; it is stopped when it and `s`
exceed `N` steps in total, or when the clerk gives up. Else `m` bits of its output come with the steps that are left. -/
@[expose] noncomputable def served [Coins S] (s : ∀ x, ℕ → Alg S (Option (O x × ℕ))) (m : ℕ)
    (P : Prog (Adjoin (Adjoin Empty)) Empty) (x : α) (N : ℕ) : Alg S (Option (BitVec m × ℕ)) :=
  ((forTotal (ar := oracleAndCoin (64 * 1)) pass m P [(wordsOf x).length] (wordsOf x) N).hosted (clerk s)
    ([], none)).bind
    fun o => .pure (o.bind Prod.fst)

end Common.Letter

end QL
