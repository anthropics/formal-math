/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Marks
public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.Base.Tie.Text.Chance
public import QLStatement.Base.Tie.Text.Loops

/-! TRUSTED. A party that draws from arbitrary laws, carried out by an algorithm that has fair bits only. -/

public section

namespace QL.Cryptography.Process

variable {S : Interface} {α : Type}

/-- A text that draws nothing, as an algorithm; a record counts as one step. At a draw it does not go on. -/
@[expose] protected def alg : Text S α → Alg S α
  | ret a => .pure a
  | ask (.inl q) k => (Alg.ask q).bind fun a => Process.alg (k a)
  | ask (.inr v) k => (Alg.tick.bind fun _ => .note v).bind fun u => Process.alg (k u)
  | draw .. => .stuck

/-- The calls for coins are answered by fair bits. -/
@[expose] noncomputable def tossed (u : Text (coinSig ⊞ S) α) : Text S α :=
  u.answered (S := coinSig ⊞ S) fun | .inl n => lift (fairBits n) | .inr q => put q

/-- As long as the answers lie in `ans`, the algorithm `a`, with fair coins, makes only queries and records, and returns
only outputs, that `t` may make and return after the same exchanges and records; the joint law of exchanges, records and
output is within `ε` of that of `t`, for every challenger that does not see the coins. With a tape in place of
the calls for coins: `Process.Taped`. -/
@[expose] def Coined (ans : AllowedAnswers S) (ε : ℝ) (t : Text S α) (a : Alg (coinSig ⊞ S) α) : Prop :=
  ∃ u : Text (coinSig ⊞ S) α, a = u.alg ∧ u.Certain ∧ Near (ans.add ⊤) ε u.tossed t

end QL.Cryptography.Process

namespace QL.Common

variable {α β I : Type} {O : I → Type} [Enc α] [Enc β] [Enc I] [∀ x, Enc (O x)]

/-- Told `u` and given `x`, the program `P` executes `t`, its draws made from coins within `ε` in all; the answer to the
query `y` is read up to the size `bd y`. That `P` halts, its time and the law of its output are stated beside this. -/
@[expose]
def PolyOracleProgram.Enacts (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : I → ℕ) (ε : ℝ)
    (t : Cryptography.Text (askSig I O) (Option β)) : Prop :=
  ∃ a, t.Coined (fun y (o : Option (O y)) => ∀ z ∈ o, (enc z).size ≤ bd y) ε a ∧ P.Executes u x bd a

end QL.Common
