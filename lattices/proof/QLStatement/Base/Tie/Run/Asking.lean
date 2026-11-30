/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.Base.Tie.Text.Loops

/-! TRUSTED. Texts with one oracle: queries fixed in advance, queries answered by texts; repeated runs. -/

public section

namespace QL

variable {S : Interface} {α β I J V W : Type} {O : I → Type}

namespace Common

/-- The queries `q j`, `j ∈ l`, and the list of what `f j` makes of the answers. -/
@[expose] def cands (l : List J) (q : J → I) (f : J → V → Option W) : Alg (askSig I fun _ => V) (List W) :=
  (Alg.mapA l fun j => (Alg.ask (S := askSig I fun _ => V) (q j)).bind fun a => .pure (a.bind (f j))).bind fun y =>
    .pure (y.filterMap id)

/-- An answer whose size exceeds `b` counts as no answer. -/
@[expose] def clip [Enc α] (b : ℕ) (o : Option α) : Option α := o.filter (leafCount · ≤ b)

/-- A size that the solutions of the lattice problems do not exceed, for approximation factors up to `2^g`. -/
@[expose] def solBd [Enc α] (g : ℕ) (x : α) : ℕ := 32 * (leafCount x + g) ^ 3

/-- The interface has coins: `tosses n` gives `n` bits. -/
class Coins (S : Interface) where
  tosses : ∀ n : ℕ, Alg S (Fin n → Bool)

export Coins (tosses)

instance : Coins coinSig := ⟨.ask (S := coinSig)⟩
instance : Coins (Ask I O) := ⟨toss⟩

/-- Coins are tossed; the query `x` is answered by `s x`, in one more step, and read up to the size `bd x`. -/
@[expose] def serve [Coins S] [∀ x, Enc (O x)] (bd : I → ℕ) (s : ∀ x, Alg S (Option (O x))) :
    ∀ q, Alg S ((Ask I O).Answer q)
  | .inl n => tosses n
  | .inr x => Alg.tick.bind fun _ => (s x).bind fun o => .pure (clip (bd x) o)

end Common

namespace Alg

open Common

/-- A text with coins only, in an interface with coins. In `Ask I O` it is `t.inl`. -/
@[expose] def coined [Coins S] (t : Alg coinSig α) : Alg S α := t.subst (S := coinSig) tosses

/-- Every query `x` of `t` is answered by `s x`, read up to `bd x`. -/
@[expose]
def via [Coins S] [∀ x, Enc (O x)] (t : Alg (Ask I O) α) (bd : I → ℕ) (s : ∀ x, Alg S (Option (O x))) : Alg S α :=
  t.subst (serve bd s)

/-! ## Repeated runs -/

/-- The number of runs, among `k`, that return `true`. -/
@[expose] def hits (k : ℕ) (t : Alg S Bool) : Alg S ℕ := (collect k fun _ => t).bind fun l => pure (l.count true)

/-- Whether more than half of `k` runs return `some true`. -/
@[expose] def majority (k : ℕ) (t : Alg S (Option Bool)) : Alg S (Option Bool) :=
  (hits k (t.bind fun o => pure (o == some true))).bind fun c => pure (some (decide (k < 2 * c)))

/-- The first output, among at most `k` runs, that passes the test. -/
@[expose] def firstGood (k : ℕ) (test : α → Bool) (t : Alg S (Option α)) : Alg S (Option α) :=
  tries k (t.bind fun o => pure (o.bind fun a => bif test a then some a else none))

/-- The first output of least cost among the outputs of `k` runs that pass the test. -/
@[expose] def best [LinearOrder β] (k : ℕ) (test : α → Bool) (cost : α → β) (t : Alg S (Option α)) : Alg S (Option α) :=
  (collect k fun _ => t).bind fun l => pure (((l.filterMap id).filter test).argmin cost)

end Alg

end QL
