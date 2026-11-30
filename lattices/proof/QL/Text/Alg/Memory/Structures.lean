/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Alg.Basic

/-! # Texts that keep data in a structure with random access: their meaning

An operation shows no event of its own; a text marks the values that it reads or writes by `Alg.step`. -/

public section

namespace QL

variable {S D : Interface} {σ α β : Type}

/-- A data structure: the answer to an operation and the next state. -/
abbrev Keeper (D : Interface) (σ : Type) : Type := ∀ q : D.Query, σ → D.Answer q × σ

/-- An operation of the structure is answered by `δ` in one round; the other calls are made. -/
@[expose] def Keeper.call (δ : Keeper D σ) : ∀ q : (S ⊞ D).Query, σ → Alg S ((S ⊞ D).Answer q × σ)
  | .inl q, s => (Alg.ask q).bind fun a => .pure (a, s)
  | .inr q, s => Alg.tick.bind fun _ => .pure (δ q s)

/-- The text that passes the state of the structure on. -/
@[expose] def Alg.withState (δ : Keeper D σ) : {α : Type} → Alg (S ⊞ D) α → σ → Alg S (α × σ)
  | _, pure a, s => pure (a, s)
  | _, ask q, s => δ.call q s
  | _, bind t k, s => (t.withState δ s).bind fun r => (k r.1).withState δ r.2
  | _, loop b x, s => loop (fun p => ((b p.1).withState δ p.2).bind fun r =>
      pure (r.1.elim (fun y => .inl (y, r.2)) fun a => .inr (a, r.2))) (x, s)
  | _, note v, s => (note v).bind fun _ => pure ((), s)

/-- The output, if the structure starts in the state `s`. -/
@[expose]
def Alg.keeping (δ : Keeper D σ) (s : σ) (t : Alg (S ⊞ D) β) : Alg S β := (t.withState δ s).bind fun r => pure r.1

/-! ## Arrays -/

/-- The cell `i` is read, or written. -/
inductive ArrQ (α : Type) : Type
  | get (i : ℕ)
  | set (i : ℕ) (a : α)

/-- The operations on an array; a cell that has not been written reads `none`. -/
@[expose, reducible] def arrSig (α : Type) : Interface := ⟨ArrQ α, fun | .get _ => Option α | .set .. => Unit⟩

/-- The cells. -/
abbrev Arr (α : Type) : Type := ℕ → Option α

/-- The array. -/
@[expose] def array : Keeper (arrSig α) (Arr α)
  | .get i, m => (m i, m)
  | .set i a, m => ((), Function.update m i (some a))

/-- The cell `i`. -/
@[expose] def Alg.get (i : ℕ) : Alg (S ⊞ arrSig α) (Option α) := ask (S := S ⊞ arrSig α) (.inr (.get i))

/-- The cell `i` becomes `a`. -/
@[expose] def Alg.set (i : ℕ) (a : α) : Alg (S ⊞ arrSig α) Unit := ask (S := S ⊞ arrSig α) (.inr (.set i a))

/-- The text with an array that is empty at the start. -/
@[expose] def Alg.withArray (t : Alg (S ⊞ arrSig α) β) : Alg S β := t.keeping array fun _ => none

/-! ## Dictionaries -/

/-- The value at a key is looked up or written; the number of entries; the entry number `i`; all entries are removed. -/
inductive DictQ (κ ν : Type) : Type
  | find (k : κ)
  | put (k : κ) (v : ν)
  | size
  | nth (i : ℕ)
  | clear

/-- The operations on a dictionary. It stands for a search tree of which lookup, insertion and listing are used. A set
is a dictionary with values in `Unit`. -/
@[expose, reducible] def dictSig (κ ν : Type) : Interface :=
  ⟨DictQ κ ν, fun | .find _ => Option ν | .put .. => Unit | .size => ℕ | .nth _ => Option (κ × ν) | .clear => Unit⟩

/-- The dictionary: its entries in the order in which the keys were first written. -/
@[expose] def dictionary {κ ν : Type} [DecidableEq κ] : Keeper (dictSig κ ν) (List (κ × ν))
  | .find k, l => (l.lookup k, l)
  | .put k v, l => ((), if (l.lookup k).isSome then l.map fun e => if e.1 = k then (k, v) else e else l ++ [(k, v)])
  | .size, l => (l.length, l)
  | .nth i, l => (l[i]?, l)
  | .clear, _ => ((), [])

/-- The text with a dictionary that is empty at the start. -/
abbrev Alg.withDict {κ ν : Type} [DecidableEq κ] (t : Alg (S ⊞ dictSig κ ν) β) : Alg S β := t.keeping dictionary []

/-- An operation of the structure. -/
abbrev Alg.op (q : D.Query) : Alg (S ⊞ D) (D.Answer q) := ask (S := S ⊞ D) (.inr q)

end QL

namespace QL.Alg

variable {S : Interface}

/-- Run `f 0, …, f (n - 1)`, over the list of these numbers (`times` has a binary counter and passes on a state). -/
@[expose] def each (n : ℕ) (f : ℕ → Alg S Unit) : Alg S Unit := forEach (.range n) () fun j _ => f j

end QL.Alg
