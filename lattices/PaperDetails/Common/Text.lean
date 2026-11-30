/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import PaperDetails.Common.Security

/-! The printed algorithms of schemes and reductions as parties that name their printed lines; the names have no effect
on queries and outputs (`Process.party`, `Process.law`). -/

@[expose] public section

namespace QL.Cryptography

/-- The recorder: it is given a value and returns nothing. -/
abbrev markSig : Interface := functionInterface BinaryTree Unit

/-- The text of a printed algorithm: a party with the interface `S` that also calls the recorder. The printed
lines are written with `step` or `sample`. -/
abbrev Text (S : Interface) (α : Type) : Type 1 := Process (S ⊞ markSig) α

namespace Process

variable {S S' : Interface} {α : Type}

/-- The printed line `line` (the number of the printed item, then that of the line) gives the value `a`. -/
def step [Enc α] (line : List ℕ) (a : α) : Text S α := ask (S := S ⊞ markSig) (.inr (enc (line, a))) fun _ => ret a

/-- The printed line `line` draws from `μ`. -/
def sample [Enc α] (line : List ℕ) (μ : PMF α) : Text S α := draw μ (step line)

/-- A query to `S`. -/
def put (q : S.Query) : Text S (S.Answer q) := query (S := S ⊞ markSig) (.inl q)

/-- The queries of the text are answered by the texts `h`; the records of both are kept. -/
def answered (h : ∀ q, Text S' (S.Answer q)) (t : Text S α) : Text S' α :=
  t.subst (S := S ⊞ markSig) fun | .inl q => h q | .inr v => query (S := S' ⊞ markSig) (.inr v)

/-- A text without queries, inside a text with the interface `S`. -/
def inside (t : Text silent α) : Text S α := t.answered fun q : Empty => q.elim

/-- `f i` for the members `i` of the list in turn; the family of the outputs. For a member that is repeated, the first
output counts. -/
def along {ι : Type} [DecidableEq ι] {β : ι → Type} (f : ∀ i, Process S (β i)) : (l : List ι) → Process S (∀ i ∈ l, β i)
  | [] => ret nofun
  | j :: l => (f j).bind fun a => (along f l).bind fun g =>
      ret fun i h => if e : j = i then e ▸ a else g i (List.mem_of_ne_of_mem (Ne.symm e) h)

/-- `f i` for all indices `i` in turn; the family of the outputs. -/
def pi {ι : Type} [DecidableEq ι] [Enumeration ι] {β : ι → Type} (f : ∀ i, Process S (β i)) :
    Process S (∀ i, β i) :=
  (along f Enumeration.list).bind fun g => ret fun i => g i (Enumeration.complete i)

/-- The party that the text describes: the records are left out. -/
def party : Text S α → Process S α
  | ret a => ret a
  | ask (.inl q) k => ask q fun a => party (k a)
  | ask (.inr _) k => party (k ())
  | draw μ k => draw μ fun b => party (k b)

/-- The law of the output: that of `party`. -/
noncomputable def law : Text silent α → PMF α
  | ret a => .pure a
  | ask (.inr _) k => law (k ())
  | draw μ k => μ.bind fun b => law (k b)

/-- The output of a text that draws nothing (`Certain`); at a draw an arbitrary possible value is taken. -/
noncomputable def value : Text silent α → α
  | ret a => a
  | ask (.inr _) k => value (k ())
  | draw μ k => value (k μ.support_nonempty.some)

/-- No draw occurs, whatever the answers are. -/
def Certain : Process S α → Prop
  | ret _ => True
  | ask _ k => ∀ a, (k a).Certain
  | draw .. => False

/-- The text draws nothing and returns `a`. -/
structure Always (t : Text silent α) (a : α) : Prop where
  certain : t.Certain
  value : t.value = a

end Process

end QL.Cryptography
