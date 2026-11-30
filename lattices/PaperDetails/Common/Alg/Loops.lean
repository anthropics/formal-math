/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Alg.Basic
public import PaperDetails.Common.Code

/-! Further loops for texts; the value of a text. -/

@[expose] public section

namespace QL.Alg

variable {S : Interface} {α β γ ι : Type}

/-- Run `f 0, …, f (n - 1)` and return the list of the outputs. The counter is binary, so `n` may be large; `mapA` goes
through a list that is at hand. -/
def collect (n : ℕ) (f : ℕ → Alg S β) : Alg S (List β) :=
  loop (fun p : ℕ × List β => if p.1 < n then (f p.1).bind fun b => pure (.inl (p.1 + 1, b :: p.2))
    else pure (.inr p.2.reverse)) (0, [])

/-- Execute `t` until it succeeds, at most `N` times. -/
def tries (N : ℕ) (t : Alg S (Option α)) : Alg S (Option α) :=
  (forEachUntil (List.replicate N ()) () fun _ _ => t.bind fun o => pure (o.elim (.inl ()) .inr)).bind
    fun r => pure r.getRight?

/-- Go on with the output of `t`, unless it is "failure". -/
def andThen (t : Alg S (Option α)) (k : α → Alg S (Option γ)) : Alg S (Option γ) := t.bind fun o => o.elim (pure none) k

/-- Execute `f x` for the members `x` of `l` in turn and return the list of the outputs. -/
def mapA (l : List α) (f : α → Alg S β) : Alg S (List β) :=
  forEach l [] fun x acc => (f x).bind fun y => pure (acc ++ [y])

open Classical in
/-- The printed line `line` tests `c`, and the text goes on with `yes` or with `no`. -/
noncomputable def whether (line : List ℕ) (c : Prop) (yes no : Alg S α) : Alg S α := do
  if ← Alg.step line (decide c) then yes else no

/-- An algorithm that does not halt. -/
def stuck : Alg S α := loop (fun _ : Unit => pure (.inl ())) ()

/-- Execute `f i` for all indices `i` in turn and return the family of the outputs. -/
def tab [Enumeration ι] [DecidableEq ι] (f : ι → Alg S β) : Alg S (ι → β) :=
  (mapA Enumeration.list f).bind fun l => if h : l.length = Enumeration.card ι then
    pure fun i => l[(Enumeration.list : List ι).idxOf i]'(h ▸ List.idxOf_lt_length_of_mem (Enumeration.complete i))
      else stuck

/-- Algorithms that answer the queries of `S`, pass on a memory, and may give up. -/
abbrev _root_.QL.Host (S S' : Interface) (σ : Type) : Type 1 := ∀ q : S.Query, σ → Alg S' (Option (S.Answer q × σ))

/-- The calls are answered by `h` from the memory `s` on; the output is «failure» as soon as `h` gives up. -/
def hosted {S' : Interface} {σ : Type} (h : Host S S' σ) : {α : Type} → Alg S α → σ → Alg S' (Option (α × σ))
  | _, pure a, s => pure (some (a, s))
  | _, ask q, s => h q s
  | _, bind t k, s => (t.hosted h s).andThen fun r => (k r.1).hosted h r.2
  | _, loop b x, s => loop (fun p => ((b p.1).hosted h p.2).bind fun o => pure (o.elim (.inr none) fun r =>
      r.1.elim (fun y => .inl (y, r.2)) fun a => .inr (some (a, r.2)))) (x, s)
  | _, note v, s => (note v).bind fun _ => pure (some ((), s))

/-- The oracle that answers `q` by `O q`. -/
def graph (O : ∀ q, S.Answer q) : AllowedAnswers S := fun q a => a = O q

/-- The output of `t` when its calls are answered by `O`; an arbitrary value if it does not terminate. -/
noncomputable def value [Nonempty α] (O : ∀ q, S.Answer q) (t : Alg S α) : α :=
  Classical.epsilon (t.Out (graph O))

/-- The output of a text without calls. -/
noncomputable def val [Nonempty α] (t : Alg noInterface α) : α := t.value fun q : Empty => q.elim

end QL.Alg
