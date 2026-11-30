/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Notes
public import QL.P01.ApproxAlgorithm
public import QL.P01.RankTwo.Up
public import QL.P01.RankTwo.Base

/-! # The texts of Part 3 that record none of the lines that are counted -/

public section

namespace QL.P01

open Alg

/-- The record is not one of the four lines that begin an improvement step, an outer iteration, a new submodule or
Approx. -/
@[expose] def Uncounted (v : BinaryTree) : Prop :=
  ∀ line ∈ [[22, 6, 1], [17, 15, 2, 1], [17, 15, 2, 2], [17, 15, 0]], ∀ a : BinaryTree, v ≠ enc (line, a)

theorem Uncounted.step {α : Type} [Enc α] {line : List ℕ} {a : α}
    (h : line ∉ [[22, 6, 1], [17, 15, 2, 1], [17, 15, 2, 2], [17, 15, 0]]) : Uncounted (enc (line, a)) :=
  fun line' mem b e =>
    have same : (line, enc a) = (line', b) := Enc.Injective.inj e
    h ((Prod.mk.inj same).1 ▸ mem)

/-- No execution records a line that is counted. -/
@[expose] def Free {S : Interface} {α : Type} (t : Alg S α) : Prop := t.Notes ⊤ Uncounted

namespace Free

variable {S : Interface} {α β σ : Type} {t t' : Alg S α}

theorem pure {a : α} : Free (.pure a : Alg S α) := Notes.pure

theorem ask {q : S.Query} : Free (.ask q) := Notes.ask

theorem bind {k : α → Alg S β} (h : Free t) (h' : ∀ a, Free (k a)) : Free (t.bind k) := Notes.bind h fun a _ => h' a

theorem loop {b : σ → Alg S (σ ⊕ α)} {s : σ} (h : ∀ s, Free (b s)) : Free (.loop b s) :=
  fun v ⟨s', _, noted⟩ => h s' v noted

theorem step [Enc α] {line : List ℕ} {a : α} (h : line ∉ [[22, 6, 1], [17, 15, 2, 1], [17, 15, 2, 2], [17, 15, 0]]) :
    Free (Alg.step line a : Alg S α) :=
  Notes.bind (fun _ e => e ▸ Uncounted.step h) fun _ _ => Notes.pure

theorem forEach {l : List β} {s : σ} {f : β → σ → Alg S σ} (h : ∀ x s, Free (f x s)) : Free (forEach l s f) :=
  loop fun | ([], _) => pure | (_ :: _, _) => bind (h _ _) fun _ => pure

theorem ite {c : Prop} {_ : Decidable c} (h : Free t) (h' : Free t') : Free (if c then t else t') := by
  split <;> assumption

theorem dite {c : Prop} {_ : Decidable c} {t : c → Alg S α} {t' : ¬c → Alg S α} (h : ∀ x, Free (t x))
    (h' : ∀ x, Free (t' x)) : Free (dite c t t') := by
  split <;> apply_assumption

attribute [text_rule] pure ask bind loop step forEach ite dite

end Free

/-- Proves `t.Notes ⊤ Uncounted` along the text `t`, unfolding the texts that it calls. -/
macro "uncounted" : tactic => `(tactic| (change Free _; walk !; done))

open Approx Descent RankTwo

variable {S : Interface} {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (η : ℚ)

@[text_rule] theorem uncounted_normalText (ν l) : Free ((kitOf U η).normalText (S := S) ν l) := by
  dsimp only [kitOf, kit]
  walk !

@[text_rule] theorem uncounted_prodText {J : Type} [Enumeration J] [Enc J] (ν : J → Shape δ) (l) :
    Free ((kitOf U η).prodText (S := S) ν l) := by
  dsimp only [kitOf, kit]
  walk !

@[text_rule] theorem uncounted_underText {g m : ℕ} (y) : Free ((Under.of (g := g) (m := m) U).text y) := by
  change Free (dite ..)
  walk !

@[text_rule] theorem uncounted_rootCall (q) : Free (rootCall U η q) := by walk !

section

variable {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]

@[text_rule] theorem uncounted_rankOne [Unique ι] (L : LatData (EN k) ι) : Free L.rankOne := by walk !

variable [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)] [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι']
  [∀ α, DecidableEq (κ α)] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] [Enumeration 𝒜] [Enc 𝒜]
  (C : Calculus (EN k) ι ι' υ 𝒜 κ)

@[text_rule] theorem uncounted_quadric [Enumeration ι'] [Enc ι'] (Θ μ c cs) : Free (C.quadric Θ μ c cs) := by walk !

@[text_rule] theorem uncounted_afterAnswer [Under k ι υ] (under : ∀ y : ι → EN k, Free (Under.text (υ := υ) y))
    (P μ c d G H ξ η q a) : Free (C.afterAnswer P μ c d G H ξ η q a) := by walk !

end

end QL.P01
