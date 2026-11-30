/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Short.FP
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes

/-! # What the clause «the program executes the text» does not bind

It binds the events of a run and their order. It does not bind the work between two events, nor would the stronger
clause that the record is handed back. -/

public section

namespace QL

open Crypto Prog Common

/-! ## A record need not be used -/

section
variable {ι : Type} {δ α β : ι → Type} [∀ i, Enc (δ i)] [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, δ i} {a : ∀ i, α i}
  {f : ∀ i, α i → β i}

/-- CONSISTENCY. The text records `a` and then `f a`. Some program executes it as soon as `a` and `f a` are found from
the input in polynomial time, `f a` in any `other` way. -/
theorem exists_fpByText_other (ha : Poly (.given x) a) (other : Poly (.given x) fun i => f i (a i)) :
    ∃ V C, FPByText V C x (fun i => (Alg.step [1] (a i)).bind fun y => .step [2] (f i y)) fun i => f i (a i) :=
  have ⟨s, C, closed⟩ := Feas.exists_fp (t := fun i => (Alg.step [1] (a i)).bind fun y => .step [2] (f i y))
    (.bind (.step _ ha) (.step _ (other.weaken.congr fun p => by rw [Alg.out_step.1 p.2.2])))
    fun _ => .step_bind (.step rfl)
  ⟨_, C, closed C le_rfl⟩

end

/-! ## Nor if the record is handed back -/

/-- The line `line` shows the value `a` to an oracle; the text goes on with the value that the oracle returns. -/
@[expose] def handIn {α : Type} [Enc α] [Dec α] (line : List ℕ) (a : α) :
    Alg (Ask (List ℕ × BinaryTree) fun _ => BinaryTree) α :=
  (query (line, enc a)).bind fun o => .pure (o.elim a dec)

/-- CONSISTENCY. The program must now go on from every value (`honest`). But where its own value comes back it may still
take any `other` way. -/
theorem feas_handIn_other {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Dec (α i)] [∀ i, Enc (β i)]
    [∀ i, DecidableEq (α i)] {a : ∀ i, α i} {f : ∀ i, α i → β i} (hd : PolyDec Γ α) (ha : Poly Γ a)
    (same : Poly (Γ.all α) fun p => p.2.1 = a p.1) (honest : Poly (Γ.all α) fun p => f p.1 p.2.1)
    (other : Poly Γ fun i => f i (a i)) :
    Feas Γ (fun _ => askAns leafCount) fun i => (handIn [1] (a i)).bind fun y => .pure (f i y) :=
  have shown := (Poly.const [1]).mk (Poly.var (Γ := Γ) (α := α) (P := fun _ _ => True)).enc
  have handed : Feas (Γ.all α) (fun _ => askAns leafCount) fun p => handIn [1] p.2.1 :=
    (feas_query shown shown.leafCount).bind
      (.pure ((Poly.optionCases (f := fun _ => dec) .var (.weakenSub (.weaken .var))
      (hd.weaken.weaken.weaken.app .var)).congr fun ⟨_, o, _⟩ => by cases o <;> rfl))
  have mixed : Poly (Γ.all α) fun p => if p.2.1 = a p.1 then f p.1 (a p.1) else f p.1 p.2.1 :=
    same.ite other.weaken.weakenSub honest.weakenSub
  have rest : Feas (Γ.all α) (fun _ => askAns (O := fun _ : List ℕ × BinaryTree => BinaryTree) leafCount)
      fun p => .pure (f p.1 p.2.1) := .pure (mixed.congr fun p => by split <;> simp_all)
  (handed.le (Ctx.Le.refl.cut ha fun _ => trivial)).bind (rest.le (Ctx.Le.refl.ext.cut .var fun _ => trivial))

end QL
