/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Guest
import QL.Given.Interp.Proc
import QL.Close.Short.ToPoly
import QL.Given.Interp.Course

/-! # A program with zero error between two formats -/

public section

namespace QL

open Alg Crypto ModuleLattices

/-- The output may be read as any object with the same tree. -/
theorem SolvesWithin.of_enc {α β γ : Type} [Enc α] [Enc β] [Enc γ] {P κ N} {x : α} {good : β → Prop} {good' : γ → Prop}
    (h : SolvesWithin P κ x N good) (imp : ∀ y, good y → ∃ z, good' z ∧ enc z = enc y) :
    SolvesWithin P κ x N good' := by
  intro input given
  obtain ⟨qubits, T, m, time, width, halts, finds⟩ := h input given
  refine ⟨qubits, T, m, time, width, halts, finds.mono fun r ⟨y, fine, said⟩ => ?_⟩
  obtain ⟨z, fine', same⟩ := imp y fine
  exact ⟨z, fine', by rwa [Says, bitsOf, same]⟩

section
variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {n k k' time : Γ.ι → ℕ}

/-- A number of steps that suffices is computed. -/
private theorem exists_clock (C : ℕ) (input : Poly Γ x) (hn : ∀ i, 1 ≤ n i) (le : ∀ i, k i ≤ k' i)
    (exponent : Poly Γ fun i => budgetExp (n i) (k' i)) (room : PBd Γ fun i => 2 ^ budgetExp (n i) (k' i)) :
    ∃ time : Γ.ι → ℕ, PolyU Γ time ∧ ∀ i, steps C (n i) (k i) (wordsOf (x i)).length ≤ time i := by
  exact ⟨_, un_budgetTime (2 * C ^ 3, C) exponent room input.un_wordBits, fun i => (steps_le_budgetTime (hn i)).trans
    (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (budget_le_of_le (le i)) _)))⟩

/-- What an execution has written, rewritten by `g`. -/
private noncomputable def rewritten (g : BinaryTree → BinaryTree) {m : ℕ} (o : Option (BitVec m × ℕ)) :
    Option BinaryTree := (o.bind fun z => Common.said z.1).map g

private theorem prompt_around {Q t} (runner : Runner Q t) {g : Γ.ι → BinaryTree → BinaryTree} (input : Poly Γ x)
    (clock : PolyU Γ time) (back : Poly (Γ.all fun _ => BinaryTree) fun y => g y.1 y.2.1) :
    Long.Prompt Γ fun i => (t (.on (x i) (time i))).bind fun o => .pure (rewritten (g i) o) := by
  have query := Poly.runQuery_on input clock
  have said : Poly (Γ.all fun i => BitVec (time i)) fun p => (Common.said p.2.1 : Option BinaryTree) :=
    ProgramTable.poly_said (γ := fun _ => BinaryTree) .val clock.weaken .var
  have heard : Poly (Γ.all fun i => Option (BitVec (time i) × ℕ)) fun p =>
      (p.2.1.bind fun z => Common.said z.1 : Option BinaryTree) :=
    Poly.var.option_bind (Poly.feed (Γ := Γ) (f := fun i (r : BitVec (time i)) => (Common.said r : Option BinaryTree))
      said (Ctx.Le.refl (Γ := Γ)).ext.ext Poly.var.fst fun _ => trivial)
  have reads : Poly (Γ.all fun i => Option (BitVec (time i) × ℕ)) fun p => rewritten (g p.1) p.2.1 :=
    heard.option_map (Poly.feed (f := g) back (Ctx.Le.refl (Γ := Γ)).ext.ext .var fun _ => trivial)
  exact (runner.served.call (q := fun i => .on (x i) (time i)) query fun _ => trivial).map
    (Poly.feed (Γ := Γ) (f := fun i (o : Option (BitVec (time i) × ℕ)) => rewritten (g i) o) reads
      (Ctx.Le.refl (Γ := Γ)).ext .var fun _ => trivial)

end

private theorem noError_around {α : Type} [Enc α] {x : α} {Q t} (runner : Runner Q t) {g : BinaryTree → BinaryTree}
    {N : ℝ} {T : ℕ} {good : BinaryTree → Prop} (h : SolvesWithin Q (wordsOf x).length x N fun y => good (g y))
    (early : N ≤ T) : NoError ((t (.on x T)).bind fun o => .pure (rewritten g o)) good := by
  obtain ⟨ν, out, law⟩ := runner.law (.on x T)
  obtain ⟨-, fails, right⟩ := h.outputLaw early law
  have whole := out.map (rewritten g)
  refine ⟨fun _ o y mem => ?_, (whole.prob _).trans_le ((PMF.toOuterMeasure_map_none ..).trans_le fails)⟩
  obtain ⟨z, occurs, same⟩ := (PMF.mem_support_map_iff ..).1 (whole.sure _ o)
  obtain ⟨y, said, rfl⟩ := Option.map_eq_some_iff.1 (same.trans mem)
  exact right y ((PMF.mem_support_map_iff ..).2 ⟨z, occurs, said⟩)

variable {ι : Type} {α α' : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (α' i)] {x : ∀ i, α i} {x' : ∀ i, α' i}
  {n k k' : ι → ℕ}

/-- ONE program computes the input `x i` of `Q` from its own input `x' i`, executes `Q`, and rewrites the output by `g`.
It computes `n` and a number `k'` between `k` and `c k`. -/
theorem SolvesWithin.exists_around (Q : Prog Empty Empty) (C : ℕ) {g : ι → BinaryTree → BinaryTree}
    (front : Poly (.given x') x) (back : Poly ((Ctx.given x').all fun _ => BinaryTree) fun y => g y.1 y.2.1)
    (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (c : ℕ) (pn : Poly (.given x') n) (pk : Poly (.given x') k')
    (le : ∀ i, k i ≤ k' i) (le' : ∀ i, k' i ≤ c * k i) :
    ∃ P C', ∀ i (β γ : Type) [Enc β] [Enc γ] (good : β → Prop) (good' : γ → Prop),
      (∀ y, good y → ∃ z, good' z ∧ enc z = g i (enc y)) →
      (∀ κ, 1 ≤ κ → SolvesWithin Q κ (x i) (steps C (n i) (k i) κ) good) →
        ∀ κ, SolvesWithin P κ (x' i) (steps C' (n i) (k i) κ) good' := by
  obtain ⟨t, runner⟩ := exists_runner Q
  have up : (budgeted n k fun i => enc (x' i)).Le (.given x') fun i => i := Poly.le_given polyT_budgeted
  obtain ⟨time, clock, early⟩ := exists_clock C (front.le up) hn le ((pn.budgetExp pk).le up)
    ((pbd_budgeted.pow (c ^ 8)).of_le fun i => two_pow_budgetExp_le (le' i))
  obtain ⟨s, C', carries⟩ := (prompt_around runner (front.le up) clock
    (Poly.feed (f := g) back up.ext .var fun _ => trivial)).carries hn hk c pn pk le le'
      (key := fun i => enc (n i, k' i)) (.of_enc (p := fun i => (n i, k' i)) id)
  refine ⟨s.prog, C', fun i β γ _ _ good good' imp solves κ input given => ?_⟩
  exact ((carries C' le_rfl).solvesWithin given.begins.pos (noError_around runner
    (good := fun y => ∃ z, good' z ∧ enc z = y) ((solves _ (length_wordsOf_pos (x i))).of_enc fun y fine =>
      ⟨enc y, imp y fine, rfl⟩) (early i))).of_enc (fun _ => id) input given

/-- The second part of the output is left out. -/
theorem SolvesWithin.exists_first (Q : Prog Empty Empty) (C : ℕ) (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, 1 ≤ k i) (c : ℕ)
    (pn : Poly (.given x) n) (pk : Poly (.given x) k') (le : ∀ i, k i ≤ k' i) (le' : ∀ i, k' i ≤ c * k i) :
    ∃ P C', ∀ i (β γ : Type) [Enc β] [Enc γ] (good : β → Prop),
      (∀ κ, 1 ≤ κ → SolvesWithin Q κ (x i) (steps C (n i) (k i) κ) fun o : β × γ => good o.1) →
        ∀ κ, SolvesWithin P κ (x i) (steps C' (n i) (k i) κ) good :=
  have ⟨P, C', h⟩ := exists_around Q C (g := fun _ => .hd) .given Poly.var.val_hd hn hk c pn pk le le'
  ⟨P, C', fun i _ _ _ _ good => h i _ _ _ good fun o fine => ⟨o.1, fine, rfl⟩⟩

end QL
