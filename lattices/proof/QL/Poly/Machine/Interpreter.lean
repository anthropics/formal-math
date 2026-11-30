/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Machine.Flat
public import QL.Tree.Dag
public import QL.Tree.Interprets

/-! # The tree machine interprets itself -/

public section

namespace QL

open QL.BinaryTree

/-- An interpreter for handlers that take constantly many steps. -/
theorem exists_interprets {trap go back out} (ht : ConstTime trap := by build)
    (hg : ConstTime fun y => go y.hd y.tl.hd y.tl.tl.hd := by build)
    (hb : ConstTime fun y => back y.hd.hd y.hd.tl.hd y.hd.tl.tl.hd y.hd.tl.tl.tl y.tl := by build)
    (ho : ConstTime fun y => out y.hd y.tl := by build) :
    ∃ᵈ I, ∃ s, (∀ Γ, PBd Γ fun _ => s) ∧ Interprets trap go back out I s := by
  let over (y : BinaryTree) := if y.tl.tl = nil then nil ⫶ nil else y.tl.tl.hd.stops
  let trapped (y : BinaryTree) := if over y = nil then trap y.tl.tl.hd else nil
  have y := Computes.inp (Γ := .flat)
  have ends : Computes .flat over := y.tl.tl.ifNil (.const _) y.tl.tl.hd.foreign.tl.tl.tl.tl.tl
  obtain ⟨own, s₁, b₁, test⟩ : ConstTime trapped := (ends.ifNil (ht.computes y.tl.tl.hd) (.const _)).constTime
  obtain ⟨move, s₂, b₂, moves⟩ : ConstTime fun y => if over y = nil then
      nil ⫶ y.hd ⫶ (next y.tl.hd y.tl.tl.hd y.tl.tl.tl).1 ⫶ (next y.tl.hd y.tl.tl.hd y.tl.tl.tl).2
      else (nil ⫶ nil) ⫶ out y.hd y.tl.hd :=
    (ends.ifNil ((Computes.const _).cons (y.hd.cons (y.tl.hd.next y.tl.tl.hd y.tl.tl.tl)))
      ((Computes.const _).cons (ho.computes (y.hd.cons y.tl.hd)))).constTime
  obtain ⟨enter, s₃, b₃, enters⟩ := hg
  obtain ⟨leave, s₄, b₄, leaves⟩ := hb
  let host := comp (pair id (comp enter apply)) (pair (quote nil) leave)
  let body := comp (pair own id) (cond move host)
  have tested y k := (test y).branch (f := move) (g := host) (k := cond (loop body) id ⫶ k)
  have again (y k) : Steps 1 (nil ⫶ y) (cond (loop body) id ⫶ k) y (loop body ⫶ k) := .tag .refl
  have live x v (c : BinaryTree) l (hc : c.Goes) : over (x ⫶ v ⫶ c ⫶ l) = nil := c.stops_eq_nil.2 hc
  have finish y k (h : over y ≠ nil) : Steps (s₁ + s₂ + s₃ + s₄ + 20) y (loop body ⫶ k) (out y.hd y.tl.hd) k := by
    have chosen := tested y k
    rw [ite_eq_left (ite_eq_right h : trapped y = nil)] at chosen
    have moved : Eval move y ((nil ⫶ nil) ⫶ out y.hd y.tl.hd) s₂ := by simpa only [ite_eq_right h] using moves y
    exact (StepsIf.tag (chosen.trans ((moved _).trans (Eval.cond_cons .id k)))).mono (by omega)
  refine ⟨loop body, s₁ + s₂ + s₃ + s₄ + 20, fun Γ => ((((b₁ Γ).add (b₂ Γ)).add (b₃ Γ)).add (b₄ Γ)).add (.const 20),
    ⟨(op_ofUnary ..).trans_le (by decide), rfl⟩, by omega, fun x v c l k hc own => ?_, fun _ _ k => finish _ k nofun,
    fun _ _ _ k => finish _ k nofun, fun x v c l k hc other =>
      ⟨(ofUnary 6 ⫶ x ⫶ v ⫶ c ⫶ l) ⫶ pair (quote nil) leave ⫶ cond (loop body) id ⫶ k, ?_, fun r => ?_⟩⟩
  · have chosen := tested (x ⫶ v ⫶ c ⫶ l) k
    rw [ite_eq_left ((ite_eq_left (live x v c l hc)).trans own : trapped _ = nil)] at chosen
    have moved : Eval move (x ⫶ v ⫶ c ⫶ l) (nil ⫶ x ⫶ (next v c l).1 ⫶ (next v c l).2) s₂ := by
      simpa only [ite_eq_left (live x v c l hc)] using! moves (x ⫶ v ⫶ c ⫶ l)
    exact (chosen.trans ((moved _).trans (again ..))).mono (by omega)
  · have chosen := tested (x ⫶ v ⫶ c ⫶ l) k
    rw [ite_eq_right (mt (ite_eq_left (live x v c l hc)).symm.trans other : trapped _ ≠ nil)] at chosen
    exact (chosen.trans (.tag (.tag (.tag (.tag (((enters _).andThen ..).trans (.tag (.refl (n := 0))))))))).mono
      (by omega)
  · exact (StepsIf.tag ((Eval.quote.pair (leaves _) _).trans (again ..))).mono (by omega)

variable {Γ : Ctx} {n : Γ.ι → ℕ} {v k : Γ.ι → BinaryTree}

/-- A run is carried out step by step, and nothing is recorded. -/
theorem Computes.of_loose {y : Γ.ι → BinaryTree} (hv : Computes Γ v) (hk : Computes Γ k) (hn : PBd Γ n)
    (h : ∀ i, Loose (n i) (v i) (k i) (y i) nil) : Computes Γ y :=
  have ⟨_, _, hs, H⟩ := exists_interprets (trap := BinaryTree.foreign) (go := fun _ v _ => v)
    (back := fun _ v _ _ _ => v) (out := fun _ v => v)
  have ⟨_, _, t, e⟩ := (const nil).cons (hv.cons hk)
  ⟨_, _, (t.add ((hs Γ).add (hn.mul (hs Γ)))).add (.const 1),
    fun i => (e i).comp fun k => (H.steps nil k (h i)).trans (H.halt ..)⟩

end QL
