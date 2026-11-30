/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Rules
public import QL.Quantum.Uniform.Op
public import QL.Quantum.Stream.Rules.Frame

/-! # Registers of which one cell is in use and the rest lies on the trash -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree
open scoped Kronecker

theorem Lay.inj_raw (n b : ℕ) : (Lay.raw n b).Inj := fun _ _ _ h => funext fun k => funext fun i =>
  (finTwoEquiv : ZMod 2 ≃ Bool).injective
    (by simpa [Lay.raw, finTwoEquiv, Bool.beq_eq_decide_eq] using! congrFun (h k k.2) i)

namespace Lay

variable {A B C : Type}

/-- The first cell holds `c x`. -/
@[expose] def mark [Enc C] (c : A → C) (γ : Lay A) : Lay A := (cell.prod γ).comap fun x => (c x, x)

/-- The first cells hold `c x`, which lies as `κ` says; `mark` is the case of one cell. -/
@[expose] def front (κ : Lay C) (c : A → C) (γ : Lay A) : Lay A := (κ.prod γ).comap fun x => (c x, x)

/-- `c x` is put on top of the trash. -/
@[expose] def shed [Enc C] (γ : Lay A) (c : A → C) : Lay A := (γ.prod junk).comap fun x => (x, c x)

/-- On the trash, first `x` and then a block of `g` cells that depends on it. -/
@[expose] def pile {B : A → Type} (γ : Lay A) (g : ℕ) (β : ∀ x, Lay (B x)) : Lay (Σ x, B x) :=
  ⟨0, γ.g + g, fun _ _ _ => false, fun x k => if k < γ.g then γ.trash x.1 k else (β x.1).trash x.2 (k - γ.g)⟩

theorem code_injective : code.Injective := fun v v' e =>
  (parse_pad (n := 2 * (v.size + v'.size)) (by omega)).symm.trans
    ((congrArg parse (List.map_congr_left fun k _ => congrFun e k)).trans (parse_pad (v := v') (by omega)))

theorem Inj.comap {α : Lay A} (h : α.Inj) {f : B → A} (hf : f.Injective) : (α.comap f).Inj :=
  fun _ _ e e' => hf (h _ _ e e')

theorem inj_cell [Enc A] [Enc.Injective A] :
    (cell : Lay A).Inj := fun _ _ e _ => Enc.Injective.inj (code_injective (e 0 one_pos))

theorem inj_junk [Enc A] [Enc.Injective A] :
    (junk : Lay A).Inj := fun _ _ _ e => Enc.Injective.inj (code_injective (e 0 one_pos))

theorem left_of_prod {α : Lay A} {β : Lay B} (h : α.Inj) {x y : A × B}
    (e : ∀ k < (α.prod β).w, (α.prod β).work x k = (α.prod β).work y k)
    (e' : ∀ k < (α.prod β).g, (α.prod β).trash x k = (α.prod β).trash y k) : x.1 = y.1 :=
  h _ _ (fun k hk => by simpa [prod, hk] using e k (Nat.lt_add_right _ hk))
    fun k hk => by simpa [prod, hk] using e' k (Nat.lt_add_right _ hk)

theorem right_of_prod {α : Lay A} {β : Lay B} (h : β.Inj) {x y : A × B}
    (e : ∀ k < (α.prod β).w, (α.prod β).work x k = (α.prod β).work y k)
    (e' : ∀ k < (α.prod β).g, (α.prod β).trash x k = (α.prod β).trash y k) : x.2 = y.2 :=
  h _ _ (fun k hk => by simpa [prod] using e (α.w + k) (Nat.add_lt_add_left hk _))
    fun k hk => by simpa [prod] using e' (α.g + k) (Nat.add_lt_add_left hk _)

theorem Inj.prod {α : Lay A} {β : Lay B} (h : α.Inj) (h' : β.Inj) : (α.prod β).Inj :=
  fun _ _ e e' => Prod.ext (left_of_prod h e e') (right_of_prod h' e e')

theorem Inj.mark [Enc C] {γ : Lay A} (h : γ.Inj) (c : A → C) : (mark c γ).Inj := fun _ _ e e' => right_of_prod h e e'

theorem Inj.shed [Enc C] {γ : Lay A} (h : γ.Inj) (c : A → C) : (γ.shed c).Inj := fun _ _ e e' => left_of_prod h e e'

theorem Inj.dropped {α : Lay A} (h : α.Inj) : α.dropped.Inj := fun _ _ _ e =>
  h _ _ (fun k hk => by simpa [Lay.dropped] using e (α.g + k) (Nat.add_lt_add_left hk _))
    fun k hk => by simpa [Lay.dropped, hk] using e k (Nat.lt_add_right _ hk)

theorem Inj.pile {B : A → Type} {γ : Lay A} {g : ℕ} {β : ∀ x, Lay (B x)} (h : γ.Inj) (hw : γ.w = 0)
    (h' : ∀ x, (β x).w = 0 ∧ (β x).g = g ∧ (β x).Inj) : (γ.pile g β).Inj := by
  rintro ⟨x, b⟩ ⟨x', b'⟩ - e
  obtain rfl : x = x' := h _ _ (by simp [hw]) fun k hk => by simpa [Lay.pile, hk] using e k (Nat.lt_add_right _ hk)
  exact congrArg _ ((h' x).2.2 _ _ (by simp [(h' x).1]) fun k hk => by
    simpa [Lay.pile] using e (γ.g + k) (Nat.add_lt_add_left ((h' x).2.1 ▸ hk) _))

theorem Inj.pi {α : Lay A} (h : α.Inj) (n : ℕ) : (α.pi n).Inj := fun x y e e' => funext fun i => by
  have key {w k : ℕ} (hk : k < w) : (w * i + k) / w = i ∧ (w * i + k) % w = k ∧ w * i + k < n * w :=
    ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk],
      by nlinarith [i.2]⟩
  refine h _ _ (fun k hk => ?_) fun k hk => ?_
  · simpa [Lay.pi, key hk] using e _ (key hk).2.2
  · simpa [Lay.pi, key hk] using e' _ (key hk).2.2

theorem Agree.comap (α : Lay A) (f : B → A) : (α.comap f).Agree α f := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Agree.symm {α : Lay A} {β : Lay B} {e : B ≃ A} (h : β.Agree α e) : α.Agree β e.symm :=
  ⟨h.g.symm, fun a k i => by rw [h.work, e.apply_symm_apply],
    fun a k hk => by rw [h.trash _ _ (h.g ▸ hk), e.apply_symm_apply]⟩

end Lay

/-- Two layouts that are given by the constructions above agree. -/
macro "lay_agree" : tactic => `(tactic| (
  try dsimp only [Lay.mark, Lay.shed, Lay.pile, Lay.comap, Lay.prod, Lay.cell, Lay.junk, Lay.unit, Lay.dropped,
    Lay.sigma]
  refine ⟨?_, fun x k i => ?_, fun x k hk => ?_⟩
  · simp [Lay.mark, Lay.shed, Lay.pile, Lay.comap, Lay.prod, Lay.cell, Lay.junk, Lay.unit, Lay.dropped,
      Lay.sigma, *] <;> omega
  · rcases k with _ | _ | _ | k <;>
      simp [Lay.mark, Lay.shed, Lay.pile, Lay.comap, Lay.prod, Lay.cell, Lay.junk, Lay.unit, Lay.dropped, Lay.sigma,
        show Lay.code (enc ()) = _ from Lay.code_nil, *] <;> rfl
  · simp only [Lay.mark, Lay.shed, Lay.pile, Lay.comap, Lay.prod, Lay.cell, Lay.junk, Lay.unit, Lay.dropped,
      Lay.sigma] at hk ⊢ <;> grind))

/-! ## Qubits without a code -/

/-- A cell of `b` qubits. -/
@[expose] def rawCell (b : ℕ) : Lay (Bits b) :=
  ⟨1, 0, fun x _ i => if h : i < b then decide (x ⟨i, h⟩ = 1) else false, fun _ _ _ => false⟩

theorem inj_rawCell (b : ℕ) : (rawCell b).Inj := fun _ _ h _ => funext fun i =>
  (finTwoEquiv : ZMod 2 ≃ Bool).injective
    (by simpa [rawCell, finTwoEquiv, Bool.beq_eq_decide_eq] using! congrFun (h 0 one_pos) i)

namespace Lay

variable {A B : Type} {α : Lay A} {β : Lay B}

/-- The cells determine the basis state; found by instance search. -/
class Faithful (α : Lay A) : Prop where
  inj : α.Inj

instance : unit.Faithful := ⟨fun _ _ _ _ => rfl⟩
instance [Enc A] [Enc.Injective A] : (cell : Lay A).Faithful := ⟨inj_cell⟩
instance [Enc A] [Enc.Injective A] : (junk : Lay A).Faithful := ⟨inj_junk⟩
instance {n b} : (raw n b).Faithful := ⟨inj_raw n b⟩
instance {b} : (rawCell b).Faithful := ⟨inj_rawCell b⟩
instance [h : α.Faithful] [h' : β.Faithful] : (α.prod β).Faithful := ⟨h.inj.prod h'.inj⟩
instance [h : α.Faithful] {n} : (α.pi n).Faithful := ⟨h.inj.pi n⟩
instance [h : α.Faithful] : α.dropped.Faithful := ⟨h.inj.dropped⟩
instance [h : (α.prod β).Faithful] : ((α.prod β).comap Prod.swap).Faithful := ⟨h.inj.comap Prod.swap_injective⟩

theorem Agree.inj {f : B → A} (h : β.Agree α f) (hα : α.Inj) (hf : f.Injective) : β.Inj := fun b b' work trash =>
  hf (hα _ _ (fun k hk => funext fun i => by
      have := h.work b k i; have := h.work b' k i; have := fun lt => congrFun (work k lt) i; grind)
    fun k hk => by rw [← h.trash _ _ (h.g ▸ hk), ← h.trash _ _ (h.g ▸ hk), trash k (h.g ▸ hk)])

end Lay

end QL
