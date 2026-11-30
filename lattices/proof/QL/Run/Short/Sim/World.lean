/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Wp
public import QL.Tree.Dag
public import QL.Tree.Host
public import QL.Text.Alg.Semantics.Rules

/-! # Valuations of the runs of the tree machine

Long data lie on stacks of symbols; two instructions push a symbol and pop one. The space of a configuration `(v, k)` is
`dag (v ⫶ k)`. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg

/-- Whether programs run without a bound for the space. -/
class Space where
  free : Prop

/-- The space is bounded. -/
@[reducible] instance Space.bounded : Space := ⟨False⟩

/-- Nothing is claimed of the space, so that answers may have any size. -/
@[expose, reducible] def Space.any : Space := ⟨True⟩

/-- The bound `n`, if the space counts. -/
@[expose] noncomputable def Space.bound [space : Space] (n : ℕ) : ℕ∞ := ⨅ _ : ¬space.free, n

theorem Space.le_bound {space : Space} {m n : ℕ} : m ≤ bound n ↔ space.free ∨ m ≤ n := by
  by_cases free : space.free <;> simp [bound, free]

/-- The tree `v` has at most `n` cells beside those of `A`, if the space counts. -/
@[expose] def BinaryTree.Fresh [space : Space] (A v : BinaryTree) (n : ℕ) : Prop := space.free ∨ New A v n

theorem BinaryTree.Fresh.imp {space : Space} {A v A' v' n n'} (h : Fresh A v n) (e : New A v n → New A' v' n') :
    Fresh A' v' n' := h.imp_right e

namespace Tape

/-- A bit, or the mark `none`. -/
abbrev Sym : Type := Option Bool

/-- The contents of the stacks, the top first. -/
@[expose] def St : Type := ℕ → List Sym

/-- The symbols `l` are put on the stack `j`, the head of `l` on top. -/
@[expose] def St.put (σ : St) (j : ℕ) (l : List Sym) : St := Function.update σ j (l ++ σ j)

/-- The top of the stack `j`; the mark if it is empty. -/
@[expose] def St.top (σ : St) (j : ℕ) : Sym := (σ j).headD none

/-- The top of the stack `j` is removed. -/
@[expose] def St.pop (σ : St) (j : ℕ) : St := Function.update σ j (σ j).tail

/-- No stack is higher than `H`. -/
@[expose] def St.Le (σ : St) (H : ℕ∞) : Prop := ∀ j, ((σ j).length : ℕ∞) ≤ H

@[simp] theorem St.put_nil {σ : St} {j : ℕ} : σ.put j [] = σ := Function.update_eq_self ..

/-- Empty stacks. -/
@[expose] def St.nil : St := fun _ => []

theorem St.Le.mono {σ : St} {H H' : ℕ∞} (h : σ.Le H) (le : H ≤ H') : σ.Le H' := fun j => (h j).trans le

/-- The steps, and the room, that recording `v` may take. -/
@[expose] def noteCost (v : BinaryTree) : ℕ := 64 * v.prefixCode.length + 200

/-- A valuation of the runs of the machine with `width` stacks of height at most `height`; `ω` is the state of the
oracles.
Values of `noteCost` at most `most` are recorded as `marking` says. -/
structure World (ω : Type) : Type where
  T : ℕ → BinaryTree → BinaryTree → St → ω → ℝ≥0∞
  τ : ℝ≥0∞
  cap : ℕ∞ := ⊤
  width : ℕ := 0
  height : ℕ∞ := ⊤
  most : ℕ∞ := ⊤
  marking : Marking (ω → ℝ≥0∞)
  zero : ∀ v k σ μ, T 0 v k σ μ = 0
  mono : ∀ n v k σ μ, T n v k σ μ ≤ T (n + 1) v k σ μ
  step : ∀ n v c k σ μ, c.Own → c.Quiet → dag (v ⫶ c ⫶ k) ≤ cap →
    T (n + 1) v (c ⫶ k) σ μ ≤ τ + T n (next v c k).1 (next v c k).2 σ μ
  note : ∀ n v k σ μ, dag (enc v.prefixCode ⫶ noteC ⫶ k) + noteCost v ≤ cap → noteCost v ≤ most →
    T (n + 1) (enc v.prefixCode) (noteC ⫶ k) σ μ ≤ noteCost v * τ + marking.mark v (T n nil k σ) μ
  push : ∀ n (j : ℕ) (s : Sym) k σ μ, j < width → ((σ j).length : ℕ∞) < height → dag (enc (j, s) ⫶ pushC ⫶ k) ≤ cap →
    T (n + 1) (enc (j, s)) (pushC ⫶ k) σ μ ≤ τ + T n nil k (σ.put j [s]) μ := by nofun
  pop : ∀ n (j : ℕ) k σ μ, j < width → dag (enc j ⫶ popC ⫶ k) ≤ cap →
    T (n + 1) (enc j) (popC ⫶ k) σ μ ≤ τ + T n (enc (σ.top j)) k (σ.pop j) μ := by nofun
  stamp : ∀ n (v : BinaryTree) k (σ : St) μ, 0 < width → dag (nil ⫶ stampC ⫶ k) ≤ cap →
    T (n + 1) nil (stampC ⫶ k) (σ.put 0 (v.prefixCode.map some ++ [none])) μ ≤
      (1 + v.prefixCode.length : ℕ) * τ + marking.mark v (T n nil k σ) μ := by nofun

/-- A valuation without stacks that takes the instruction `noteC` for a step like any other. -/
structure Quiet (ω : Type) : Type where
  T : ℕ → BinaryTree → BinaryTree → St → ω → ℝ≥0∞
  τ : ℝ≥0∞
  cap : ℕ∞ := ⊤
  zero : ∀ v k σ μ, T 0 v k σ μ = 0
  mono : ∀ n v k σ μ, T n v k σ μ ≤ T (n + 1) v k σ μ
  step : ∀ n v c k σ μ, c.Own → dag (v ⫶ c ⫶ k) ≤ cap →
    T (n + 1) v (c ⫶ k) σ μ ≤ τ + T n (next v c k).1 (next v c k).2 σ μ

/-- Records are not seen. -/
@[expose, reducible] noncomputable def Quiet.world {ω : Type} (W : Quiet ω) : World ω :=
  { W with
    marking := .unseen
    step n v c k σ μ h _ := W.step n v c k σ μ h
    note n v k σ μ d _ := (W.step n _ noteC k σ μ (by decide) (le_self_add.trans d)).trans
      (add_le_add_left (le_mul_of_one_le_left' (Nat.one_le_cast.2 (by simp [noteCost]))) _) }

/-- The value of a text, with the records as `W` sees them. -/
scoped[QL] notation:max "wp[" W "] " t:max E:max τ:max f:max =>
  @QL.Alg.wp _ _ _ _ (QL.Tape.World.marking W) E τ _ t f

/-- There is room for `m` more cells than the configuration `(v, k)` takes, and for a record that costs `m`. -/
@[expose] def World.Room [space : Space] {ω : Type} (W : World ω) (v k : BinaryTree) (m : ℕ) : Prop :=
  ((dag (v ⫶ k) + m : ℕ) : ℕ∞) ≤ W.cap ∧ (m : ℕ∞) ≤ W.most ∧ (space.free → W.cap = ⊤)

namespace World

variable {space : Space} {ω : Type} {W : World ω} {v k w l : BinaryTree} {m n t : ℕ}

theorem Room.fresh (h : W.Room v k m) (e : Fresh (v ⫶ k) (w ⫶ l) t) (le : t + n ≤ m) : W.Room w l n :=
  ⟨e.elim (fun free => le_top.trans (h.2.2 free).ge) fun e =>
    le_trans (Nat.cast_le.2 (by have := e.dag_le; omega)) h.1, le_trans (Nat.cast_le.2 (by omega)) h.2.1, h.2.2⟩

theorem Room.new (h : W.Room v k m) (e : New (v ⫶ k) (w ⫶ l) t) (le : t + n ≤ m) : W.Room w l n := h.fresh (.inr e) le

theorem Room.fits (h : W.Room v k m) : dag (v ⫶ k) ≤ W.cap := le_trans (Nat.cast_le.2 le_self_add) h.1

theorem Room.mono (h : W.Room v k m) (le : n ≤ m) : W.Room v k n := h.new .refl (by omega)

theorem Room.steps (h : W.Room v k m) (e : Steps t v k w l) (le : 14 * t + n ≤ m) : W.Room w l n := h.new e.new le

theorem steps_of_le (h : Steps t v k w l) (r : ((dag (v ⫶ k) + 14 * t : ℕ) : ℕ∞) ≤ W.cap) (n σ μ) :
    W.T n v k σ μ ≤ t * W.τ + W.T n w l σ μ := by
  induction h generalizing n with
  | refl => exact le_add_self
  | @step t v c k _ _ h plain _ ih =>
    cases n with
    | zero => simp [W.zero]
    | succ n =>
      have grows := (New.step v c k).dag_le
      refine (W.step n _ _ _ σ μ h plain (le_trans (Nat.cast_le.2 le_self_add) r)).trans ?_
      grw [ih (le_trans (Nat.cast_le.2 (by omega)) r) n, W.mono n]
      push_cast; rw [add_mul, one_mul, add_comm _ W.τ, add_assoc]

theorem steps (h : Steps t v k w l) (r : W.Room v k m) (le : 14 * t ≤ m) (n σ μ) :
    W.T n v k σ μ ≤ t * W.τ + W.T n w l σ μ := steps_of_le h (r.mono le).1 n σ μ

end World

end Tape

end QL
