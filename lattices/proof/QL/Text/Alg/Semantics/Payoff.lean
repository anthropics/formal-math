/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Mean
public import Mathlib.Basic.ENNReal.Inv
public import QL.Tactic.Small

/-! # The values of executions; what records do to them -/

public section

open scoped ENNReal

namespace QL

variable {ω ω' σ σ₀ V : Type}

/-- Values of executions: numbers, or numbers that depend on the state of the oracles; prices are added to them. -/
class Payoff (V : Type) [CompleteLattice V] [HAdd ℝ≥0∞ V V] : Prop where
  zero_add (v : V) : (0 : ℝ≥0∞) + v = v
  add_assoc (x y : ℝ≥0∞) (v : V) : x + y + v = x + (y + v)
  add_le_add {x y : ℝ≥0∞} {v w : V} : x ≤ y → v ≤ w → x + v ≤ y + w
  add_sInf (x : ℝ≥0∞) (A : Set V) : x + sInf A = ⨅ v ∈ A, x + v

instance : Payoff ℝ≥0∞ := ⟨zero_add, add_assoc, add_le_add, fun _ _ => by simp only [sInf_eq_iInf, ENNReal.add_iInf]⟩

@[simp] theorem Payoff.add_apply [HAdd ℝ≥0∞ V V] (x : ℝ≥0∞) (f : ω → V) (m) : (x + f) m = x + f m := rfl

section
variable [CompleteLattice V] [HAdd ℝ≥0∞ V V] [Payoff V]

theorem Payoff.add_iInf {ι : Sort*} (x : ℝ≥0∞) (f : ι → V) : x + ⨅ i, f i = ⨅ i, x + f i := by
  rw [iInf, add_sInf, iInf_range]

instance : Payoff (ω → V) :=
  ⟨fun _ => funext fun _ => Payoff.zero_add _, fun _ _ _ => funext fun _ => Payoff.add_assoc ..,
    fun h h' m => Payoff.add_le_add h (h' m), fun _ _ => funext fun _ => by
      simp only [sInf_eq_iInf, iInf_apply, Payoff.add_apply, Payoff.add_iInf]⟩

theorem Payoff.add_left_comm (x y : ℝ≥0∞) (v : V) : x + (y + v) = y + (x + v) := by
  rw [← add_assoc, ← add_assoc, add_comm]

@[gcongr] theorem Payoff.add_le_add_right {v w : V} (h : v ≤ w) (x : ℝ≥0∞) : x + v ≤ x + w := add_le_add le_rfl h

theorem Payoff.add_top (x : ℝ≥0∞) : x + (⊤ : V) = (⊤ : V) := by simpa using add_sInf x (∅ : Set V)

theorem Payoff.le_add_self (x : ℝ≥0∞) (v : V) : v ≤ x + v := (zero_add v).ge.trans (add_le_add zero_le le_rfl)

end

/-- What recording a value does to the value of the rest of an execution. -/
class Marking (V : Type) [CompleteLattice V] [HAdd ℝ≥0∞ V V] where
  mark : BinaryTree → V → V
  le (v : BinaryTree) (x y : V) (c : ℝ≥0∞) : x ≤ c + y → mark v x ≤ c + mark v y
  add_le (v : BinaryTree) (y : V) (c : ℝ≥0∞) : c + mark v y ≤ mark v (c + y)

/-- Records are not seen. -/
@[instance_reducible] instance (priority := low) Marking.unseen [CompleteLattice V] [HAdd ℝ≥0∞ V V] : Marking V :=
  ⟨fun _ x => x, fun _ _ _ _ => id, fun _ _ _ => le_rfl⟩

theorem Marking.mono [CompleteLattice V] [HAdd ℝ≥0∞ V V] [Payoff V] {_ : Marking V} (v : BinaryTree) {x y : V}
    (h : x ≤ y) : mark v x ≤ mark v y :=
  (le v x y 0 (h.trans (Payoff.zero_add _).ge)).trans (Payoff.zero_add _).le

/-- No bound is claimed for executions that record a value. -/
@[expose, instance_reducible] def Marking.forbid [CompleteLattice V] [HAdd ℝ≥0∞ V V] [Payoff V] : Marking V :=
  ⟨fun _ _ => ⊤, fun _ _ _ c _ => (Payoff.add_top c).ge, fun _ _ _ => le_top⟩

/-- Records do not touch the state of the oracles. -/
@[expose, instance_reducible] def Marking.pi [CompleteLattice V] [HAdd ℝ≥0∞ V V] (ω : Type) (m : Marking V) :
    Marking (ω → V) :=
  ⟨fun v x s => m.mark v (x s), fun v _ _ c h s => m.le v _ _ c (h s), fun v _ c _ => m.add_le v _ c⟩

/-- Records are seen as before; the state of the structure does not matter. -/
@[expose, instance_reducible] def Marking.beside (σ : Type) [m : Marking (ω → ℝ≥0∞)] : Marking (σ × ω → ℝ≥0∞) where
  mark v x μ := m.mark v (fun ν => x (μ.1, ν)) μ.2
  le v _ _ c h μ := m.le v _ _ c (fun ν => h (μ.1, ν)) μ.2
  add_le v _ c μ := m.add_le v _ c μ.2

theorem Marking.mono_apply {m : Marking (ω → ℝ≥0∞)} (v : BinaryTree) {x y : ω → ℝ≥0∞} (h : ∀ μ, x μ ≤ y μ) (μ) :
    m.mark v x μ ≤ m.mark v y μ := mono (x := x) (y := y) v h μ

/-- Records keep values in order, on states related by `R`. -/
@[expose] def Marking.Rel (m' : Marking (ω' → ℝ≥0∞)) (m : Marking (ω → ℝ≥0∞)) (R : ω' → ω → Prop) : Prop :=
  ∀ v x' x, (∀ μ' μ, R μ' μ → x' μ' ≤ x μ) → ∀ μ' μ, R μ' μ → m'.mark v x' μ' ≤ m.mark v x μ

theorem Marking.rel_beside {m : Marking (ω → ℝ≥0∞)} {R : σ₀ → σ → Prop} :
    (beside σ₀).Rel (beside σ) fun μ₀ (μ : σ × ω) => R μ₀.1 μ.1 ∧ μ₀.2 = μ.2 := by
  rintro v x₀ x le ⟨s₀, μ⟩ ⟨s, _⟩ ⟨rel, rfl⟩
  exact Marking.mono_apply v (fun ν => le (s₀, ν) (s, ν) ⟨rel, rfl⟩) μ

end QL
