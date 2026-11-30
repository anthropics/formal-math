/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Wp
public import Crypto.Comp.Qubits

/-! # The value of a computation

A valuation bounds, for each effect, what follows it. The worst case, means over the answers, Born's rule and the number
of qubits are valuations. -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree
open scoped ENNReal

universe u v

variable {Ω Ξ ω : Type} {α : Type u} {β : Type v} {Θ : QSig Ω Ξ}

/-- The effects of a program, as an interface. -/
@[expose, reducible] def effSig (Θ : QSig Ω Ξ) : Interface := ⟨Σ e, Θ.effects.In e, fun q => Θ.effects.Out q.1⟩

/-- The value of a computation from the state `μ`, if the results are worth `f`. -/
@[expose] noncomputable def val (V : FnT (effSig Θ) ω) : Comp Θ α → (α → ω → ℝ≥0∞) → ω → ℝ≥0∞
  | .done a, f => f a
  | .ask e q k, f => V ⟨e, q⟩ fun a => val V (k a) f

variable {V : FnT (effSig Θ) ω} {t : Comp Θ α} {f g : α → ω → ℝ≥0∞} {c : ℝ≥0∞} {μ : ω}

@[simp] theorem val_done (a : α) : val V (.done a) f = f a := rfl

@[simp] theorem val_map (φ : β → α) (t : Comp Θ β) : val V (t.map φ) f = val V t fun b => f (φ b) := by
  induction t with
  | done => rfl
  | ask e q k ih => simp only [map_ask, val, ih]

theorem val_bind (t : Comp Θ β) (k : β → Comp Θ α) : val V (t.bind k) f = val V t fun b => val V (k b) f := by
  induction t with
  | done => rfl
  | ask e q k ih => simp only [ask_bind, val, ih]

theorem val_le (hV : V.Good ⊤) (h : ∀ es a, t.Path es a → ∀ μ, f a μ ≤ c + g a μ) (μ) :
    val V t f μ ≤ c + val V t g μ := by
  induction t generalizing μ with
  | done => exact h _ _ (.done _) μ
  | ask e q k ih => exact hV.le _ _ _ c (fun a _ μ => ih a (fun _ _ p => h _ _ (.ask a p)) μ) μ

/-- Computations of the same shape, the results of the first being worth less. -/
theorem val_le_of_rel (hV : V.Good ⊤) {u : Comp Θ β} {g : β → ω → ℝ≥0∞} (h : Rel (fun a b => ∀ μ, f a μ ≤ g b μ) t u)
    (μ) : val V t f μ ≤ val V u g μ := by
  induction h generalizing μ with
  | done h => exact h μ
  | ask _ ih => exact hV.mono_apply _ (fun a _ => ih a) μ

/-- Computations of the same shape, the results of the first being worth at most `x` more. -/
theorem val_le_add_of_rel {u : Comp Θ β} {g : β → ω → ℝ≥0∞} {x : ℝ≥0∞} (hV : V.Good ⊤)
    (h : Rel (fun a b => ∀ μ, f a μ ≤ x + g b μ) t u) (μ) : val V t f μ ≤ x + val V u g μ :=
  (val_le_of_rel hV h μ).trans (val_le hV (fun _ _ _ _ => le_rfl) μ)

theorem val_mono (hV : V.Good ⊤) (h : ∀ es a, t.Path es a → ∀ μ, f a μ ≤ g a μ) (μ) : val V t f μ ≤ val V t g μ := by
  simpa using val_le (c := 0) hV (by simpa using h) μ

section
variable {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} {m : ∀ q : (effSig Θ').Query, Comp Θ ((effSig Θ').Answer q)}

variable (V m) in
/-- An effect `q` is worth what the computation `m q` is worth. -/
@[expose] noncomputable def through : FnT (effSig Θ') ω := fun q => val V (m q)

theorem good_through (hV : V.Good ⊤) : (through V m).Good ⊤ :=
  ⟨fun _ _ _ _ le => val_le hV fun _ a _ => le a trivial⟩

/-- A map of computations that puts `m q` for each effect `q`. -/
theorem val_through {φ : Comp Θ' α → Comp Θ α} (done : ∀ a, φ (.done a) = .done a)
    (ask : ∀ e q k, φ (.ask e q k) = (m ⟨e, q⟩).bind fun a => φ (k a)) (t : Comp Θ' α) :
    val V (φ t) f = val (through V m) t f := by
  induction t with
  | done => rw [done]; rfl
  | ask e q k ih => simp only [ask, val_bind, val, through, ih]

end

/-- The state knows the number `dim` of qubits in use, and `V` sees only states with the right number. -/
@[expose] def Level (V : FnT (effSig Θ) ω) (dim : ω → ℕ) : Prop :=
  ∀ e q f g c μ, (∀ a μ', dim μ' = topAfter (dim μ) e q → f a μ' ≤ c + g a μ') → V ⟨e, q⟩ f μ ≤ c + V ⟨e, q⟩ g μ

theorem Level.good {dim : ω → ℕ} (h : Level V dim) : V.Good ⊤ :=
  ⟨fun q f g c le μ => h q.1 q.2 f g c μ fun a μ' _ => le a trivial μ'⟩

/-- A computation that ends on `w` qubits sees only results with `w` qubits. -/
theorem Level.val_le {dim : ω → ℕ} {w : ℕ} (hV : Level V dim) (ht : ScopedFrom w (dim μ) t)
    (h : ∀ es a, t.Path es a → ∀ μ, dim μ = w → f a μ ≤ c + g a μ) : val V t f μ ≤ c + val V t g μ := by
  induction t generalizing μ with
  | done => exact h _ _ (.done _) μ ht
  | ask e q k ih => exact hV e q _ _ c μ fun a μ' e' => ih a (e' ▸ ht.next a) fun _ _ p => h _ _ (.ask a p)

end QL.Tape
