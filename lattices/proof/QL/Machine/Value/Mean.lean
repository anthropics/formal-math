/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Basic

/-! # Valuations that take means: the value is linear and continuous from below -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree
open scoped ENNReal

universe u

variable {Ω Ξ ω : Type} {α : Type u} {Θ : QSig Ω Ξ}
  {V : FnT (effSig Θ) ω} {t : Comp Θ α} {f g : α → ω → ℝ≥0∞} {c : ℝ≥0∞} {μ : ω}

/-- An effect is worth a mean of what follows it, over finitely many outcomes whose weights sum to one at most; the
states know the number `dim` of qubits. -/
@[expose] def Averages (V : FnT (effSig Θ) ω) (dim : ω → ℕ) : Prop :=
  ∀ e q μ, ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ≥0∞) (a : ι → Θ.effects.Out e) (ν : ι → ω),
    ∑ i, p i ≤ 1 ∧ (∀ i, dim (ν i) = topAfter (dim μ) e q) ∧ ∀ f, V ⟨e, q⟩ f μ = ∑ i, p i * f (a i) (ν i)

namespace Averages

variable {dim : ω → ℕ} (hV : Averages V dim)
include hV

theorem level : Level V dim := fun e q f g c μ h => by
  obtain ⟨ι, _, p, a, ν, le, dim, eq⟩ := hV e q μ
  calc V ⟨e, q⟩ f μ ≤ ∑ i, p i * (c + g (a i) (ν i)) := by rw [eq]; gcongr; exact h _ _ (dim _)
    _ = (∑ i, p i) * c + V ⟨e, q⟩ g μ := by simp only [eq, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ c + V ⟨e, q⟩ g μ := add_le_add (mul_le_of_le_one_left' le) le_rfl

theorem good : V.Good ⊤ := hV.level.good

theorem val_add : val V t (fun a μ => f a μ + g a μ) μ = val V t f μ + val V t g μ := by
  induction t generalizing μ with
  | done => rfl
  | ask e q k ih =>
    obtain ⟨ι, _, p, a, ν, -, -, eq⟩ := hV e q μ
    simp only [val, eq, ih, mul_add, Finset.sum_add_distrib]

theorem val_mul (c : ℝ≥0∞) : val V t (fun a μ => c * f a μ) μ = c * val V t f μ := by
  induction t generalizing μ with
  | done => rfl
  | ask e q k ih =>
    obtain ⟨ι, _, p, a, ν, -, -, eq⟩ := hV e q μ
    simp only [val, eq, ih, Finset.mul_sum, mul_left_comm]

theorem val_iSup {f : ℕ → α → ω → ℝ≥0∞} (hf : Monotone f) : val V t (⨆ j, f j) μ = ⨆ j, val V t (f j) μ := by
  induction t generalizing μ with
  | done => simp
  | ask e q k ih =>
    obtain ⟨ι, _, p, a, ν, -, -, eq⟩ := hV e q μ
    simp only [val, eq, ih, ENNReal.mul_iSup]
    refine ENNReal.finsetSum_iSup_of_monotone fun i j j' le => ?_
    exact mul_le_mul_right (val_mono hV.good (fun _ a _ => hf le a) _) _

theorem val_le_const (h : ∀ es a, t.Path es a → ∀ μ, f a μ ≤ c) : val V t f μ ≤ c := by
  refine (val_le (c := c) (g := fun a μ => 0 * f a μ) hV.good (by simpa using h) μ).trans ?_
  rw [hV.val_mul, zero_mul, add_zero]

end Averages

/-! ## Means over the answers to the calls -/

variable {ν : ∀ o, BitVec (Θ.inW o) → ω → PMF (BitVec (Θ.outW o))}
  {nx : ∀ o, BitVec (Θ.inW o) → BitVec (Θ.outW o) → ω → ω}

variable (ν nx) in
/-- Calls are answered with the laws `ν` and change the state by `nx`; other effects count zero. -/
@[expose] noncomputable def lin : FnT (effSig Θ) ω
  | ⟨.call o, q⟩, f, μ => ∑' a, ν o q μ a * f a (nx o q a μ)
  | _, _, _ => 0

theorem averages_lin : Averages (lin ν nx) fun _ => 0 := fun e q μ => by
  cases e
  case call o =>
    exact ⟨_, _, ν o q μ, id, fun a => nx o q a μ, ((tsum_fintype _).symm.trans (PMF.tsum_coe _)).le, fun _ => rfl,
      fun _ => tsum_fintype _⟩
  all_goals exact ⟨Empty, inferInstance, nofun, nofun, nofun, by simp, nofun, by simp [lin]⟩

theorem good_lin : (lin ν nx).Good ⊤ := averages_lin.good

end QL.Tape
