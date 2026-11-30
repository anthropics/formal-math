/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.State.Basic
public import Mathlib.Analysis.Matrix.Order

/-! # Mixed states and the principle of deferred measurement -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix
open scoped ComplexOrder

variable {A B H K S σ : Type} [Fintype A] [Fintype H]

/-- The operator `∑ |φ h⟩⟨φ h|`: the state of `A` if `A × H` is in the state `φ`. -/
@[expose] noncomputable def mixed (φ : H → A → ℂ) : Matrix A A ℂ := .of fun a a' => ∑ h, φ h a * star (φ h a')

variable {φ : H → A → ℂ}

omit [Fintype A] in
theorem mixed_eq_sum : mixed φ = ∑ h, vecMulVec (φ h) (star (φ h)) := by
  ext; simp [mixed, Matrix.sum_apply, vecMulVec_apply]

theorem mixed_mulVec (U : Matrix B A ℂ) : mixed (fun h => U *ᵥ φ h) = U * mixed φ * Uᴴ := by
  simp [mixed_eq_sum, Matrix.mul_sum, Matrix.sum_mul, star_mulVec, mul_vecMulVec, vecMulVec_mul]

theorem trace_mixed : (mixed φ).trace = (∑ h, nsq (φ h) : ℝ) := by
  simp [mixed, trace, nsq, Complex.mul_conj', Finset.sum_comm (s := (Finset.univ : Finset A))]

theorem posSemidef_mixed : (mixed φ).PosSemidef := posSemidef_self_mul_conjTranspose (.of fun a h => φ h a)

/-- Purification. -/
theorem exists_mixed {ρ : Matrix A A ℂ} (h : ρ.PosSemidef) : ∃ φ : A → A → ℂ, mixed φ = ρ := by
  classical
  open scoped MatrixOrder in
  obtain ⟨M, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg
  exact ⟨fun h a => star (M h a), by ext; simp [mixed, mul_apply]⟩

/-! ## Deferred measurement -/

/-- An operator is applied, or a bit is measured and the outcome is forgotten. -/
@[expose] noncomputable def channel : Matrix A A ℂ ⊕ (A → Bool) → Matrix A A ℂ → Matrix A A ℂ
  | .inl U, ρ => U * ρ * Uᴴ
  | .inr q, ρ => .of fun a a' => if q a = q a' then ρ a a' else 0

variable [DecidableEq K] (e : A → (K → Bool) → S)

/-- `M` applies the operator, or adds the bit to the further qubit `k`; the basis states of `S` are `e a z`. -/
@[expose] def Defers (k : K) (M : (S → ℂ) → S → ℂ) : Matrix A A ℂ ⊕ (A → Bool) → Prop
  | .inl U => ∀ ψ a z, M ψ (e a z) = (U *ᵥ fun a => ψ (e a z)) a
  | .inr q => ∀ ψ a z, M ψ (e a z) = ψ (e a (Function.update z k (z k ^^ q a)))

/-- The principle of deferred measurement. -/
theorem mixed_foldl_defer [Fintype K] {step : σ → Matrix A A ℂ ⊕ (A → Bool)} {k : σ → K} {M : σ → (S → ℂ) → S → ℂ}
    {l : List σ} (h : ∀ s ∈ l, Defers e (k s) (M s) (step s)) (nd : (l.map k).Nodup) {ψ : H → S → ℂ}
    (fresh : ∀ s ∈ l, ∀ h a z, z (k s) = true → ψ h (e a z) = 0) :
    (mixed fun (p : H × (K → Bool)) a => l.foldl (fun ψ s => M s ψ) (ψ p.1) (e a p.2)) =
      l.foldl (fun ρ s => channel (step s) ρ) (mixed fun (p : H × (K → Bool)) a => ψ p.1 (e a p.2)) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih =>
    have hs := h s (.head _)
    have h0 := fresh s (.head _)
    rw [List.map_cons, List.nodup_cons, List.mem_map] at nd
    simp only [List.foldl_cons]
    rw [ih (ψ := fun h => M s (ψ h)) (fun s hs => h s (.tail _ hs)) nd.2 fun t ht h a z hz => ?_]
    · congr 1
      generalize step s = c at hs
      rcases c with U | q
      · exact (congrArg mixed (funext₂ fun _ _ => hs ..)).trans (mixed_mulVec U)
      · ext a a'
        have inv : (fun p : H × (K → Bool) => (p.1, Function.update p.2 (k s) (p.2 (k s) ^^ q a))).Involutive :=
          fun p => by simp
        simp only [mixed, channel, of_apply, hs _ _ _]
        split_ifs with c
        · simpa only [← c] using inv.bijective.sum_comp fun p => ψ p.1 (e a p.2) * star (ψ p.1 (e a' p.2))
        · refine Finset.sum_eq_zero fun p _ => ?_
          by_cases hp : (p.2 (k s) ^^ q a) = true
          · rw [h0 _ a _ (by simpa using hp), zero_mul]
          · rw [h0 _ a' _ (by grind), star_zero, mul_zero]
    · have ne : k t ≠ k s := fun e => nd.1 ⟨t, ht, e⟩
      have := fresh t (.tail _ ht) h
      generalize step s = c at hs
      rcases c with U | q <;> rw [hs]
      · simp [mulVec, dotProduct, this _ z hz]
      · exact this _ _ (by simpa [ne])

end QL.Ket
