/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Models.Circuits
import Crypto.Util.PermProd

/-! # Moving qubits between wires

A permutation of the wires acts on states (`permute`); a gate between a permutation and its inverse is the gate on the
permuted wires. Products of exchanges (`swaps`); three CNOT gates are an exchange. -/

namespace Crypto.Complexity.Gates

open Equiv Matrix Quantum

variable {N : ℕ}

/-- The state with the qubit on wire `i` moved to wire `σ i`. -/
@[expose] public def permute (σ : Perm (Fin N)) (φ : Ket N) : Ket N := fun y => φ (pick σ y)

theorem pick_pick (σ τ : Perm (Fin N)) (y : BitVec N) : pick τ (pick σ y) = pick (σ * τ) y := (pick_comp σ τ y).symm

theorem pick_one (y : BitVec N) : pick (1 : Perm (Fin N)) y = y := by ext i hi; simp [getElem_pick']

/-- The identity moves nothing. -/
public theorem permute_one (φ : Ket N) : permute 1 φ = φ := funext fun y => congrArg φ (pick_one y)

/-- Moves compose as the permutations do. -/
public theorem permute_permute (σ τ : Perm (Fin N)) (φ : Ket N) : permute σ (permute τ φ) = permute (σ * τ) φ :=
  funext fun y => congrArg φ (pick_pick σ τ y)

/-- A gate between a permutation and its inverse is the gate on the permuted wires. -/
public theorem permute_apply (σ : Perm (Fin N)) (p : Placed N) (φ : Ket N) :
    permute σ (p.apply (permute σ⁻¹ φ)) = (p.move σ σ.injective).apply φ := by
  funext y
  simp only [permute, Placed.move, Placed.apply_apply, pick_comp σ p.wires]
  refine Finset.sum_congr rfl fun t _ => congrArg (_ * φ ·) ((eq_setBits_iff (σ.injective.comp p.inj) ..).2
    ⟨fun i hi => ?_, by rw [pick_comp, pick_pick, inv_mul_cancel, pick_one, pick_setBits p.inj]⟩)
  rw [Fin.getElem_fin, Fin.getElem_fin, getElem_pick, getElem_setBits_off _ _ _ _ fun j e =>
    hi j (Perm.eq_inv_iff_eq.1 (Fin.ext e)), getElem_pick]
  simp

/-- The product of the exchanges of the pairs `τs`. -/
@[expose] public def swaps (τs : List (Fin N × Fin N)) : Perm (Fin N) := (τs.map fun τ => swap τ.1 τ.2).prod

/-- The first exchange is the last to act. -/
public theorem swaps_cons (τ : Fin N × Fin N) (τs) : swaps (τ :: τs) = swap τ.1 τ.2 * swaps τs := by simp [swaps]

/-- The exchanges in reverse order undo them. -/
public theorem swaps_reverse (τs : List (Fin N × Fin N)) : swaps τs.reverse = (swaps τs)⁻¹ :=
  prod_map_reverse fun _ => swap_inv ..

/-- A wire of no pair stays. -/
public theorem swaps_of_ne {τs : List (Fin N × Fin N)} {w : Fin N} (h : ∀ τ ∈ τs, w ≠ τ.1 ∧ w ≠ τ.2) :
    swaps τs w = w :=
  prod_map_apply_of_fixed fun τ hτ => swap_apply_of_ne_of_ne (h τ hτ).1 (h τ hτ).2

/-- Disjoint exchanges of `a i` and `b i` take `b j` to `a j`. -/
public theorem swaps_apply {ι : Type} {a b : ι → Fin N} (ha : a.Injective) (hb : b.Injective) (hab : ∀ i j, a i ≠ b j)
    {l : List ι} (hl : l.Nodup) {j : ι} (hj : j ∈ l) : swaps (l.map fun i => (a i, b i)) (b j) = a j := by
  rw [swaps, List.map_map]
  exact prod_map_apply hl hj (swap_apply_right ..) fun i _ ne =>
    ⟨swap_apply_of_ne_of_ne (hab i j).symm (hb.ne ne.symm), swap_apply_of_ne_of_ne (ha.ne ne.symm) (hab j i)⟩

/-- Three CNOTs exchange two wires. -/
public theorem cnot_cnot_cnot {a b : Fin N} (hab : a ≠ b) (φ : Ket N) :
    (Placed.cnot b a hab.symm).apply ((Placed.cnot a b hab).apply ((Placed.cnot b a hab.symm).apply φ)) =
      permute (swap a b) φ := by
  funext y
  simp only [Placed.apply_of_permutes (.cnot _ _ _) _ (.inr (.inl rfl))]
  refine congrArg φ (BitVec.eq_of_getElem_eq fun i hi => ?_)
  have perm {c t : Fin N} (h : c ≠ t) (z) : (Placed.cnot c t h).perm z = flipIf z[(c : ℕ)] t z := rfl
  have := Fin.val_ne_of_ne hab
  simp only [perm, getElem_flipIf, getElem_pick', swap_apply_def, Fin.ext_iff]
  split_ifs <;> grind

end Crypto.Complexity.Gates
