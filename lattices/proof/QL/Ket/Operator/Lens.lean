/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.State.Basic
import QL.Comb.Fun

/-! # Parts of a state; an operator on a part, chosen by the rest -/

public section

namespace Crypto.Lens

open Matrix QL.Ket

variable {A B C D : Type} (L : Lens A B)

/-- The whole. -/
@[expose] def whole : Lens A A := ⟨id, fun _ => id, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- A part of the first component. -/
@[expose] def fst : Lens (A × C) B where
  get z := L.get z.1
  put z u := (L.put z.1 u, z.2)
  get_put := by simp
  put_get := by simp
  put_put := by simp

/-- A part of the second component. -/
@[expose] def snd : Lens (C × A) B where
  get z := L.get z.2
  put z u := (z.1, L.put z.2 u)
  get_put := by simp
  put_get := by simp
  put_put := by simp

/-- A part of each component. -/
@[expose] def prod (L' : Lens C D) : Lens (A × C) (B × D) where
  get z := (L.get z.1, L'.get z.2)
  put z u := (L.put z.1 u.1, L'.put z.2 u.2)
  get_put := by simp
  put_get := by simp
  put_put := by simp

/-- The values at the places `e i` as a part of all values. -/
@[expose] noncomputable def along {ι κ α : Type} {e : ι → κ} (he : e.Injective) : Lens (κ → α) (ι → α) where
  get z := z ∘ e
  put z u := Function.extend e u z
  get_put _ _ := Function.extend_comp he ..
  put_get z := by exact Function.extend_comp_self e z
  put_put _ _ _ := by exact he.extend_eq (fun _ => he.extend_apply ..) fun _ h => by simp [Function.extend_apply', h]

theorem exchange_involutive : Function.Involutive fun p : A × B => (L.put p.1 p.2, L.get p.1) :=
  fun _ => by simp

variable [Fintype B]

/-- In the state `x` the operator `U x` is applied to the part. -/
@[expose] noncomputable def steer (U : A → Matrix B B ℂ) (ψ : A → ℂ) (x : A) : ℂ :=
  (U x *ᵥ fun u => ψ (L.put x u)) (L.get x)

/-- Its matrix. -/
@[expose] noncomputable def steering [DecidableEq A] (U : A → Matrix B B ℂ) : Matrix A A ℂ :=
  .of fun y x => L.lift (U y) y x

theorem steering_mulVec [Fintype A] [DecidableEq A] (U : A → Matrix B B ℂ) (ψ) : L.steering U *ᵥ ψ = L.steer U ψ :=
  funext fun y => congrFun (L.lift_mulVec (U y) ψ) y

variable {U V : A → Matrix B B ℂ} (rest : ∀ x u, U (L.put x u) = U x)
include rest

theorem steer_steer [DecidableEq B] (inv : ∀ x, V x * U x = 1) (ψ) : L.steer V (L.steer U ψ) = ψ := by
  funext x
  simp only [steer, rest, L.get_put, L.put_put]
  change (_ *ᵥ _ *ᵥ _) _ = _
  simp [inv]

theorem isUnitary_steering [Fintype A] [DecidableEq A] [DecidableEq B] (unitary : ∀ x, IsUnitary (U x)) :
    IsUnitary (L.steering U) := by
  have adj : (L.steering U)ᴴ = L.steering fun x => (U x)ᴴ := Matrix.ext fun y x =>
    (congrFun₂ (L.lift_conjTranspose (U x)) y x).trans (if_ctx_congr .rfl (fun e => by rw [← rest x, ← e]) fun _ => rfl)
  exact ext_iff_mulVec.2 fun ψ => by
    rw [adj, ← mulVec_mulVec, steering_mulVec, steering_mulVec, L.steer_steer rest unitary, one_mulVec]

theorem braket_steer [Fintype A] (φ ψ) : braket φ (L.steer U ψ) = braket (L.steer (fun x => (U x)ᴴ) φ) ψ := by
  simp only [braket, dotProduct, steer, mulVec, Pi.star_apply, star_sum, Finset.mul_sum, Finset.sum_mul,
    ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp L.exchange_involutive.toPerm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [rest]
  ring

theorem steer_single [DecidableEq A] (x) :
    L.steer U (Pi.single x 1) = ∑ u, U x u (L.get x) • Pi.single (L.put x u) 1 := by
  funext z
  have off {x z : A} {u} (ne : u ≠ L.get z) : L.put x u ≠ z := fun e => ne (by rw [← e, L.get_put])
  rw [Finset.sum_apply, Finset.sum_eq_single (L.get z) (fun u _ ne => by simp [(off ne).symm]) (by simp)]
  refine (Finset.sum_eq_single (L.get x) (fun u _ ne => by simp [off ne]) (by simp)).trans ?_
  by_cases e : z = L.put x (L.get z)
  · rw [e]; simp [rest]
  · simp [e, Ne.symm (mt L.put_get_comm.2 e)]

end Crypto.Lens
