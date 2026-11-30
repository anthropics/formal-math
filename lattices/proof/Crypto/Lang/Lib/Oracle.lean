/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Lib.Vec

/-! # Oracle calls: random words -/

namespace Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

/-- One word as an empty query followed by room for an answer. -/
@[expose, simps] public def Shape.Iso.answers (n : ℕ) :
    (Shape.vec n .one).Iso (.vec n (.prod (.vec 0 .one) (.vec 1 .one))) where
  hom x i := (nofun, fun _ => x i)
  inv x i := (x i).2 0
  size_eq := rfl
  hom_read _ _ := by funext i; refine Prod.ext (funext nofun) (funext fun j => ?_); simp
  inv_read _ _ := by funext i; simp

/-- Fill `y` with answers of the source of random words `o`. -/
@[expose] public proc coins (o : Ω) {n : ℕ} (hi : 0 = words (Θ.inW o) := by rfl) (ho : 1 = words (Θ.outW o) := by rfl)
    (size n) (var y : vec n) using Θ :=
  for q in view (.answers n) y do
    ask o q

@[den] public theorem den_coins (o : Ω) (hi ho) (y : Fin n → Word) : ⟦coins o hi ho⟧ {} { y } =
    (replicateM (Comp.perform (.call o) (0 : BitVec (Θ.inW o))) n).map fun r =>
      { y := fun i => (r i).setWidth 64 } := by
  have (i : Fin n) (z : Fin n → Word) (r : BitVec (Θ.outW o)) : (Shape.Iso.answers n).inv (α := Word)
      (Function.update ((Shape.Iso.answers n).hom z) i (((Shape.Iso.answers n).hom z i).1, wordsOfBits 1 r)) =
        Function.update z i (r.setWidth 64) := by
    funext j; by_cases h : j = i <;> simp [h, wordsOfBits, BitVec.extractLsb', BitVec.ofNat_toNat]
  have zero (z : Fin 0 → Word) : bitsOfWords (Θ.inW o) z = 0 := by
    rw [Subsingleton.elim z fun _ => 0#64, bitsOfWords_zero]
  run_proc [coins, this, zero]
  exact forM_update (Comp.perform (.call o) 0) (·.setWidth 64) y

end Crypto.Lang
