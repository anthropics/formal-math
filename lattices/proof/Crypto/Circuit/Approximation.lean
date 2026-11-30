/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Sound
public import Crypto.World.Approx

/-! # Replacing a circuit by an approximation in operator norm -/

namespace Crypto.Lang

open Matrix Quantum Crypto.Comp

variable {Ω Ξ α β : Type} {Θ : QSig Ω Ξ} {F : Θ.QOracle} {Q : List Shape} {s : Shape}

/-- An operator that, on new wires, is close to leaving them alone and applying `L`. -/
public theorem AppliesOn.near_withFresh {t : Comp Θ α} {u : Comp world β} {K : Operator (s :: Q)} {L : Operator Q}
    {a : α} {b : β} {ε : ℝ} (h : AppliesOn F (s :: Q) t K a) (hu : Applies (numQubits Q) u L.toBits b) (hK : Kᴴ * K = 1)
    (hL : Lᴴ * L = 1) (hε : 0 ≤ ε) (near : ∀ ψ, knorm ((K * s.alloc Q - s.alloc Q * L) *ᵥ ψ) ≤ ε * knorm ψ) :
    Approx (2 * ε) (numQubits Q) (fun _ _ => True) (close F (withFresh s.size (numQubits Q) t)) u := by
  obtain ⟨e, fill, acts⟩ := ActsOn.exists_acts_fresh h
  rw [Lang.withFresh, close_withQubits, close_rename]
  refine .withQubits acts hu ?_ ?_ hε (fun ψ => ?_) trivial
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hK, submatrix_one_equiv]
  · rw [Operator.toBits, conjTranspose_submatrix, submatrix_mul_equiv, hL, submatrix_one_equiv]
  · rw [extendK, fill, s.read_zero, Operator.toBits, submatrix_mul_equiv, submatrix_mul_equiv,
      ← knorm_comp_equiv (Basis.equiv Q).symm ψ]
    exact (congrArg _ (submatrix_mulVec_equiv (K * s.alloc Q - s.alloc Q * L) ψ e _)).trans_le
      ((knorm_comp_equiv ..).trans_le (near _))

end Crypto.Lang
