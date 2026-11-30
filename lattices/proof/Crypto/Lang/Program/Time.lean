/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Asm.Exec
public import Crypto.Lang.Ops
public import Crypto.Lang.Program

/-! # The cost of a program at one level from its count of operations -/

namespace Crypto.Lang

open Asm

variable {Ω Ξ : Type} {n : ℕ}

namespace Main

variable {Θ : QSig Ω Ξ} {Q : List Shape} {m : ℕ} (M : Main Θ n Q m)

/-- The number of operations before and after the body. -/
@[expose] public def setup : ℕ := (M.layout.block 0).length + (M.result.ret (M.layout.env 0 Q)).length

/-- A bound on the addresses and naturals it handles. -/
@[expose] public def peak : ℕ := M.layout.r.peak + M.layout.w.peak + M.body.stack + (numQubits Q + M.body.ancillas) +
  max M.body.peak M.result.demand.peak

public theorem within_bounds {T : ℕ} (hT : M.peak ≤ T) :
    (M.layout.bounds 0 Q).Within T M.body.stack M.body.ancillas := by
  have := M.layout.r.cells_le_peak; have := M.layout.w.cells_le_peak
  simp only [peak] at hT
  exact ⟨by simp only [Layout.bounds_mem, Layout.top]; omega, by simp only [Layout.bounds]; omega⟩

theorem wrapCost_le {k T : ℕ} (hk : M.setup ≤ k) (hT : M.peak ≤ T) :
    M.layout.wrapCost 0 Q M.result ≤ k * addendOps T * opCost T := by
  have hA := M.within_bounds hT
  simp only [peak, setup] at hT hk
  have le (b : Block) {T' N} (h : T' ≤ T) : b.cost T' N ≤ b.length * addendOps T * opCost T :=
    (b.cost_mono h).trans (b.cost_le le_rfl le_rfl T)
  have := le (M.layout.block 0) (N := M.layout.reach 0) ((M.layout.reach_le_peak 0).trans (by omega))
  have := le (M.result.ret (M.layout.env 0 Q)) (N := M.result.demand.addend)
    (hA.upTo_le (n := M.result.demand.peak) (by index_bound))
  have := Nat.mul_le_mul_right (addendOps T * opCost T) hk
  simp only [Layout.wrapCost, Layout.cost, Nat.add_mul, Nat.mul_assoc] at *; index_bound

theorem peak_body_le : M.body.peak ≤ M.peak := (le_max_left ..).trans (Nat.le_add_left ..)

public theorem cost_le {k ops T : ℕ} (hk : M.setup ≤ k) (h : M.body.ops ≤ ops) (hT : M.peak ≤ T) (p : Prices Ω Ξ) :
    M.cost p ≤ (k * addendOps T + ops) * opCost T + M.body.calls p := by
  rw [Nat.add_mul, Nat.add_assoc]
  exact Nat.add_le_add (M.wrapCost_le hk hT)
    (M.body.cost_le_of_ops_le h (List.length_map _) (M.within_bounds hT) (M.peak_body_le.trans hT))

public theorem memory_le_peak : M.memory ≤ M.peak := by
  have := M.layout.r.cells_le_peak; have := M.layout.w.cells_le_peak
  simp only [peak, memory, Layout.top]; index_bound

end Main

end Crypto.Lang
