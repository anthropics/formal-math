/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Uniform
public import Crypto.Words.BitVec

/-! # Uniform words -/

public section

open scoped ENNReal

namespace QL

theorem tsum_uniform {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β] [Nonempty γ]
    (e : α × β ≃ γ) (F : γ → ℝ≥0∞) : ∑' c, PMF.uniformOfFintype γ c * F c =
      ∑' a, PMF.uniformOfFintype α a * ∑' b, PMF.uniformOfFintype β b * F (e (a, b)) := by
  simp only [← PMF.map_uniform_equiv e, PMF.uniform_prod, PMF.tsum_map_mul, PMF.tsum_bind_mul]

private def split : Bool × BitVec 63 ≃ BitVec 64 where
  toFun p := p.2.concat p.1
  invFun a := (a.getLsbD 0, a.extractLsb' 1 63)
  left_inv p := Prod.ext (by simp) (by ext i hi; simp [Nat.add_comm 1, hi])
  right_inv a := BitVec.concat_extractLsb'_getLsb

/-- The lowest bit of a uniform word is fair. -/
theorem tsum_low_bit (F : Bool → ℝ≥0∞) :
    ∑' a, PMF.uniformOfFintype (BitVec 64) a * F (a.getLsbD 0) = ∑' c, PMF.uniformOfFintype Bool c * F c := by
  rw [tsum_uniform split]
  have low (c b) : (split (c, b)).getLsbD 0 = c := by simp [split]
  simp only [low, PMF.tsum_mul_const]

end QL
