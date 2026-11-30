/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Fin
public import QL.Data.Real.Bounds

/-! # Numbers whose logarithm is polynomially bounded -/

public section

namespace QL

variable {Γ : Ctx} {n : Γ.ι → ℕ}

theorem Small.nat_le_of_log2 (lg : PBd Γ fun i => (n i).log2) : Small Γ (fun _ => ℕ) fun i k => k ≤ n i :=
  (Small.nat_le_two_pow (lg.add (.const 1))).mono fun _ _ h => h.trans Nat.lt_log2_self.le

namespace PBd

variable {m : Γ.ι → ℕ}

theorem log2 (h : PBd Γ n) : PBd Γ fun i => (n i).log2 :=
  h.lg.of_le fun i => (Nat.log2_mono (n i).lt_size_self.le).trans_eq Nat.log2_two_pow

theorem log2_mono (h : PBd Γ fun i => (n i).log2) (e : ∀ i, m i ≤ n i) : PBd Γ fun i => (m i).log2 :=
  h.of_le fun i => Nat.log2_mono (e i)

theorem leafCount_of_log2 (h : PBd Γ fun i => (n i).log2) (e : ∀ i, m i ≤ n i) : PBd Γ fun i => leafCount (m i) :=
  (((PBd.const 2).mul (h.add (.const 1))).add (.const 1)).of_le fun i =>
    leafCount_nat_le_of_lt ((e i).trans_lt Nat.lt_log2_self)

theorem log2_of_le_two_pow (hm : PBd Γ m) (le : ∀ i, n i ≤ 2 ^ m i) : PBd Γ fun i => (n i).log2 :=
  hm.of_le fun i => Nat.log2_le_of_le_two_pow (le i)

theorem log2_of_poly (h : Poly Γ n) : PBd Γ fun i => (n i).log2 :=
  h.leafCount.log2_of_le_two_pow fun _ => (lt_two_pow_leafCount _).le

/-- A natural number has a bounded logarithm iff it has polynomially many digits. -/
theorem log2_iff : (PBd Γ fun i => (n i).log2) ↔ PExp Γ fun i => n i :=
  ⟨fun h => ⟨_, h.add (.const 1), fun _ => (Nat.abs_cast _).trans_le (mod_cast Nat.lt_log2_self.le)⟩,
    fun ⟨_, hm, le⟩ => hm.log2_of_le_two_pow fun i => mod_cast (le_abs_self (n i : ℝ)).trans (le i)⟩

theorem log2_mul (hm : PBd Γ fun i => (m i).log2) (hn : PBd Γ fun i => (n i).log2) : PBd Γ fun i => (m i * n i).log2 :=
  log2_iff.2 (((log2_iff.1 hm).mul (log2_iff.1 hn)).congr fun _ => (Nat.cast_mul ..).symm)

theorem log2_add (hm : PBd Γ fun i => (m i).log2) (hn : PBd Γ fun i => (n i).log2) : PBd Γ fun i => (m i + n i).log2 :=
  log2_iff.2 (((log2_iff.1 hm).add (log2_iff.1 hn)).congr fun _ => (Nat.cast_add ..).symm)

theorem log2_two_pow (h : PBd Γ n) : PBd Γ fun i => (2 ^ n i).log2 := h.of_le fun _ => Nat.log2_two_pow.le

end PBd

end QL
