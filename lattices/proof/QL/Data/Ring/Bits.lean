/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Registers.Qubits
public import QL.Data.Ring.ZMod

/-! # Elements of `𝔽₂` as bits, vectors over `𝔽₂` as bit strings -/

public section

namespace QL

theorem Small.bits {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PBd Γ n) : Small Γ (fun i => Bits (n i)) fun _ _ => True :=
  have index := ((PBd.const 2).mul hn.lg).add (.const 1)
  .of_le ((hn.mul (index.add (.const _))).add (.const 1)) fun i _ _ =>
    leafCount_fin_fun_le (fun _ => leafCount_zmod_le _) (n i).lt_size_self.le

namespace Poly

variable {Γ : Ctx} {n : Γ.ι → ℕ}

theorem bitEquiv {x : Γ.ι → ZMod 2} (h : Poly Γ x) :
    Poly Γ fun i => (finTwoEquiv : ZMod 2 ≃ Bool) (x i) :=
  h.enc.val_tl.val_tl.val_eq_nil.not.decide.congr fun i => by
    generalize x i = y
    fin_cases y <;> rfl

theorem bitEquiv_symm {b : Γ.ι → Bool} (h : Poly Γ b) : Poly (β := fun _ => ZMod 2) Γ fun i => finTwoEquiv.symm (b i) :=
  h.cond_bool (.const (1 : ZMod 2)) (.const (0 : ZMod 2))

/-- The register that holds a bit string. -/
theorem bits_of_list {l : Γ.ι → List Bool} (hn : PolyU Γ n) (h : Poly Γ l) :
    Poly Γ fun i (k : Fin (n i)) => if (l i).getD k false then (1 : ZMod 2) else 0 :=
  have entries := (list_pad hn h (const false)).list_map (f := fun _ (b : Bool) => if b then (1 : ZMod 2) else 0)
    (var.eq_true.ite' (const _) (const _))
  (of_ofFn' hn (entries.congr fun _ => List.map_ofFn)).resize_small (.bits hn.bd) fun _ => trivial

/-- The bit string that a register holds. -/
theorem list_of_bits {w : ∀ i, Bits (n i)} (h : Poly Γ w) :
    Poly Γ fun i => List.ofFn fun k => Decidable.decide (w i k = 1) :=
  (h.ofFn_fun.list_map (f := fun _ x => Decidable.decide (x = 1)) var.bitEquiv).congr fun _ => List.map_ofFn

end Poly

end QL
