/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Registers.Tape
public import QLStatement.Base.Registers.Residues
import QL.Quantum.Registers.Poly

/-! # The number that a register of qubits holds -/

public section

namespace QL

/-- The contents of a register are the numbers below `2 ^ g`. -/
@[expose] def Bits.equivFin (g : ℕ) : Bits g ≃ Fin (2 ^ g) := finFunctionFinEquiv (m := 2)

/-- They are the strings of `g` Booleans. -/
@[expose] def Bits.equivBools (g : ℕ) : Bits g ≃ (Fin g → Bool) where
  toFun := toBools
  invFun := ofBools
  left_inv x := funext fun b => (by decide : ∀ z : ZMod 2, (if decide (z = 1) then 1 else 0) = z) (x b)
  right_inv y := funext fun b => (by decide : ∀ z : Bool, decide ((if z then 1 else 0 : ZMod 2) = 1) = z) (y b)

@[simp] theorem Bits.coe_equivFin {g : ℕ} (x : Bits g) : (equivFin g x : ℕ) = x.val := finFunctionFinEquiv_apply x

theorem Bits.val_lt {g : ℕ} (x : Bits g) : x.val < 2 ^ g := coe_equivFin x ▸ (equivFin g x).2

theorem Bits.val_ofNat_apply (g t : ℕ) (b : Fin g) : (ofNat g t b).val = t / 2 ^ (b : ℕ) % 2 := by
  rw [ofNat, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ (b : ℕ)) with h | h <;> simp [h]
  rfl

private theorem Bits.symm_equivFin {g : ℕ} (t : Fin (2 ^ g)) : (equivFin g).symm t = ofNat g t :=
  funext fun b => Fin.ext (val_ofNat_apply g t b).symm

@[simp] theorem Bits.ofNat_val {g : ℕ} (x : Bits g) : ofNat g x.val = x := by
  rw [← coe_equivFin, ← symm_equivFin, Equiv.symm_apply_apply]

theorem Bits.val_ofNat (g t : ℕ) : (ofNat g t).val = t % 2 ^ g := by
  have : ofNat g t = ofNat g (⟨t % 2 ^ g, Nat.mod_lt _ (Nat.two_pow_pos g)⟩ : Fin (2 ^ g)) := by
    funext b; simp [ofNat]
  rw [this, ← symm_equivFin, ← coe_equivFin, Equiv.apply_symm_apply]

theorem Bits.val_apply {l : ℕ} (x : Bits l) (b : Fin l) : (x b).val = x.val / 2 ^ (b : ℕ) % 2 := by
  rw [← val_ofNat_apply, ofNat_val]

theorem Bits.val_mod_congr {l c : ℕ} {x y : Bits l} (h : ∀ b : Fin l, b < c → x b = y b) :
    x.val % 2 ^ c = y.val % 2 ^ c := Nat.eq_of_testBit_eq fun b => by
  by_cases hb : b < c
  · rcases lt_or_ge b l with e | e
    · simp only [Nat.testBit_mod_two_pow]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq (x := y.val), ← val_apply x ⟨b, e⟩,
        ← val_apply y ⟨b, e⟩, h _ hb]
    · simp [Nat.testBit_lt_two_pow ((val_lt _).trans_le (Nat.pow_le_pow_right two_pos e))]
  · simp [hb]

theorem Bits.val_lt_iff {K k : ℕ} (u : Bits K) : u.val < 2 ^ k ↔ ∀ b : Fin K, k ≤ b → u b = 0 := by
  refine ⟨fun lt b hb => ?_, fun h => Nat.lt_pow_two_of_testBit _ fun b hb => ?_⟩
  · rw [← u.ofNat_val, Bits.ofNat, Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos hb))]; rfl
  · by_cases hb' : b < K
    · have := h ⟨b, hb'⟩ hb
      rw [← u.ofNat_val, Bits.ofNat] at this
      simpa using this
    · exact Nat.testBit_lt_two_pow (u.val_lt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hb')))

theorem Bits.add_eq_zero {K : ℕ} {u v : Bits K} : u + v = 0 ↔ u = v := by simp [funext_iff, CharTwo.add_eq_zero]

private theorem Bits.foldr_bit {g : ℕ} (x : Bits g) :
    (List.ofFn fun k => decide (x k = 1)).foldr Nat.bit 0 = x.val := by
  induction g with
  | zero => rfl
  | succ g ih =>
    have (y : ZMod 2) : (decide (y = 1)).toNat = y.val := by revert y; decide
    simp [List.ofFn_succ, ih fun k => x k.succ, val, Fin.sum_univ_succ, Nat.bit_val, this, pow_succ, Finset.mul_sum,
      add_comm, mul_comm, mul_assoc]

@[poly] theorem Poly.bits_val {Γ : Ctx} {g : Γ.ι → ℕ} {x : ∀ i, Bits (g i)} (h : Poly Γ x) :
    Poly Γ fun i => (x i).val := h.list_of_bits.nat_ofBits.congr fun _ => Bits.foldr_bit _

@[poly] theorem Poly.bits_ofNat {Γ : Ctx} {g t : Γ.ι → ℕ} (hg : PolyU Γ g) (h : Poly Γ t) :
    Poly Γ fun i => Bits.ofNat (g i) (t i) :=
  (bits_of_list hg h.nat_bits).congr fun _ => funext fun _ => by rw [Bits.ofNat, Nat.testBit_eq_inth]; rfl

theorem Regev.Words.val_injective {m w : ℕ} : (Words.val (m := m) (w := w)).Injective :=
  fun _ _ h => funext fun i => ZMod.injective_valMinAbs (congrFun h i)

end QL
