/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Grid
import Batteries.Data.BitVec.Lemmas
public import QL.Crypto.Lwe.Gadget
import QL.Num.Bits.Basic
public import QL.Quantum.Ops.Calls.Basic
public import QL.Quantum.Registers.Ctx
import QL.Quantum.Ops.Calls.Law
import QL.P02.Q.StepBase
import QL.Comb.Digits
import QL.Quantum.Ops.Words

/-! # Paper 2, Definition 19.3 and Lemma 19.4: cosets as bit strings, boxes as decoders -/

public section

namespace QL.P02

variable {k l w : ℕ}

/-! ## Paper 2, proof of Lemma 19.4: cosets and coefficient vectors as bit strings -/

/-- The coefficients in two's complement, `w` bits each. -/
@[expose]
def coefBits (w : ℕ) (v : Coefficients k) :
    Fin (k * w) → Bool := fun i => (BitVec.ofInt w (v i.divNat)).getLsbD i.modNat

private theorem pair_div_mod (i : Fin (k * l)) : finProdFinEquiv (i.divNat, i.modNat) = i :=
  finProdFinEquiv.apply_symm_apply i

theorem coefOf_coefBits {v : Coefficients k} (h : ∀ j, 2 * |v j| < 2 ^ w) : coefOf k w (coefBits w v) = v := by
  funext j
  simp only [coefOf, coefBits, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv, BitVec.ofFnLE_getLsbD,
    BitVec.toInt_ofInt]
  have := h j
  refine Int.bmod_eq_of_le_mul_two ?_ ?_ <;> push_cast <;> linarith [le_abs_self (v j), neg_abs_le (v j)]

theorem coefBits_coefOf (y : Fin (k * w) → Bool) : coefBits w (coefOf k w y) = y := by
  funext i
  rw [coefBits, coefOf, BitVec.ofInt_toInt, BitVec.getLsbD_ofFnLE, dite_eq_left i.modNat.2, pair_div_mod]

/-- Definition 19.3: the bit strings of the output register encode distinct points of `𝔾`; zeros encode `0`
(`coefOf_zero`). -/
theorem coefOf_injective : (coefOf k w).Injective := Function.LeftInverse.injective coefBits_coefOf

theorem coefOf_zero : coefOf k w (fun _ => false) = 0 := by
  funext j
  rw [coefOf, show (BitVec.ofFnLE fun _ : Fin w => false) = 0 from BitVec.eq_of_getElem_eq fun i hi => by
    simp [BitVec.getElem_ofFnLE]]
  simp

theorem abs_coefOf_le (y : Fin (k * w) → Bool) (j) : 2 * |coefOf k w y j| ≤ 2 ^ w := by
  rw [coefOf]
  generalize BitVec.ofFnLE _ = x
  have h₁ := BitVec.two_mul_toInt_lt (x := x)
  have h₂ := BitVec.le_two_mul_toInt (x := x)
  rcases abs_cases x.toInt with h | h <;> omega

private theorem toNat_ofFnLE (f : Fin w → Bool) : (BitVec.ofFnLE f).toNat = (List.ofFn f).foldr Nat.bit 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [List.testBit_foldr_bit, BitVec.testBit_toNat, BitVec.getLsbD_ofFnLE]
  split <;> simp [*]

section
variable {Γ : Ctx} {k l w : Γ.ι → ℕ} (hk : PolyU Γ k) (hl : PolyU Γ l) (hw : PolyU Γ w)

include hl in
private theorem poly_row {x : ∀ i, Fin (k i * l i) → Bool} (h : Poly Γ x) : Poly (Γ.all fun i => Fin (k i)) fun p =>
    (BitVec.ofFnLE fun t => x p.1 (finProdFinEquiv (p.2.1, t))).toNat :=
  (Poly.lam (.fin hl.weaken) (by poly)).ofFn_fun.nat_ofBits.congr fun _ => (toNat_ofFnLE _).symm

include hk hl in
theorem poly_coset {x : ∀ i, Fin (k i * l i) → Bool} (h : Poly Γ x) :
    Poly Γ fun i => vecOfBits (k i) (l i) (2 ^ l i) (x i) := poly_vecOfBits hk hl ((Poly.const 2).nat_pow hl) h

include hk hw in
theorem poly_coefBits {v : ∀ i, Coefficients (k i)} (h : Poly Γ v) : Poly Γ fun i => coefBits (w i) (v i) :=
  .lam (.fin (hk.un_mul hw)) (((((Poly.const 2).nat_pow hw.weaken).zmod_intCast
    (h.weaken.app (Poly.fin_divNat hw.toPoly.weaken .var))).zmod_val.nat_testBit
    (Poly.fin_modNat hw.toPoly.weaken .var)).congr fun p => by
      rw [coefBits, ← BitVec.testBit_toNat, BitVec.toNat_ofInt]
      congr 1
      rw [← Int.toNat_natCast (ZMod.val _), ZMod.val_intCast])

include hk hw in
theorem poly_coefOf {y : ∀ i, Fin (k i * w i) → Bool} (h : Poly Γ y) : Poly Γ fun i => coefOf (k i) (w i) (y i) := by
  have r := poly_row hw h
  have p : Poly (Γ.all fun i => Fin (k i)) fun p => 2 ^ w p.1 := (Poly.const 2).nat_pow hw.weaken
  have key {Δ : Ctx} {x z : Δ.ι → ℕ} (hx : Poly Δ x) (hz : Poly Δ z) :
      Poly Δ fun i => if 2 * x i < z i then (x i : ℤ) else (x i : ℤ) - (z i : ℕ) := by poly
  exact .lam (.fin hk) ((key r p).congr fun p => by rw [coefOf, BitVec.toInt_eq_toNat_cond])

end

/-! ## Paper 2, Definition 19.3: boxes as decoders -/

open Matrix Crypto.Quantum Ket

/-- A circuit without measurements, with its advice, as a decoder (Definition 19.3). -/
@[expose] noncomputable def boxDecoder (β : HBox (k * l) (k * w)) : Decoder k l ((Fin (k * w) → Bool) × β.W) where
  U := ctl fun c => β.V (vecBits _ c)
  φ := tensorOfTwo (ket fun _ => false) β.adv
  out z := coefOf k w z.1
  unitary := isUnitary_ctl fun _ => β.unitary _
  normalized := show nsq _ = 1 by simp [β.nsq_adv]
  control c c' z h := by rw [ctl_mulVec_tensorOfTwo_ket]; simp [tensorOfTwo_apply, h]

theorem law_boxDecoder (β : HBox (k * l) (k * w)) (c : Coset k l) :
    (boxDecoder β).law c = (β.law (vecBits _ c)).map (coefOf k w) := by
  have := (boxDecoder β).nonempty
  rw [Decoder.law_eq, Decoder.run_of_ctl _ (V := fun c => β.V (vecBits _ c)) rfl, HBox.law, PMF.map_comp]
  rfl

section
variable {Γ : Ctx} {k l : Γ.ι → ℕ} (hΓ : (QCtx.of Γ).Ok)

theorem small_cos (hk : PolyU Γ k) (hl : PolyU Γ l) : Small Γ (fun i => Coset (k i) (l i)) fun _ _ => True :=
  (Small.pi (.fin hk) (.zmod ((Poly.const 2).nat_pow hl))).mono fun _ _ _ _ => trivial

include hΓ

/-- Bounds in unary for a number that depends on an object of polynomial size. -/
theorem exists_unary {A : Γ.ι → Type} [∀ i, Enc (A i)] {P : ∀ i, A i → Prop} {m : (Γ.ext A P).ι → ℕ}
    (hm : PBd (Γ.ext A P) m) (small : Small Γ A P) : ∃ M, PolyU Γ M ∧ ∀ i a h, m ⟨i, a, h⟩ ≤ M i :=
  have ⟨_, bound, le⟩ := hm.of_ext small
  have ⟨M, hM, le'⟩ := hΓ.unary _ bound
  ⟨M, hM, fun i a h => (le i a h).trans (le' i)⟩

/-- Registers that hold all outputs of a decoder. -/
theorem exists_width (hk : PolyU Γ k) (hl : PolyU Γ l) {P}
    (small : Small (Γ.all fun i => Coset (k i) (l i)) (fun x => Coefficients (k x.1)) P) :
    ∃ w, PolyU Γ w ∧ ∀ x v, P x v → ∀ c, 2 * |v c| < 2 ^ w x.1 := by
  obtain ⟨_, bound, le⟩ := small
  obtain ⟨w, hw, le'⟩ := exists_unary hΓ bound (small_cos hk hl)
  refine ⟨_, hw.un_succ, fun x v out c => ?_⟩
  have short := (abs_lt_two_pow_leafCount (v c)).trans_le (pow_le_pow_right₀ one_le_two
    ((leafCount_apply_le v c).trans ((le x v out).trans (le' _ _ trivial))))
  rw [pow_succ]
  linarith

end

end QL.P02
